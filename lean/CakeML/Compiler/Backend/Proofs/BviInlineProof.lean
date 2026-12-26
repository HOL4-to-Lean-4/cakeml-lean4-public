import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Aux.M11PartD.InlineBase
import CakeML.Aux.M11PartD.InlineRun

open Classical
noncomputable section
namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps

/- HOL4: cache_code_labels (cs : (num # bvi$exp) num_map) =
    BIGUNION (set (MAP (bviProps$get_code_labels ∘ SND) (toList cs))) -/
def cache_code_labels (cs : HOL.num_map (Nat × bvi.exp)) : HOL.set Nat :=
  fun n => ∃ q ∈ sptree.toList cs, bviProps.get_code_labels q.2 n

/- HOL4: md_off (code:(num # bvi$exp # metadata) num_map) = map (I ## FST) code -/
def md_off (code : HOL.num_map (Nat × bvi.exp × metadata)) : HOL.num_map (Nat × bvi.exp) :=
  sptree.map (fun (n,e,_) => (n,e)) code

/- HOL4: Inductive exp_rel:
  (∀c n. exp_rel (c:(num # bvi$exp # metadata) num_map) (Var n) (Var n))
  (∀c loc n. exp_rel c (Force loc n) (Force loc n))
  (∀c x1 x2 x3 y1 y2 y3. exp_rel c x1 y1 ∧ exp_rel c x2 y2 ∧ exp_rel c x3 y3 ⇒
    exp_rel c (If x1 x2 x3) (If y1 y2 y3))
  (∀c xs ys x y. LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y ⇒ exp_rel c (Let xs x) (Let ys y))
  (∀c x y. exp_rel c x y ⇒ exp_rel c (Raise x) (Raise y))
  (∀c x y. exp_rel c x y ⇒ exp_rel c (Tick x) (Tick y))
  (∀c op xs ys. LIST_REL (exp_rel c) xs ys ⇒ exp_rel c (Op op xs) (Op op ys))
  (∀c ticks dest xs ys handler handler1. LIST_REL (exp_rel c) xs ys ∧ OPTREL (exp_rel c) handler handler1 ⇒
    exp_rel c (bvi$Call ticks dest xs handler) (bvi$Call ticks dest ys handler1))
  (∀c rets ticks dest xs ys x y. LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y ⇒
    exp_rel c (LetCall rets ticks dest xs x) (LetCall rets ticks dest ys y))
  (∀c xs ys. LIST_REL (exp_rel c) xs ys ⇒ exp_rel c (Return xs) (Return ys))
  (∀c ticks n xs ys arity body md. LIST_REL (exp_rel c) xs ys ∧ lookup n c = SOME (arity,body,md) ∧
    LENGTH ys = arity ⇒ exp_rel c (bvi$Call ticks (SOME n) xs NONE) (Let ys (bvi_mk_tick (SUC ticks) body))) -/
mutual
inductive exp_rel (c : HOL.num_map (Nat × bvi.exp × metadata)) : bvi.exp → bvi.exp → Prop where
  | Var (n) : exp_rel c (.Var n) (.Var n)
  | Force (loc n) : exp_rel c (.Force loc n) (.Force loc n)
  | If {x1 x2 x3 y1 y2 y3} : exp_rel c x1 y1 → exp_rel c x2 y2 → exp_rel c x3 y3 →
      exp_rel c (.If x1 x2 x3) (.If y1 y2 y3)
  | Let {xs ys x y} : Aux.exp_list c xs ys → exp_rel c x y → exp_rel c (.Let xs x) (.Let ys y)
  | Raise {x y} : exp_rel c x y → exp_rel c (.Raise x) (.Raise y)
  | Tick {x y} : exp_rel c x y → exp_rel c (.Tick x) (.Tick y)
  | Op {xs ys} (op) : Aux.exp_list c xs ys → exp_rel c (.Op op xs) (.Op op ys)
  | Call {xs ys h h1} (ticks dest) : Aux.exp_list c xs ys → Aux.exp_opt c h h1 →
      exp_rel c (.Call ticks dest xs h) (.Call ticks dest ys h1)
  | LetCall {xs ys x y} (rets ticks dest) : Aux.exp_list c xs ys → exp_rel c x y →
      exp_rel c (.LetCall rets ticks dest xs x) (.LetCall rets ticks dest ys y)
  | Return {xs ys} : Aux.exp_list c xs ys → exp_rel c (.Return xs) (.Return ys)
  | inline {xs ys arity body md} (ticks n) : Aux.exp_list c xs ys →
      sptree.lookup n c = some (arity,body,md) → ys.length = arity →
      exp_rel c (.Call ticks (some n) xs none) (.Let ys (bvi_mk_tick (ticks+1) body))
/- HOL4: LIST_REL (exp_rel c) -/
inductive Aux.exp_list (c : HOL.num_map (Nat × bvi.exp × metadata)) : List bvi.exp → List bvi.exp → Prop where
  | nil : Aux.exp_list c [] []
  | cons {x y xs ys} : exp_rel c x y → Aux.exp_list c xs ys → Aux.exp_list c (x::xs) (y::ys)
/- HOL4: OPTREL (exp_rel c) -/
inductive Aux.exp_opt (c : HOL.num_map (Nat × bvi.exp × metadata)) : Option bvi.exp → Option bvi.exp → Prop where
  | none : Aux.exp_opt c none none
  | some {x y} : exp_rel c x y → Aux.exp_opt c (some x) (some y)
end

/- HOL4: in_cc cc = (λ(cs,cfg) prog. let (cs1,prog1) = inline_all cs prog in
    case cc cfg prog1 of | NONE => NONE | SOME (code,data,cfg1) => SOME (code,data,(cs1,cfg1))) -/
def in_cc {α β γ δ ε : Type}
    (cc : α → List (Nat × Nat × bvi.exp × ε) → Option (β × γ × δ))
    (cfg : HOL.num_map (Nat × bvi.exp) × α) (prog : List (Nat × Nat × bvi.exp × ε)) :=
  let (cs1,prog1) := inline_all cfg.1 prog
  (cc cfg.2 prog1).map (fun (q : β × γ × δ) => (q.1,q.2.1,(cs1,q.2.2)))
/- HOL4: in_co co = (λn. let ((cs,cfg),prog) = co n in
    let (cs1,prog1) = inline_all cs prog in (cfg,prog1)) -/
def in_co {α β γ : Type}
    (co : α → (HOL.num_map (Nat × bvi.exp) × β) × List (Nat × Nat × bvi.exp × γ)) (n : α) :=
  let ((cs,cfg),prog) := co n
  let (_,prog1) := inline_all cs prog
  (cfg,prog1)
/- HOL4: in_state_rel s (t:('c,'ffi) bviSem$state) ⇔
    t.refs = s.refs ∧ t.clock = s.clock ∧ t.global = s.global ∧ t.ffi = s.ffi ∧
    t.arch_width = s.arch_width ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    t.compile_oracle = in_co s.compile_oracle ∧
    subspt (FST (FST (s.compile_oracle 0))) (md_off t.code) ∧
    s.compile = in_cc t.compile ∧ domain t.code = domain s.code ∧
    (∀k arity exp md. lookup k s.code = SOME (arity,exp,md) ⇒
       ∃exp1. lookup k t.code = SOME (arity,exp1,md) ∧ exp_rel t.code exp exp1) -/
def in_state_rel {κ φ : Type} (s : bviSem.state (HOL.num_map (Nat × bvi.exp) × κ) φ)
    (t : bviSem.state κ φ) : Prop :=
  t.refs = s.refs ∧ t.clock = s.clock ∧ t.global = s.global ∧ t.ffi = s.ffi ∧
  t.arch_width = s.arch_width ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  t.compile_oracle = in_co s.compile_oracle ∧ sptree.subspt (s.compile_oracle 0).1.1 (md_off t.code) ∧
  s.compile = in_cc t.compile ∧ sptree.domain t.code = sptree.domain s.code ∧
  ∀ k arity e md, sptree.lookup k s.code = some (arity,e,md) →
    ∃ e1, sptree.lookup k t.code = some (arity,e1,md) ∧ exp_rel t.code e e1

/- HOL4: clean_prog prog = MAP (λ(name,arity,body,md). (name,arity,remove_ticks_exp body,md)) prog -/
def clean_prog {α β γ : Type} (prog : List (α × β × bvi.exp × γ)) :=
  prog.map (fun (name,arity,body,md) => (name,arity,remove_ticks_exp body,md))
/- HOL4: remove_ticks_cc cc = (λcfg prog. cc cfg (clean_prog prog)) -/
def remove_ticks_cc {α β γ δ ε : Type} (cc : α → List (β × γ × bvi.exp × δ) → ε)
    (cfg : α) (prog : List (β × γ × bvi.exp × δ)) := cc cfg (clean_prog prog)
/- HOL4: remove_ticks_co = (I ## clean_prog) -/
def remove_ticks_co {α β γ δ : Type} (x : α × List (β × γ × bvi.exp × δ)) := (x.1,clean_prog x.2)
/- HOL4: remove_state_rel (s:('c,'ffi) bviSem$state) (t:('c,'ffi) bviSem$state) ⇔
    t.refs = s.refs ∧ t.clock = s.clock ∧ t.global = s.global ∧ t.ffi = s.ffi ∧
    t.arch_width = s.arch_width ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    t.code = map (I ## remove_ticks_exp ## I) s.code ∧
    t.compile_oracle = remove_ticks_co ∘ s.compile_oracle ∧ s.compile = remove_ticks_cc t.compile -/
def remove_state_rel {κ φ : Type} (s t : bviSem.state κ φ) : Prop :=
  t.refs = s.refs ∧ t.clock = s.clock ∧ t.global = s.global ∧ t.ffi = s.ffi ∧
  t.arch_width = s.arch_width ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  t.code = sptree.map (fun (n,e,md) => (n,remove_ticks_exp e,md)) s.code ∧
  t.compile_oracle = (fun n => remove_ticks_co (s.compile_oracle n)) ∧ s.compile = remove_ticks_cc t.compile

end bvi_inlineProof

namespace Aux.M11PartD
open HOL bvi_inlineProof

mutual
theorem relMono (c c1 : HOL.num_map (Nat × bvi.exp × backend_common.metadata))
    (hs : sptree.subspt c c1) : ∀ x y, exp_rel c x y → exp_rel c1 x y
  | _, _, .Var n => .Var n
  | _, _, .Force loc n => .Force loc n
  | _, _, .If a b d => .If (relMono c c1 hs _ _ a) (relMono c c1 hs _ _ b) (relMono c c1 hs _ _ d)
  | _, _, .Let a b => .Let (relMonoList c c1 hs _ _ a) (relMono c c1 hs _ _ b)
  | _, _, .Raise a => .Raise (relMono c c1 hs _ _ a)
  | _, _, .Tick a => .Tick (relMono c c1 hs _ _ a)
  | _, _, .Op op a => .Op op (relMonoList c c1 hs _ _ a)
  | _, _, .Call t d a b => .Call t d (relMonoList c c1 hs _ _ a) (relMonoOpt c c1 hs _ _ b)
  | _, _, .LetCall r t d a b =>
      .LetCall r t d (relMonoList c c1 hs _ _ a) (relMono c c1 hs _ _ b)
  | _, _, .Return a => .Return (relMonoList c c1 hs _ _ a)
  | _, _, .inline t n a hl hn =>
      .inline t n (relMonoList c c1 hs _ _ a) (_root_.Aux.subspt_lookup c c1 n _ hs hl) hn
theorem relMonoList (c c1 : HOL.num_map (Nat × bvi.exp × backend_common.metadata))
    (hs : sptree.subspt c c1) :
    ∀ xs ys, bvi_inlineProof.Aux.exp_list c xs ys → bvi_inlineProof.Aux.exp_list c1 xs ys
  | _, _, .nil => .nil
  | _, _, .cons a b => .cons (relMono c c1 hs _ _ a) (relMonoList c c1 hs _ _ b)
theorem relMonoOpt (c c1 : HOL.num_map (Nat × bvi.exp × backend_common.metadata))
    (hs : sptree.subspt c c1) :
    ∀ xs ys, bvi_inlineProof.Aux.exp_opt c xs ys → bvi_inlineProof.Aux.exp_opt c1 xs ys
  | _, _, .none => .none
  | _, _, .some a => .some (relMono c c1 hs _ _ a)
end

theorem listIff (c : HOL.num_map (Nat × bvi.exp × backend_common.metadata)) (xs ys) :
    bvi_inlineProof.Aux.exp_list c xs ys ↔ LIST_REL (exp_rel c) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => trivial,fun _ => .nil⟩
    | cons y ys => exact ⟨nofun,False.elim⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨nofun,False.elim⟩
    | cons y ys =>
      exact ⟨fun | .cons a b => ⟨a,(ih _).1 b⟩,fun ⟨a,b⟩ => .cons a ((ih _).2 b)⟩

theorem optIff (c : HOL.num_map (Nat × bvi.exp × backend_common.metadata)) (x y) :
    bvi_inlineProof.Aux.exp_opt c x y ↔ OPTREL (exp_rel c) x y := by
  cases x <;> cases y
  · exact ⟨fun _ => trivial,fun _ => .none⟩
  · exact ⟨nofun,False.elim⟩
  · exact ⟨nofun,False.elim⟩
  · exact ⟨fun | .some a => a,fun a => .some a⟩

theorem bigIff {α : Type} (f : α → HOL.set Nat) (l : List α) (x : Nat) :
    BIGUNION (LIST_TO_SET (l.map f)) x ↔ ∃ q ∈ l, f q x := by
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hs
    exact ⟨q,hq,hx⟩
  · rintro ⟨q,hq,hx⟩
    exact ⟨_,List.mem_map.2 ⟨q,hq,rfl⟩,hx⟩

theorem disjIff {α : Type} (s t : HOL.set α) : DISJOINT s t ↔ ∀ x, s x → ¬ t x := by
  constructor
  · intro h x hs ht
    have := congrFun h x
    simp only [INTER,EMPTY,eq_iff_iff] at this
    exact this.1 ⟨hs,ht⟩
  · intro h
    funext x
    apply propext
    exact ⟨fun ⟨a,b⟩ => h x a b,False.elim⟩

theorem ofFnGenlist {α : Type} (f : Nat → α) (n : Nat) :
    List.ofFn (n := n) (fun i => f i) = GENLIST f n := by
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    rw [List.ofFn_succ_last,GENLIST,_root_.Aux.SNOC_eq,← ih]
    rfl

open bviProps bvi_inline

theorem labelsList (xs : List bvi.exp) :
    BIGUNION (LIST_TO_SET (xs.map get_code_labels)) = get_code_labels_list xs := by
  funext x
  apply propext
  rw [bigIff]
  induction xs with
  | nil => simp [get_code_labels_list,EMPTY]
  | cons a xs ih => simp only [get_code_labels_list,UNION,← ih]; simp

theorem callLabels (t : Nat) (d : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) :
    get_code_labels (.Call t d xs h) =
      UNION (UNION (match d with | none => EMPTY | some n => INSERT n EMPTY)
        (match h with | none => EMPTY | some e => get_code_labels e)) (get_code_labels_list xs) := by
  rw [← labelsList]
  exact get_code_labels_def.2.2.2.2.2.2.1 t h xs d

mutual
theorem ticksLabels : ∀ e, get_code_labels (remove_ticks_exp e) = get_code_labels e
  | .Var n => by simp only [remove_ticks_exp]
  | .If a b c => by
      simp only [remove_ticks_exp,get_code_labels,ticksLabels a,ticksLabels b,ticksLabels c]
  | .Let xs e => by simp only [remove_ticks_exp,get_code_labels,ticksLabelsList xs,ticksLabels e]
  | .Raise e => by simp only [remove_ticks_exp,get_code_labels,ticksLabels e]
  | .Tick e => by simp only [remove_ticks_exp,get_code_labels,ticksLabels e]
  | .Call t d xs none => by simp only [remove_ticks_exp,callLabels,ticksLabelsList xs]
  | .Call t d xs (some h) => by
      simp only [remove_ticks_exp,callLabels,ticksLabelsList xs,ticksLabels h]
  | .Force l n => by simp only [remove_ticks_exp]
  | .Op op xs => by simp only [remove_ticks_exp,get_code_labels,ticksLabelsList xs]
  | .LetCall r t d xs e => by
      simp only [remove_ticks_exp,get_code_labels,ticksLabelsList xs,ticksLabels e]
  | .Return xs => by simp only [remove_ticks_exp,get_code_labels,ticksLabelsList xs]
theorem ticksLabelsList : ∀ xs, get_code_labels_list (remove_ticks_exps xs) = get_code_labels_list xs
  | [] => by simp only [remove_ticks_exps]
  | x::xs => by
      simp only [remove_ticks_exps,get_code_labels_list,ticksLabels x,ticksLabelsList xs]
end

theorem mkTickLabels (n e) : get_code_labels (bvi_mk_tick n e) = get_code_labels e := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bvi_mk_tick,get_code_labels,ih]

theorem cacheLabels (n cs arity body) (h : sptree.lookup n cs = some (arity,body)) (x : Nat)
    (hx : get_code_labels body x) : cache_code_labels cs x :=
  ⟨_,(_root_.Aux.mem_toList _ _).2 ⟨n,h⟩,hx⟩

mutual
theorem inlineLabels (cs) (k : Nat) : ∀ e, get_code_labels (inline_exp cs e) k →
    get_code_labels e k ∨ cache_code_labels cs k
  | .Var n => by simp only [inline_exp]; exact Or.inl
  | .If a b c => by
      have h1 := inlineLabels cs k a
      have h2 := inlineLabels cs k b
      have h3 := inlineLabels cs k c
      simp only [inline_exp,get_code_labels,UNION]
      grind
  | .Let xs e => by
      have h1 := inlineLabelsList cs k xs
      have h2 := inlineLabels cs k e
      simp only [inline_exp,get_code_labels,UNION]
      grind
  | .Raise e => by simp only [inline_exp,get_code_labels]; exact inlineLabels cs k e
  | .Tick e => by simp only [inline_exp,get_code_labels]; exact inlineLabels cs k e
  | .Call t d xs (some h) => by
      have h1 := inlineLabelsList cs k xs
      have h2 := inlineLabels cs k h
      simp only [inline_exp,callLabels,UNION]
      grind
  | .Call t none xs none => by
      have h1 := inlineLabelsList cs k xs
      simp only [inline_exp,callLabels,UNION]
      grind
  | .Call t (some name) xs none => by
      have h1 := inlineLabelsList cs k xs
      have h2 := cacheLabels name cs
      simp only [inline_exp]
      rcases hl : sptree.lookup name cs with _ | ⟨arity,body⟩
      · simp only [callLabels,UNION]
        grind
      · have h3 := h2 _ _ hl k
        dsimp only
        split
        · simp only [callLabels,get_code_labels,UNION,mkTickLabels]
          grind
        · simp only [callLabels,UNION]
          grind
  | .Force l n => by simp only [inline_exp]; exact Or.inl
  | .Op op xs => by
      have h1 := inlineLabelsList cs k xs
      simp only [inline_exp,get_code_labels,UNION]
      grind
  | .LetCall r t d xs e => by
      have h1 := inlineLabelsList cs k xs
      have h2 := inlineLabels cs k e
      simp only [inline_exp,get_code_labels,UNION]
      grind
  | .Return xs => by simp only [inline_exp,get_code_labels]; exact inlineLabelsList cs k xs
theorem inlineLabelsList (cs) (k : Nat) : ∀ xs, get_code_labels_list (inline_exps cs xs) k →
    get_code_labels_list xs k ∨ cache_code_labels cs k
  | [] => by simp only [inline_exps]; exact Or.inl
  | x::xs => by
      have h1 := inlineLabels cs k x
      have h2 := inlineLabelsList cs k xs
      simp only [inline_exps,get_code_labels_list,UNION]
      grind
end

theorem mdOffLookup (cs : HOL.num_map (Nat × bvi.exp)) (c) (n arity body)
    (hs : sptree.subspt cs (md_off c)) (h : sptree.lookup n cs = some (arity,body)) :
    ∃ md, sptree.lookup n c = some (arity,body,md) := by
  have h1 := _root_.Aux.subspt_lookup _ _ _ _ hs h
  rw [md_off,_root_.Aux.lookup_map] at h1
  rcases hl : sptree.lookup n c with _ | ⟨a,b,md⟩
  · rw [hl] at h1; cases h1
  · rw [hl] at h1
    cases h1
    exact ⟨md,rfl⟩

mutual
theorem inlineRel (cs : HOL.num_map (Nat × bvi.exp)) (c) (hs : sptree.subspt cs (md_off c)) :
    ∀ e, exp_rel c e (inline_exp cs e)
  | .Var n => by simp only [inline_exp]; exact .Var n
  | .If a b d => by
      simp only [inline_exp]
      exact .If (inlineRel cs c hs a) (inlineRel cs c hs b) (inlineRel cs c hs d)
  | .Let xs e => by
      simp only [inline_exp]
      exact .Let (inlineRelList cs c hs xs) (inlineRel cs c hs e)
  | .Raise e => by simp only [inline_exp]; exact .Raise (inlineRel cs c hs e)
  | .Tick e => by simp only [inline_exp]; exact .Tick (inlineRel cs c hs e)
  | .Call t d xs (some h) => by
      simp only [inline_exp]
      exact .Call t d (inlineRelList cs c hs xs) (.some (inlineRel cs c hs h))
  | .Call t none xs none => by
      simp only [inline_exp]
      exact .Call t none (inlineRelList cs c hs xs) .none
  | .Call t (some name) xs none => by
      have h1 := inlineRelList cs c hs xs
      simp only [inline_exp]
      rcases hl : sptree.lookup name cs with _ | ⟨arity,body⟩
      · exact .Call t (some name) h1 .none
      · obtain ⟨md,hm⟩ := mdOffLookup cs c _ _ _ hs hl
        dsimp only
        split
        · exact .inline t name h1 hm (by assumption)
        · exact .Call t (some name) h1 .none
  | .Force l n => by simp only [inline_exp]; exact .Force l n
  | .Op op xs => by simp only [inline_exp]; exact .Op op (inlineRelList cs c hs xs)
  | .LetCall r t d xs e => by
      simp only [inline_exp]
      exact .LetCall r t d (inlineRelList cs c hs xs) (inlineRel cs c hs e)
  | .Return xs => by simp only [inline_exp]; exact .Return (inlineRelList cs c hs xs)
theorem inlineRelList (cs : HOL.num_map (Nat × bvi.exp)) (c) (hs : sptree.subspt cs (md_off c)) :
    ∀ xs, bvi_inlineProof.Aux.exp_list c xs (inline_exps cs xs)
  | [] => by simp only [inline_exps]; exact .nil
  | x::xs => by
      simp only [inline_exps]
      exact .cons (inlineRel cs c hs x) (inlineRelList cs c hs xs)
end

end Aux.M11PartD

namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps
section Statements
open bviProps bviSem sptree
open semanticPrimitives (Rval Rerr Rabort Rtype_error Rtimeout_error Rffi_error)
/- HOL4: ∀cs es. LENGTH (inline_exps cs es) = LENGTH es -/
theorem inline_exps_LENGTH : ∀ cs es, (inline_exps cs es).length = es.length := by
  intro cs es
  induction es <;> simp [inline_exps, *]
/- HOL4: ∀es. LENGTH (remove_ticks_exps es) = LENGTH es -/
theorem remove_ticks_exps_LENGTH : ∀ es, (remove_ticks_exps es).length = es.length := by
  intro es
  induction es <;> simp [remove_ticks_exps, *]
/- HOL4: inline_exps cs (x::xs) = inline_exp cs x :: inline_exps cs xs -/
theorem inline_exps_CONS (cs x xs) : inline_exps cs (x::xs) = inline_exp cs x :: inline_exps cs xs := by
  simp [inline_exps]
/- HOL4: ∀cs es. inline_exps cs es = MAP (inline_exp cs) es -/
theorem inline_exps_MAP : ∀ cs es, inline_exps cs es = es.map (inline_exp cs) := by
  intro cs es
  induction es <;> simp [inline_exps, *]
/- HOL4: ∀cs es. inline_exps cs (REVERSE es) = REVERSE (inline_exps cs es) -/
theorem inline_exps_REVERSE : ∀ cs es, inline_exps cs (List.reverse es) = (inline_exps cs es).reverse := by
  intro cs es
  rw [inline_exps_MAP, inline_exps_MAP]
  simp
/- HOL4: ∀cs ns. inline_exps cs (MAP Var ns) = MAP Var ns -/
theorem inline_exps_MAP_Var : ∀ cs ns, inline_exps cs (List.map bvi.Var ns) = ns.map bvi.Var := by
  intro cs ns
  induction ns <;> simp [inline_exps, inline_exp, *]
/- HOL4: ∀cs n. inline_exps cs (GENLIST Var n) = GENLIST Var n -/
theorem inline_exps_GENLIST_Var : ∀ cs n, inline_exps cs (GENLIST bvi.Var n) = GENLIST bvi.Var n := by
  intro cs n
  induction n with
  | zero => simp [GENLIST, inline_exps]
  | succ n ih =>
      rw [GENLIST, inline_exps_MAP]
      have hm : ∀ l : List bvi.exp,
          (SNOC (.Var n) l).map (inline_exp cs) = SNOC (.Var n) (l.map (inline_exp cs)) := by
        intro l
        induction l with
        | nil => simp [SNOC, inline_exp]
        | cons x xs ihx => simp [SNOC, inline_exp, ihx]
      have hi : (GENLIST bvi.Var n).map (inline_exp cs) = GENLIST bvi.Var n := by
        simpa [inline_exps_MAP] using ih
      rw [hm, hi]
/- HOL4: ∃cs p1 p2.
    compile_inc LN [(10,0,LetCall 0 0 11 [] (Op (BlockOp (Cons 7)) []),empty_metadata)] = (cs,p1) ∧
    compile_inc cs [(12,0,Call 0 (SOME 10) [] NONE,empty_metadata)] = (cs,p2) ∧
    p2 = [(12,0,Let [] (LetCall 0 0 11 [] (Op (BlockOp (Cons 7)) [])),empty_metadata)] -/
theorem incremental_wrapper_example : ∃ cs p1 p2,
    compile_inc LN [(10,0,.LetCall 0 0 11 [] (.Op (.BlockOp (.Cons 7)) []),empty_metadata)] = (cs,p1) ∧
    compile_inc cs [(12,0,.Call 0 (some 10) [] none,empty_metadata)] = (cs,p2) ∧
    p2 = [(12,0,.Let [] (.LetCall 0 0 11 [] (.Op (.BlockOp (.Cons 7)) [])),empty_metadata)] := by
  refine ⟨insert 10 (0,.LetCall 0 0 11 [] (.Op (.BlockOp (.Cons 7)) [])) LN,
    [(10,0,.LetCall 0 0 11 [] (.Op (.BlockOp (.Cons 7)) []),empty_metadata)],_,?_,?_,rfl⟩
  · simp [compile_inc,inline_all,inline_exp,inline_exps,remove_ticks_exp,remove_ticks_exps,
      wrapper_ok,canonical_wrapper]
  · simp [compile_inc,inline_all,inline_exp,inline_exps,remove_ticks_exp,remove_ticks_exps,
      wrapper_ok,canonical_wrapper,_root_.Aux.lookup_insert,bvi_mk_tick]
/- HOL4: ∀name arity body. canonical_wrapper name arity body ⇔
      ∃rets ticks worker tag. worker ≠ name ∧
        body = bvi$LetCall rets ticks worker (GENLIST bvi$Var arity)
            (bvi$Op (BlockOp (Cons tag)) (REVERSE (GENLIST bvi$Var rets))) -/
theorem canonical_wrapper_thm : ∀ name arity body, canonical_wrapper name arity body ↔
    ∃ rets ticks worker tag, worker ≠ name ∧ body =
      .LetCall rets ticks worker (GENLIST bvi.Var arity) (.Op (.BlockOp (.Cons tag)) (GENLIST bvi.Var rets).reverse) := by
  intro name arity body
  constructor
  · intro h
    unfold canonical_wrapper at h
    split at h
    · rename_i rets ticks worker args tag rvs
      obtain ⟨h1,h2,h3⟩ := h
      rw [Aux.M11PartD.ofFnGenlist bvi.Var] at h2 h3
      exact ⟨rets,ticks,worker,tag,h1,by rw [h2,h3]⟩
    · cases h
  · rintro ⟨rets,ticks,worker,tag,h,rfl⟩
    exact ⟨h,(Aux.M11PartD.ofFnGenlist bvi.Var arity).symm,
      congrArg List.reverse (Aux.M11PartD.ofFnGenlist bvi.Var rets).symm⟩
/- HOL4: wrapper_ok name arity body ⇒ inline_exp cs body = body -/
theorem wrapper_ok_inline_exp (name arity body cs) : wrapper_ok name arity body → inline_exp cs body = body := by
  intro h
  obtain ⟨rets,ticks,worker,tag,_,rfl⟩ := (canonical_wrapper_thm _ _ _).1 h
  simp only [inline_exp,inline_exps_REVERSE,inline_exps_GENLIST_Var]
/- HOL4: ∀cs prog. MAP FST (SND (inline_all cs prog)) = MAP FST prog -/
theorem inline_all_MAP_FST {α : Type} : ∀ cs (prog : List (Nat × Nat × bvi.exp × α)),
    (inline_all cs prog).2.map Prod.fst = prog.map Prod.fst := by
  intro cs prog
  induction prog generalizing cs with
  | nil => simp [inline_all]
  | cons p ps ih =>
      rcases p with ⟨name,arity,body,md⟩
      simp [inline_all, ih]
/- HOL4: ∀prog. MAP FST (MAP (λ(name,arity,body,md).
      (name,arity,remove_ticks_exp body,md)) prog) = MAP FST prog -/
theorem MAP_FST_remove_ticks_prog {α β γ : Type} : ∀ prog : List (α × β × bvi.exp × γ),
    (prog.map (fun (name,arity,body,md) => (name,arity,remove_ticks_exp body,md))).map Prod.fst = prog.map Prod.fst := by
  intro prog
  simp
/- HOL4: compile_inc cs prog = (cs1,prog1) ⇒ MAP FST prog1 = MAP FST prog -/
theorem compile_inc_MAP_FST {α : Type} (cs cs1 prog1) (prog : List (Nat × Nat × bvi.exp × α)) :
    compile_inc cs prog = (cs1,prog1) → prog1.map Prod.fst = prog.map Prod.fst := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [compile_inc] at h2
  calc
    prog1.map Prod.fst = ((inline_all cs prog).2.map
        (fun (name,arity,body,md) => (name,arity,remove_ticks_exp body,md))).map Prod.fst :=
          congrArg (List.map Prod.fst) h2.symm
    _ = (inline_all cs prog).2.map Prod.fst := by simp
    _ = prog.map Prod.fst := inline_all_MAP_FST cs prog
/- HOL4: compile_inc cs prog = (cs1,prog1) ∧ ALL_DISTINCT (MAP FST prog) ⇒ ALL_DISTINCT (MAP FST prog1) -/
theorem compile_inc_ALL_DISTINCT {α : Type} (cs cs1 prog1) (prog : List (Nat × Nat × bvi.exp × α)) :
    compile_inc cs prog = (cs1,prog1) ∧ ALL_DISTINCT (prog.map Prod.fst) → ALL_DISTINCT (prog1.map Prod.fst) := by
  intro h
  have hf := compile_inc_MAP_FST cs cs1 prog1 prog h.1
  rw [hf]
  exact h.2
/- HOL4: (∀e. get_code_labels (remove_ticks_exp e) = get_code_labels e) ∧
  (∀es. BIGUNION (set (MAP get_code_labels (remove_ticks_exps es))) = BIGUNION (set (MAP get_code_labels es))) -/
theorem remove_ticks_get_code_labels :
    (∀ e, get_code_labels (remove_ticks_exp e) = get_code_labels e) ∧
    (∀ es, BIGUNION (LIST_TO_SET ((remove_ticks_exps es).map get_code_labels)) = BIGUNION (LIST_TO_SET (es.map get_code_labels))) := by
  refine ⟨Aux.M11PartD.ticksLabels, fun es => ?_⟩
  rw [Aux.M11PartD.labelsList,Aux.M11PartD.labelsList]
  exact Aux.M11PartD.ticksLabelsList es
/- HOL4: ∀prog. BIGUNION (set (MAP (get_code_labels o FST o SND o SND)
      (MAP (λ(name,arity,body,md). (name,arity,remove_ticks_exp body,md)) prog))) =
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) prog)) -/
theorem remove_ticks_prog_code_labels {α β γ : Type} : ∀ prog : List (α × β × bvi.exp × γ),
    BIGUNION (LIST_TO_SET ((prog.map (fun (n,a,e,md) => (n,a,remove_ticks_exp e,md))).map (fun q => get_code_labels q.2.2.1))) =
    BIGUNION (LIST_TO_SET (prog.map (fun q => get_code_labels q.2.2.1))) := by
  intro prog
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  rintro ⟨n,a,e,md⟩ _
  exact Aux.M11PartD.ticksLabels e
/- HOL4: compile_inc cs prog = (cs1,prog1) ⇒
  BIGUNION (set (MAP (get_code_labels o FST o SND o SND) prog1)) =
  BIGUNION (set (MAP (get_code_labels o FST o SND o SND) (SND (inline_all cs prog)))) -/
theorem compile_inc_code_labels {α : Type} (cs cs1 prog1) (prog : List (Nat × Nat × bvi.exp × α)) :
    compile_inc cs prog = (cs1,prog1) →
    BIGUNION (LIST_TO_SET (prog1.map (fun q => get_code_labels q.2.2.1))) =
    BIGUNION (LIST_TO_SET ((inline_all cs prog).2.map (fun q => get_code_labels q.2.2.1))) := by
  intro h
  cases h
  exact remove_ticks_prog_code_labels _
/- HOL4: lookup n cs = SOME (arity,body) ⇒ bviProps$get_code_labels body ⊆ cache_code_labels cs -/
theorem lookup_cache_code_labels (n cs arity body) : lookup n cs = some (arity,body) →
    SUBSET (get_code_labels body) (cache_code_labels cs) :=
  fun h x hx => Aux.M11PartD.cacheLabels n cs arity body h x hx
/- HOL4: ∀name arity body cs. cache_code_labels (insert name (arity,body) cs) ⊆
      get_code_labels body ∪ cache_code_labels cs -/
theorem cache_code_labels_insert : ∀ name arity body cs,
    SUBSET (cache_code_labels (insert name (arity,body) cs)) (UNION (get_code_labels body) (cache_code_labels cs)) := by
  rintro name arity body cs x ⟨q,hq,hx⟩
  obtain ⟨k,hk⟩ := (_root_.Aux.mem_toList _ _).1 hq
  rw [_root_.Aux.lookup_insert] at hk
  split at hk
  · cases hk
    exact Or.inl hx
  · exact Or.inr ⟨q,(_root_.Aux.mem_toList _ _).2 ⟨k,hk⟩,hx⟩
/- HOL4: ∀n e. get_code_labels (bvi_mk_tick n e) = get_code_labels e -/
theorem bvi_mk_tick_get_code_labels : ∀ n e, get_code_labels (bvi_mk_tick n e) = get_code_labels e := by
  intro n e
  induction n with
  | zero => rfl
  | succ n ih => simp [bvi_mk_tick, get_code_labels, ih]
/- HOL4: (∀cs e. get_code_labels (inline_exp cs e) ⊆ get_code_labels e ∪ cache_code_labels cs) ∧
  (∀cs es. BIGUNION (set (MAP get_code_labels (inline_exps cs es))) ⊆
       BIGUNION (set (MAP get_code_labels es)) ∪ cache_code_labels cs) -/
theorem inline_exp_code_labels :
    (∀ cs e, SUBSET (get_code_labels (inline_exp cs e)) (UNION (get_code_labels e) (cache_code_labels cs))) ∧
    (∀ cs es, SUBSET (BIGUNION (LIST_TO_SET ((inline_exps cs es).map get_code_labels)))
      (UNION (BIGUNION (LIST_TO_SET (es.map get_code_labels))) (cache_code_labels cs))) := by
  refine ⟨fun cs e k => Aux.M11PartD.inlineLabels cs k e, fun cs es k => ?_⟩
  rw [Aux.M11PartD.labelsList,Aux.M11PartD.labelsList]
  exact Aux.M11PartD.inlineLabelsList cs k es
/- HOL4: ∀cs prog. BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) (SND (inline_all cs prog)))) ⊆
      BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) prog)) ∪ cache_code_labels cs -/
theorem inline_all_code_labels {α : Type} : ∀ cs (prog : List (Nat × Nat × bvi.exp × α)),
    SUBSET (BIGUNION (LIST_TO_SET ((inline_all cs prog).2.map (fun q => get_code_labels q.2.2.1))))
      (UNION (BIGUNION (LIST_TO_SET (prog.map (fun q => get_code_labels q.2.2.1)))) (cache_code_labels cs)) := by
  intro cs prog x hx
  rw [Aux.M11PartD.bigIff] at hx
  show BIGUNION _ x ∨ _
  rw [Aux.M11PartD.bigIff]
  induction prog generalizing cs with
  | nil =>
    simp only [inline_all] at hx
    obtain ⟨q,hq,_⟩ := hx
    cases hq
  | cons p prog ih =>
    obtain ⟨name,arity,body,md⟩ := p
    simp only [inline_all] at hx
    obtain ⟨q,hq,hx⟩ := hx
    have hb := inline_exp_code_labels.1 cs body x
    rcases List.mem_cons.1 hq with rfl | hq
    · rcases hb hx with h | h
      · exact Or.inl ⟨_,List.mem_cons_self,h⟩
      · exact Or.inr h
    · rcases ih _ ⟨q,hq,hx⟩ with ⟨q',hq',h⟩ | h
      · exact Or.inl ⟨_,List.mem_cons_of_mem _ hq',h⟩
      · split at h
        · rcases cache_code_labels_insert _ _ _ _ x h with h | h
          · rcases hb h with h | h
            · exact Or.inl ⟨_,List.mem_cons_self,h⟩
            · exact Or.inr h
          · exact Or.inr h
        · exact Or.inr h
/- HOL4: compile_prog prog = (cs1,prog1) ⇒
  BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) prog1)) ⊆
    BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) prog)) -/
theorem compile_prog_code_labels {α : Type} (cs1 prog1) (prog : List (Nat × Nat × bvi.exp × α)) :
    compile_prog prog = (cs1,prog1) →
    SUBSET (BIGUNION (LIST_TO_SET (prog1.map (fun q => get_code_labels q.2.2.1))))
      (BIGUNION (LIST_TO_SET (prog.map (fun q => get_code_labels q.2.2.1)))) := by
  intro h x hx
  rw [compile_inc_code_labels LN cs1 prog1 prog h] at hx
  rcases inline_all_code_labels LN prog x hx with h | ⟨q,hq,_⟩
  · exact h
  · obtain ⟨k,hk⟩ := (_root_.Aux.mem_toList _ _).1 hq
    rw [_root_.Aux.lookup_LN] at hk
    cases hk
/- HOL4: ∀cs old name value. subspt cs old ∧ name ∉ domain old ⇒
    subspt (insert name value cs) (union old (insert name value LN)) -/
theorem subspt_insert_union_fresh {α : Type} : ∀ (cs old : HOL.spt α) name value,
    subspt cs old ∧ ¬domain old name → subspt (insert name value cs) (union old (insert name value LN)) := by
  rintro cs old name value ⟨hs,hd⟩
  refine Aux.M11PartD.subsptOf _ _ (fun k v hk => ?_)
  rw [_root_.Aux.lookup_insert] at hk
  rw [_root_.Aux.lookup_union,_root_.Aux.lookup_insert]
  split at hk
  · rename_i hn
    subst hn
    rw [_root_.Aux.domain_iff] at hd
    rcases ho : lookup k old with _ | w
    · rw [if_pos rfl]
      exact hk
    · exact absurd ⟨w,ho⟩ hd
  · rw [_root_.Aux.subspt_lookup _ _ _ _ hs hk]
/- HOL4: md_off LN = LN ∧
  md_off (insert k (arity,body,md) code) = insert k (arity,body) (md_off code) ∧
  md_off (union code code1) = union (md_off code) (md_off code1) ∧
  domain (md_off code) = domain code ∧
  lookup k (md_off code) = OPTION_MAP (I ## FST) (lookup k code) -/
theorem md_off_simps (k arity body md code code1) : md_off LN = LN ∧
    md_off (insert k (arity,body,md) code) = insert k (arity,body) (md_off code) ∧
    md_off (union code code1) = union (md_off code) (md_off code1) ∧
    domain (md_off code) = domain code ∧
    lookup k (md_off code) = Option.map (fun q => (q.1,q.2.1)) (lookup k code) := by
  refine ⟨rfl, Aux.M11PartD.mapInsert _ _ _ _, Aux.M11PartD.mapUnion _ _ _,
    Aux.M11PartD.domainMap _ _, ?_⟩
  exact _root_.Aux.lookup_map _ _ _
/- HOL4: ∀prog cs old final_cache out.
    inline_all cs prog = (final_cache,out) ∧ subspt cs old ∧
    DISJOINT (set (MAP FST prog)) (domain old) ∧ ALL_DISTINCT (MAP FST prog) ⇒
    subspt final_cache (union old (md_off (fromAList out))) -/
theorem inline_all_cache_subspt : ∀ prog cs old final_cache out,
    inline_all cs prog = (final_cache,out) ∧ subspt cs old ∧
    DISJOINT (LIST_TO_SET (prog.map Prod.fst)) (domain old) ∧ ALL_DISTINCT (prog.map Prod.fst) →
    subspt final_cache (union old (md_off (fromAList out))) := by
  intro prog
  induction prog with
  | nil =>
    rintro cs old final_cache out ⟨h,hs,_,_⟩
    simp only [inline_all] at h
    cases h
    exact Aux.M11PartD.subsptUnion _ _ _ hs
  | cons p prog ih =>
    obtain ⟨name,arity,body,md⟩ := p
    rintro cs old final_cache out ⟨h,hs,hd,ha⟩
    simp only [inline_all] at h
    cases h
    rw [Aux.M11PartD.disjIff] at hd
    have hn : ¬ domain old name := hd name List.mem_cons_self
    have hD : DISJOINT (LIST_TO_SET (prog.map Prod.fst))
        (domain (union old (insert name (arity,inline_exp cs body) LN))) := by
      rw [Aux.M11PartD.disjIff]
      intro x hx hdx
      rw [_root_.Aux.domain_iff,_root_.Aux.lookup_union,_root_.Aux.lookup_insert,
        _root_.Aux.lookup_LN] at hdx
      have hdo := hd x (List.mem_cons_of_mem _ hx)
      rw [_root_.Aux.domain_iff] at hdo
      rcases ho : lookup x old with _ | w
      · rw [ho] at hdx
        by_cases hkn : x = name
        · subst hkn
          exact ha.1 hx
        · rw [if_neg hkn] at hdx
          obtain ⟨_,hdx⟩ := hdx
          cases hdx
      · exact hdo ⟨w,ho⟩
    have key := fun cs1 h1 => ih cs1 _ _ _ ⟨rfl,h1,hD,ha.2⟩
    refine Aux.M11PartD.subsptOf _ _ (fun k v hk => ?_)
    have := _root_.Aux.subspt_lookup _ _ _ _ (key _ (by
      split
      · exact subspt_insert_union_fresh _ _ _ _ ⟨hs,hn⟩
      · exact Aux.M11PartD.subsptUnion _ _ _ hs)) hk
    rw [_root_.Aux.lookup_union,_root_.Aux.lookup_union,_root_.Aux.lookup_insert,
      _root_.Aux.lookup_LN] at this
    rw [_root_.Aux.lookup_union,fromAList,(md_off_simps _ _ _ _ _ LN).2.1,
      _root_.Aux.lookup_insert]
    rcases ho : lookup k old with _ | w
    · rw [ho] at this
      by_cases hkn : k = name
      · rw [if_pos hkn] at this ⊢
        exact this
      · rw [if_neg hkn] at this ⊢
        exact this
    · rw [ho] at this
      exact this
/- HOL4: ∀c x y. exp_rel c x y ⇒ ∀c1. subspt c c1 ⇒ exp_rel c1 x y -/
theorem exp_rel_mono : ∀ c x y, exp_rel c x y → ∀ c1, subspt c c1 → exp_rel c1 x y := by
  intro c x y h c1 hs
  exact Aux.M11PartD.relMono c c1 hs x y h
/- HOL4: LIST_REL (exp_rel c) xs ys ∧ subspt c c1 ⇒ LIST_REL (exp_rel c1) xs ys -/
theorem exp_rel_mono_list (c c1 xs ys) : LIST_REL (exp_rel c) xs ys ∧ subspt c c1 → LIST_REL (exp_rel c1) xs ys := by
  rintro ⟨h,hs⟩
  rw [← Aux.M11PartD.listIff] at h ⊢
  exact Aux.M11PartD.relMonoList c c1 hs _ _ h
/- HOL4: (evaluate (es,env,t) = (res,t1) ∧ exp_rel t.code x y ⇒ exp_rel t1.code x y) ∧
  (evaluate (es,env,t) = (res,t1) ∧ LIST_REL (exp_rel t.code) xs ys ⇒ LIST_REL (exp_rel t1.code) xs ys) -/
theorem exp_rel_evaluate_mono {κ φ : Type} (es env res x y xs ys) (t t1 : state κ φ) :
    (evaluate (es,env,t) = (res,t1) ∧ exp_rel t.code x y → exp_rel t1.code x y) ∧
    (evaluate (es,env,t) = (res,t1) ∧ LIST_REL (exp_rel t.code) xs ys → LIST_REL (exp_rel t1.code) xs ys) :=
  ⟨fun ⟨h,k⟩ => exp_rel_mono _ _ _ k _ (evaluate_code_mono _ _ _ _ _ h),
   fun ⟨h,k⟩ => exp_rel_mono_list _ _ _ _ ⟨k,evaluate_code_mono _ _ _ _ _ h⟩⟩
end Statements
end bvi_inlineProof

namespace Aux.M11PartD

mutual
  theorem exp_rel_refl_aux (c : HOL.num_map (Nat × bvi.exp × backend_common.metadata)) :
      ∀ e : bvi.exp, bvi_inlineProof.exp_rel c e e
    | .Var n => bvi_inlineProof.exp_rel.Var n
    | .If x y z => bvi_inlineProof.exp_rel.If (exp_rel_refl_aux c x) (exp_rel_refl_aux c y) (exp_rel_refl_aux c z)
    | .Let xs e => bvi_inlineProof.exp_rel.Let (exp_list_refl_aux c xs) (exp_rel_refl_aux c e)
    | .Raise e => bvi_inlineProof.exp_rel.Raise (exp_rel_refl_aux c e)
    | .Tick e => bvi_inlineProof.exp_rel.Tick (exp_rel_refl_aux c e)
    | .Call ticks dest xs h =>
        bvi_inlineProof.exp_rel.Call ticks dest (exp_list_refl_aux c xs) (exp_opt_refl_aux c h)
    | .Force loc n => bvi_inlineProof.exp_rel.Force loc n
    | .Op op xs => bvi_inlineProof.exp_rel.Op op (exp_list_refl_aux c xs)
    | .LetCall rets ticks dest xs e =>
        bvi_inlineProof.exp_rel.LetCall rets ticks dest (exp_list_refl_aux c xs) (exp_rel_refl_aux c e)
    | .Return xs => bvi_inlineProof.exp_rel.Return (exp_list_refl_aux c xs)

  theorem exp_list_refl_aux (c : HOL.num_map (Nat × bvi.exp × backend_common.metadata)) :
      ∀ xs : List bvi.exp, bvi_inlineProof.Aux.exp_list c xs xs
    | [] => bvi_inlineProof.Aux.exp_list.nil
    | x :: xs => bvi_inlineProof.Aux.exp_list.cons (exp_rel_refl_aux c x) (exp_list_refl_aux c xs)

  theorem exp_opt_refl_aux (c : HOL.num_map (Nat × bvi.exp × backend_common.metadata)) :
      ∀ x : Option bvi.exp, bvi_inlineProof.Aux.exp_opt c x x
    | none => bvi_inlineProof.Aux.exp_opt.none
    | some x => bvi_inlineProof.Aux.exp_opt.some (exp_rel_refl_aux c x)
end

end Aux.M11PartD

namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps
section Statements
open bviProps bviSem sptree
open semanticPrimitives (Rval Rerr Rabort Rtype_error Rtimeout_error Rffi_error)

/- HOL4: ∀x c. exp_rel c x x -/
theorem exp_rel_refl : ∀ x c, exp_rel c x x := by
  intro x c
  exact Aux.M11PartD.exp_rel_refl_aux c x
/- HOL4: subspt cs (md_off c) ∧ LIST_REL (exp_rel c) es (inline_exps cs es) ⇒
  exp_rel c (Call ticks dest es NONE) (inline_exp cs (Call ticks dest es NONE)) -/
theorem inline_call_none_exp_rel (cs c es ticks dest) :
    subspt cs (md_off c) ∧ LIST_REL (exp_rel c) es (inline_exps cs es) →
    exp_rel c (.Call ticks dest es none) (inline_exp cs (.Call ticks dest es none)) :=
  fun ⟨h,_⟩ => Aux.M11PartD.inlineRel cs c h _
/- HOL4: subspt cs (md_off c) ⇒ (∀e. exp_rel c e (inline_exp cs e)) ∧
    (∀es. LIST_REL (exp_rel c) es (inline_exps cs es)) -/
theorem inline_exp_rel (cs c) : subspt cs (md_off c) →
    (∀ e, exp_rel c e (inline_exp cs e)) ∧ (∀ es, LIST_REL (exp_rel c) es (inline_exps cs es)) :=
  fun h => ⟨Aux.M11PartD.inlineRel cs c h,
    fun es => (Aux.M11PartD.listIff _ _ _).1 (Aux.M11PartD.inlineRelList cs c h es)⟩

/- HOL4: ∀exp env s n. evaluate ([bvi_mk_tick n exp],env,s) =
  if s.clock < n then (Rerr (Rabort Rtimeout_error),s with clock := 0)
  else evaluate ([exp],env,dec_clock n s) -/
theorem evaluate_bvi_mk_tick {κ φ : Type} : ∀ exp env (s : state κ φ) n,
    evaluate ([bvi_mk_tick n exp],env,s) =
      if s.clock < n then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
      else evaluate ([exp],env,dec_clock n s) :=
  Aux.M11PartD.evalMkTick

/- HOL4: ∀xs a s env. FST (evaluate (xs,a,s)) ≠ Rerr (Rabort Rtype_error) ⇒
  evaluate (xs,a ++ env,s) = evaluate (xs,a,s) -/
theorem evaluate_expand_env {κ φ : Type} : ∀ xs a (s : state κ φ) env,
    (evaluate (xs,a,s)).1 ≠ Rerr (Rabort Rtype_error) →
    evaluate (xs,a ++ env,s) = evaluate (xs,a,s) :=
  Aux.M11PartD.evalExpand

/- HOL4: ∀s t dest vs args exp. in_state_rel s t ∧ find_code dest vs s.code = SOME (args,exp) ⇒
  ∃exp1. find_code dest vs t.code = SOME (args,exp1) ∧ exp_rel t.code exp exp1 -/
theorem in_state_rel_find_code {κ φ : Type} : ∀ (s : state (HOL.num_map (Nat × bvi.exp) × κ) φ)
    (t : state κ φ) dest vs args exp,
    in_state_rel s t ∧ bvlSem.find_code dest vs s.code = some (args,exp) →
    ∃ exp1, bvlSem.find_code dest vs t.code = some (args,exp1) ∧ exp_rel t.code exp exp1 := by
  rintro s t dest vs args exp ⟨⟨_,_,_,_,_,_,_,_,_,_,hc⟩,h⟩
  unfold bvlSem.find_code at h ⊢
  rcases dest with _ | l
  · dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hv
      rw [if_neg hv]
      split at h
      · rename_i l hl
        split at h
        · rename_i n x md hk
          obtain ⟨e1,h1,h2⟩ := hc _ _ _ _ hk
          rw [h1]
          dsimp only
          split at h
          · rename_i hn
            cases h
            rw [if_pos hn]
            exact ⟨_,rfl,h2⟩
          · cases h
        · cases h
      · cases h
  · dsimp only at h ⊢
    split at h
    · rename_i n x md hk
      obtain ⟨e1,h1,h2⟩ := hc _ _ _ _ hk
      rw [h1]
      dsimp only
      split at h
      · rename_i hn
        cases h
        rw [if_pos hn]
        exact ⟨_,rfl,h2⟩
      · cases h
    · cases h

/- HOL4: inline_all_ALOOKUP -/
theorem inline_all_ALOOKUP : ∀ (prog : List (Nat × Nat × bvi.exp × metadata))
    (cs : HOL.num_map (Nat × bvi.exp)) (old_target : HOL.num_map (Nat × bvi.exp × metadata))
    (final_cache : HOL.num_map (Nat × bvi.exp)) (out : List (Nat × Nat × bvi.exp × metadata))
    (k wanted_arity : Nat) (wanted_body : bvi.exp) (wanted_md : metadata),
    inline_all cs prog = (final_cache,out) ∧ subspt cs (md_off old_target) ∧
    DISJOINT (LIST_TO_SET (prog.map Prod.fst)) (domain old_target) ∧ ALL_DISTINCT (prog.map Prod.fst) ∧
    ALOOKUP prog k = some (wanted_arity,wanted_body,wanted_md) →
    ∃ body1, ALOOKUP out k = some (wanted_arity,body1,wanted_md) ∧
      exp_rel (union old_target (fromAList out)) wanted_body body1 := by
  intro prog
  induction prog with
  | nil =>
    rintro cs old fc out k a b md ⟨_,_,_,_,h⟩
    cases h
  | cons p prog ih =>
    obtain ⟨name,arity,body,md0⟩ := p
    rintro cs old fc out k a b md ⟨h,hs,hd,ha,hl⟩
    simp only [inline_all] at h
    cases h
    rw [Aux.M11PartD.disjIff] at hd
    have hn : ¬ domain old name := hd name List.mem_cons_self
    unfold ALOOKUP at hl ⊢
    by_cases hk : name = k
    · rw [if_pos hk] at hl ⊢
      cases hl
      refine ⟨_,rfl,Aux.M11PartD.inlineRel cs _ ?_ _⟩
      rw [(md_off_simps 0 0 (.Var 0) default _ _).2.2.1]
      exact Aux.M11PartD.subsptUnion _ _ _ hs
    · rw [if_neg hk] at hl ⊢
      have hD : DISJOINT (LIST_TO_SET (prog.map Prod.fst))
          (domain (union old (insert name (arity,inline_exp cs body,md0) LN))) := by
        rw [Aux.M11PartD.disjIff]
        intro x hx hdx
        rw [_root_.Aux.domain_iff,_root_.Aux.lookup_union,_root_.Aux.lookup_insert,
          _root_.Aux.lookup_LN] at hdx
        have hdo := hd x (List.mem_cons_of_mem _ hx)
        rw [_root_.Aux.domain_iff] at hdo
        rcases ho : lookup x old with _ | w
        · rw [ho] at hdx
          by_cases hkn : x = name
          · subst hkn
            exact ha.1 hx
          · rw [if_neg hkn] at hdx
            obtain ⟨_,hdx⟩ := hdx
            cases hdx
        · exact hdo ⟨w,ho⟩
      have key := fun cs1 h1 => ih cs1 (union old (insert name (arity,inline_exp cs body,md0) LN))
        _ _ k a b md ⟨rfl,h1,hD,ha.2,hl⟩
      obtain ⟨b1,h1,h2⟩ := key (if wrapper_ok name arity (inline_exp cs body)
        then insert name (arity,inline_exp cs body) cs else cs) (by
          rw [(md_off_simps 0 0 (.Var 0) default _ _).2.2.1,
            (md_off_simps name arity (inline_exp cs body) md0 LN LN).2.1]
          split
          · exact subspt_insert_union_fresh _ _ _ _ ⟨hs,by
              rw [(md_off_simps 0 0 (.Var 0) default old LN).2.2.2.1]; exact hn⟩
          · exact Aux.M11PartD.subsptUnion _ _ _ hs)
      refine ⟨b1,h1,exp_rel_mono _ _ _ h2 _ (Aux.M11PartD.subsptOf _ _ (fun j v hj => ?_))⟩
      rw [_root_.Aux.lookup_union,_root_.Aux.lookup_union,_root_.Aux.lookup_insert,
        _root_.Aux.lookup_LN] at hj
      rw [_root_.Aux.lookup_union,fromAList,_root_.Aux.lookup_insert]
      rcases ho : lookup j old with _ | w
      · rw [ho] at hj
        by_cases hkn : j = name
        · rw [if_pos hkn] at hj ⊢
          exact hj
        · rw [if_neg hkn] at hj ⊢
          exact hj
      · rw [ho] at hj
        exact hj

/- HOL4: Theorem do_app_state_swap = bviPropsTheory.do_app_cfg_swap -/
theorem do_app_state_swap {κ κ' φ ψ : Type} : ∀ (op : closLang.op) (args : List bvlSem.v)
    (s : state κ φ) (t : state κ' ψ) (value : bvlSem.v) (s1 : state κ φ)
    (error : semanticPrimitives.error_result exn_or_ret),
    op ≠ .Install →
    ((do_app op args s = Rval (value,s1) ∧ SUBSET (domain s.code) (domain t.code) →
      do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} =
      Rval (value,{t with refs := s1.refs, clock := s1.clock, global := s1.global, ffi := s1.ffi, arch_width := s1.arch_width, ptr_eq_oracle := s1.ptr_eq_oracle})) ∧
     (do_app op args s = Rerr error ∧
       (SUBSET (domain t.code) (domain s.code) ∨ error ≠ Rabort Rtype_error) →
      do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} = Rerr error)) :=
  fun op args s t value s1 error => do_app_cfg_swap op args value error s s1 t

/- HOL4: do_app_state_swap_Rval -/
theorem do_app_state_swap_Rval {κ κ' φ : Type} : ∀ (op : closLang.op) (args : List bvlSem.v)
    (s : state κ φ) (source_state : state κ φ) (t : state κ' φ) (value : bvlSem.v),
    op ≠ .Install ∧ do_app op args s = Rval (value,source_state) ∧
    SUBSET (domain s.code) (domain t.code) →
    do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} =
    Rval (value,{t with refs := source_state.refs, clock := source_state.clock, global := source_state.global, ffi := source_state.ffi, arch_width := source_state.arch_width, ptr_eq_oracle := source_state.ptr_eq_oracle}) :=
  fun op args s s1 t value ⟨hI,h,hs⟩ =>
    (do_app_state_swap op args s t value s1 (Rabort Rtype_error) hI).1 ⟨h,hs⟩

/- HOL4: do_app_state_swap_Rerr -/
theorem do_app_state_swap_Rerr {κ κ' φ : Type} : ∀ (op : closLang.op) (args : List bvlSem.v)
    (s : state κ φ) (t : state κ' φ)
    (error : semanticPrimitives.error_result exn_or_ret),
    op ≠ .Install ∧ do_app op args s = Rerr error ∧
    (SUBSET (domain t.code) (domain s.code) ∨ error ≠ Rabort Rtype_error) →
    do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} = Rerr error :=
  fun op args s t error ⟨hI,h,hs⟩ =>
    (do_app_state_swap op args s t default s error hI).2 ⟨h,hs⟩

/- HOL4: inline_all_head_names -/
theorem inline_all_head_names {α : Type} : ∀ (cs : HOL.num_map (Nat × bvi.exp)) (name arity : Nat)
    (body : bvi.exp) (md : α) (rest out : List (Nat × Nat × bvi.exp × α))
    (final_cache : HOL.num_map (Nat × bvi.exp)),
    inline_all cs ((name,arity,body,md)::rest) = (final_cache,out) →
    ∃ tail, out = (name,arity,inline_exp cs body,md)::tail ∧ tail.map Prod.fst = rest.map Prod.fst := by
  intro cs name arity body md rest out final_cache h
  simp only [inline_all] at h
  cases h
  exact ⟨_,rfl,inline_all_MAP_FST _ _⟩

/- HOL4: inline_all_lookup_union -/
theorem inline_all_lookup_union : ∀ (cs : HOL.num_map (Nat × bvi.exp))
    (prog : List (Nat × Nat × bvi.exp × metadata)) (final_cache : HOL.num_map (Nat × bvi.exp))
    (out : List (Nat × Nat × bvi.exp × metadata)) (source target : HOL.num_map (Nat × bvi.exp × metadata))
    (k arity : Nat) (exp : bvi.exp) (md : metadata),
    inline_all cs prog = (final_cache,out) ∧ subspt cs (md_off target) ∧ domain target = domain source ∧
    (∀ k arity exp md, lookup k source = some (arity,exp,md) →
      ∃ exp1, lookup k target = some (arity,exp1,md) ∧ exp_rel target exp exp1) ∧
    DISJOINT (LIST_TO_SET (prog.map Prod.fst)) (domain target) ∧ ALL_DISTINCT (prog.map Prod.fst) →
    lookup k (union source (fromAList prog)) = some (arity,exp,md) →
    ∃ exp1, lookup k (union target (fromAList out)) = some (arity,exp1,md) ∧
      exp_rel (union target (fromAList out)) exp exp1 := by
  rintro cs prog fc out source target k arity exp md ⟨h,hs,hdom,hrel,hd,ha⟩ hl
  rw [_root_.Aux.lookup_union,_root_.Aux.lookup_fromAList] at hl
  rw [_root_.Aux.lookup_union,_root_.Aux.lookup_fromAList]
  rcases hk : lookup k source with _ | ⟨a,e,m⟩
  · rw [hk] at hl
    have hnt : lookup k target = none := by
      rcases ht : lookup k target with _ | w
      · rfl
      · have : domain target k := (_root_.Aux.domain_iff _ _).2 ⟨w,ht⟩
        rw [hdom,_root_.Aux.domain_iff,hk] at this
        obtain ⟨_,this⟩ := this
        cases this
    rw [hnt]
    exact inline_all_ALOOKUP prog cs target fc out k arity exp md ⟨h,hs,hd,ha,hl⟩
  · rw [hk] at hl
    cases hl
    obtain ⟨e1,h1,h2⟩ := hrel _ _ _ _ hk
    rw [h1]
    exact ⟨e1,rfl,exp_rel_mono _ _ _ h2 _
      (Aux.M11PartD.subsptUnion _ _ _ (Aux.M11PartD.subsptRefl _))⟩

/- HOL4: do_install args s = Rerr error ⇒ error = Rabort Rtype_error -/
theorem do_install_Rerr_type {α κ φ : Type} : ∀ (args : List bvlSem.v) (s : state κ φ)
    (error : semanticPrimitives.error_result α),
    do_install args s = Rerr error → error = Rabort Rtype_error :=
  fun _ _ _ h => Aux.M11PartD.installErr _ _ _ h

/- HOL4: in_state_rel s1 t1 ⇒ case do_install a s1 of ... -/
theorem in_state_rel_do_install {α β κ φ : Type}
    (s1 : state (HOL.num_map (Nat × bvi.exp) × κ) φ) (t1 : state κ φ) (a : List bvlSem.v) :
    in_state_rel s1 t1 →
    match do_install (α := α) a s1 with
    | Rerr err => err ≠ Rabort Rtype_error → do_install (α := α) a t1 = Rerr err
    | Rval (v,s2) => ∃ t2, in_state_rel s2 t2 ∧ do_install (α := β) a t1 = Rval (v,t2) := by
  intro hrel
  rcases h : do_install (α := α) a s1 with ⟨v,s2⟩ | e
  rotate_left
  · intro hne
    exact absurd (do_install_Rerr_type _ _ _ h) hne
  obtain ⟨⟨v1,v2,bytes,data,k,q,ps,rfl,hb,hd,hp,hn,hu,hc,rfl⟩,rfl⟩ :=
    (Aux.M11PartD.installIff _ _ _ _).1 h
  obtain ⟨hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8,hr9,hr10,hr11⟩ := hrel
  refine ⟨Aux.M11PartD.installed t1,?_,(Aux.M11PartD.installIff _ _ _ _).2 ⟨?_,rfl⟩⟩
  all_goals
    rcases ho : s1.compile_oracle 0 with ⟨⟨cs,cfg⟩,progs⟩
    rw [ho] at hp hn hu hc hr8
    dsimp only at hp hn hu hc hr8
    rcases hi : inline_all cs progs with ⟨cs1,progs1⟩
    have ht0 : t1.compile_oracle 0 = (cfg,progs1) := by
      rw [hr7]
      simp only [in_co,ho,hi]
    have hm : progs1.map Prod.fst = progs.map Prod.fst := by
      have := inline_all_MAP_FST cs progs
      rw [hi] at this
      exact this
    rw [hr9] at hc
    simp only [in_cc,hi] at hc
    rcases hq : t1.compile cfg progs1 with _ | ⟨b1,d1,cfg1⟩
    · rw [hq] at hc
      cases hc
    rw [hq] at hc
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl,hc⟩ := hc
    have hD : DISJOINT (LIST_TO_SET (progs.map Prod.fst)) (domain t1.code) := by
      rw [Aux.M11PartD.disjIff,hr10]
      intro x hx
      obtain ⟨p,hp1,rfl⟩ := List.mem_map.1 hx
      exact hn p hp1
    have hA := (_root_.Aux.ALL_DISTINCT_iff _).2 hu
  · unfold Aux.M11PartD.installed
    refine ⟨hr1,hr2,hr3,hr4,hr5,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only
    · rw [hr6]
    · rw [hr7]
      rfl
    · rw [show (0:Nat)+1 = 1 from rfl,← hc,ht0,(md_off_simps 0 0 (.Var 0) default _ _).2.2.1]
      refine inline_all_cache_subspt progs cs _ _ _ ⟨hi,hr8,?_,hA⟩
      rw [(md_off_simps 0 0 (.Var 0) default _ LN).2.2.2.1]
      exact hD
    · exact hr9
    · funext x
      apply propext
      rw [ho,ht0]
      have hx := congrFun hr10 x
      simp only [_root_.Aux.domain_iff,_root_.Aux.lookup_union,_root_.Aux.lookup_fromAList,
        eq_iff_iff] at hx ⊢
      have k1 := Aux.M11PartD.alKeys progs1 x
      have k2 := Aux.M11PartD.alKeys progs x
      rw [hm] at k1
      rcases h1 : lookup x s1.code with _ | w1 <;> rcases h2 : lookup x t1.code with _ | w2
      · exact k1.trans k2.symm
      · rw [h1,h2] at hx
        obtain ⟨_,hx⟩ := hx.1 ⟨_,rfl⟩
        cases hx
      · rw [h1,h2] at hx
        obtain ⟨_,hx⟩ := hx.2 ⟨_,rfl⟩
        cases hx
      · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
    · intro j arity e md hj
      rw [ho] at hj
      rw [ht0]
      exact inline_all_lookup_union cs progs cs1 progs1 s1.code t1.code j arity e md
        ⟨hi,hr8,hr10,hr11,hD,hA⟩ hj
  · subst hp
    rcases progs1 with _ | ⟨⟨k1,q1⟩,ps1⟩
    · cases hm
    simp only [List.map_cons,List.cons.injEq] at hm
    obtain ⟨rfl,hm⟩ := hm
    refine ⟨v1,v2,b1,d1,k1,q1,ps1,rfl,?_,hd,?_,?_,?_,?_,rfl⟩
    · rw [hr1]
      exact hb
    · rw [ht0]
    · rw [ht0,hr10]
      intro p hp
      have : p.1 ∈ ((k1,q)::ps).map Prod.fst := by
        rw [List.map_cons,← hm]
        exact List.mem_map.2 ⟨p,hp,rfl⟩
      obtain ⟨p',hp1,hp2⟩ := List.mem_map.1 this
      rw [← hp2]
      exact hn p' hp1
    · rw [ht0]
      simp only [List.map_cons] at hu ⊢
      rw [hm]
      exact hu
    · rw [ht0]
      dsimp only
      rw [hq,hr7]
      exact congrArg (fun z => some (b1,d1,z)) (congrArg Prod.snd hc)

/- HOL4: in_state_rel s1 t1 ⇒ case do_app op a s1 of ... -/
theorem in_do_app_lemma {κ φ : Type}
    (s1 : state (HOL.num_map (Nat × bvi.exp) × κ) φ) (t1 : state κ φ)
    (op : closLang.op) (a : List bvlSem.v) : in_state_rel s1 t1 →
    match do_app op a s1 with
    | Rerr err => err ≠ Rabort Rtype_error → do_app op a t1 = Rerr err
    | Rval (v,s2) => ∃ t2, in_state_rel s2 t2 ∧ do_app op a t1 = Rval (v,t2) := by
  intro hrel
  by_cases hI : op = .Install
  · subst hI
    simp only [Aux.M11PartD.doAppInstall]
    have key := in_state_rel_do_install (α := exn_or_ret) (β := exn_or_ret) s1 t1 a hrel
    rcases h : do_install (α := exn_or_ret) a s1 with ⟨v,s2⟩ | e
    · rw [h] at key
      exact key
    · rw [h] at key
      exact key
  · obtain ⟨hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8,hr9,hr10,hr11⟩ := hrel
    obtain ⟨h1,h2⟩ := Aux.M11PartD.bviSwap op a s1 t1 hI hr1 hr3 hr5 hr4 hr6
    rcases h : do_app op a s1 with ⟨v,s2⟩ | e
    · refine ⟨_,?_,h1 (by rw [hr10]; exact fun _ h => h) _ _ h⟩
      rw [(Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1]
      exact ⟨rfl,hr2,rfl,rfl,hr5,rfl,hr7,hr8,hr9,hr10,hr11⟩
    · intro hne
      exact h2 _ h (Or.inr hne)

/- HOL4: (exp_rel c (Var n) y ⇔ y = Var n) ∧
  (exp_rel c (Force loc n) y ⇔ y = Force loc n) ∧
  (exp_rel c (If x1 x2 x3) y ⇔
     ∃y1 y2 y3. y = If y1 y2 y3 ∧ exp_rel c x1 y1 ∧ exp_rel c x2 y2 ∧ exp_rel c x3 y3) ∧
  (exp_rel c (Let xs x) y ⇔
     ∃ys y1. y = Let ys y1 ∧ LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y1) ∧
  (exp_rel c (Raise x) y ⇔ ∃y1. y = Raise y1 ∧ exp_rel c x y1) ∧
  (exp_rel c (Tick x) y ⇔ ∃y1. y = Tick y1 ∧ exp_rel c x y1) ∧
  (exp_rel c (Op op xs) y ⇔ ∃ys. y = Op op ys ∧ LIST_REL (exp_rel c) xs ys) ∧
  (exp_rel c (Return xs) y ⇔ ∃ys. y = Return ys ∧ LIST_REL (exp_rel c) xs ys) ∧
  (exp_rel c (LetCall rets ticks target xs x) y ⇔
     ∃ys y1. y = LetCall rets ticks target ys y1 ∧ LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y1) ∧
  (exp_rel c (Call ticks dest xs handler) y ⇔
     (∃ys handler1. y = Call ticks dest ys handler1 ∧ LIST_REL (exp_rel c) xs ys ∧ OPTREL (exp_rel c) handler handler1) ∨
     (∃n ys arity body md. dest = SOME n ∧ handler = NONE ∧
        y = Let ys (bvi_mk_tick (SUC ticks) body) ∧ LIST_REL (exp_rel c) xs ys ∧
        lookup n c = SOME (arity,body,md) ∧ LENGTH ys = arity)) -/
theorem exp_rel_inv (c : HOL.num_map (Nat × bvi.exp × metadata)) :
    (∀ n y, exp_rel c (.Var n) y ↔ y = .Var n) ∧
    (∀ loc n y, exp_rel c (.Force loc n) y ↔ y = .Force loc n) ∧
    (∀ x1 x2 x3 y, exp_rel c (.If x1 x2 x3) y ↔
      ∃ y1 y2 y3, y = .If y1 y2 y3 ∧ exp_rel c x1 y1 ∧ exp_rel c x2 y2 ∧ exp_rel c x3 y3) ∧
    (∀ xs x y, exp_rel c (.Let xs x) y ↔
      ∃ ys y1, y = .Let ys y1 ∧ LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y1) ∧
    (∀ x y, exp_rel c (.Raise x) y ↔ ∃ y1, y = .Raise y1 ∧ exp_rel c x y1) ∧
    (∀ x y, exp_rel c (.Tick x) y ↔ ∃ y1, y = .Tick y1 ∧ exp_rel c x y1) ∧
    (∀ op xs y, exp_rel c (.Op op xs) y ↔ ∃ ys, y = .Op op ys ∧ LIST_REL (exp_rel c) xs ys) ∧
    (∀ xs y, exp_rel c (.Return xs) y ↔ ∃ ys, y = .Return ys ∧ LIST_REL (exp_rel c) xs ys) ∧
    (∀ rets ticks target xs x y, exp_rel c (.LetCall rets ticks target xs x) y ↔
      ∃ ys y1, y = .LetCall rets ticks target ys y1 ∧ LIST_REL (exp_rel c) xs ys ∧ exp_rel c x y1) ∧
    (∀ ticks dest xs handler y, exp_rel c (.Call ticks dest xs handler) y ↔
      (∃ ys handler1, y = .Call ticks dest ys handler1 ∧ LIST_REL (exp_rel c) xs ys ∧ OPTREL (exp_rel c) handler handler1) ∨
      (∃ n ys arity body md, dest = some n ∧ handler = none ∧
        y = .Let ys (bvi_mk_tick (ticks + 1) body) ∧ LIST_REL (exp_rel c) xs ys ∧
        lookup n c = some (arity,body,md) ∧ ys.length = arity)) := by
  simp only [← Aux.M11PartD.listIff,← Aux.M11PartD.optIff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n y
    exact ⟨fun | .Var _ => rfl,by rintro rfl; exact .Var n⟩
  · intro l n y
    exact ⟨fun | .Force _ _ => rfl,by rintro rfl; exact .Force l n⟩
  · intro x1 x2 x3 y
    exact ⟨fun | .If a b d => ⟨_,_,_,rfl,a,b,d⟩,by rintro ⟨_,_,_,rfl,a,b,d⟩; exact .If a b d⟩
  · intro xs x y
    exact ⟨fun | .Let a b => ⟨_,_,rfl,a,b⟩,by rintro ⟨_,_,rfl,a,b⟩; exact .Let a b⟩
  · intro x y
    exact ⟨fun | .Raise a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,a⟩; exact .Raise a⟩
  · intro x y
    exact ⟨fun | .Tick a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,a⟩; exact .Tick a⟩
  · intro op xs y
    exact ⟨fun | .Op _ a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,a⟩; exact .Op op a⟩
  · intro xs y
    exact ⟨fun | .Return a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,a⟩; exact .Return a⟩
  · intro r t d xs x y
    exact ⟨fun | .LetCall _ _ _ a b => ⟨_,_,rfl,a,b⟩,
      by rintro ⟨_,_,rfl,a,b⟩; exact .LetCall r t d a b⟩
  · intro t d xs h y
    constructor
    · intro hr
      cases hr with
      | Call _ _ a b => exact Or.inl ⟨_,_,rfl,a,b⟩
      | inline _ n a hl hn => exact Or.inr ⟨n,_,_,_,_,rfl,rfl,rfl,a,hl,hn⟩
    · rintro (⟨_,_,rfl,a,b⟩ | ⟨n,_,_,_,_,rfl,rfl,rfl,a,hl,hn⟩)
      · exact .Call t d a b
      · exact .inline t n a hl hn

/- HOL4: lookup n t.code = SOME (LENGTH ys,body,md) ∧ ... ⇒ evaluate (...) = evaluate (...) -/
theorem evaluate_inlined_call {κ φ : Type} (n ticks : Nat) (ys : List bvi.exp) (body : bvi.exp)
    (md : metadata) (env : List bvlSem.v) (t : state κ φ) :
    lookup n t.code = some (ys.length,body,md) ∧
    (evaluate ([.Call ticks (some n) ys none],env,t)).1 ≠ Rerr (Rabort Rtype_error) →
    evaluate ([.Let ys (bvi_mk_tick (ticks+1) body)],env,t) =
    evaluate ([.Call ticks (some n) ys none],env,t) := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def κ φ
  rintro ⟨hl,hne⟩
  rw [eCall,if_neg (by rintro ⟨h,_⟩; cases h)] at hne ⊢
  rw [eLet]
  rcases h1 : evaluate (ys,env,t) with ⟨vs | e,t1⟩
  · rw [h1] at hne
    have hlen := Aux.M11PartD.evalLength _ _ _ _ _ h1
    have hl1 := _root_.Aux.subspt_lookup _ _ _ _ (Aux.M11PartD.evalCodeMono _ _ _ _ _ h1) hl
    have hf : bvlSem.find_code (some n) vs t1.code = some (vs,body) := by
      unfold bvlSem.find_code
      dsimp only
      rw [hl1]
      dsimp only
      rw [if_pos hlen.symm]
    dsimp only at hne ⊢
    rw [hf] at hne ⊢
    dsimp only at hne ⊢
    rw [evaluate_bvi_mk_tick]
    by_cases hc : t1.clock < ticks+1
    · rw [if_pos hc,if_pos hc]
    · rw [if_neg hc] at hne ⊢
      rw [if_neg hc]
      rcases h2 : evaluate ([body],vs,dec_clock (ticks+1) t1) with ⟨r2,t2⟩
      rw [h2] at hne
      have hx := evaluate_expand_env [body] vs (dec_clock (ticks+1) t1) env (by
        rw [h2]
        rintro rfl
        exact hne rfl)
      rw [hx,h2]
      rcases r2 with v | (v | v) | a
      · rfl
      · rfl
      · exact absurd rfl hne
      · rfl
  · rfl

end Statements
end bvi_inlineProof

namespace Aux.M11PartD
open HOL bvi_inline bvi_inlineProof bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)

theorem inClock {κ φ : Type} (s : state (HOL.num_map (Nat × bvi.exp) × κ) φ) (t : state κ φ)
    (h : in_state_rel s t) (k : Nat) : in_state_rel {s with clock := k} {t with clock := k} := by
  obtain ⟨h1,h2,h⟩ := h
  exact ⟨h1,rfl,h⟩

theorem inDec {κ φ : Type} (s : state (HOL.num_map (Nat × bvi.exp) × κ) φ) (t : state κ φ)
    (h : in_state_rel s t) (n : Nat) : in_state_rel (dec_clock n s) (dec_clock n t) := by
  unfold dec_clock
  rw [h.2.1]
  exact inClock _ _ h _

theorem inlineSim {κ φ : Type} :
    ∀ es env (s : state (HOL.num_map (Nat × bvi.exp) × κ) φ) s' (t : state κ φ) res es1,
      in_state_rel s t → bvi_inlineProof.Aux.exp_list t.code es es1 →
      evaluate (es,env,s) = (res,s') → res ≠ Rerr (Rabort Rtype_error) →
      ∃ t', evaluate (es1,env,t) = (res,t') ∧ in_state_rel s' t' := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def (HOL.num_map (Nat × bvi.exp) × κ) φ
  obtain ⟨fNil,fCons,fVar,fIf,fLet,fRaise,fReturn,fOp,fTick,fForce,fCall,fLetCall⟩ :=
    @evaluate_def κ φ
  have mono {xs env} {t t' : state κ φ} {r} (h : evaluate (xs,env,t) = (r,t')) :=
    evalCodeMono _ _ _ _ _ h
  refine evaluate_ind (κ := HOL.num_map (Nat × bvi.exp) × κ) (φ := φ)
    (fun p => ∀ s' (t : state κ φ) res es1,
      in_state_rel p.2.2 t → bvi_inlineProof.Aux.exp_list t.code p.1 es1 →
      evaluate p = (res,s') → res ≠ Rerr (Rabort Rtype_error) →
      ∃ t', evaluate (es1,p.2.1,t) = (res,t') ∧ in_state_rel s' t')
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s s' t res es1 hq hl he hne
    cases hl
    rw [eNil] at he
    cases he
    exact ⟨t,fNil _ _,hq⟩
  · rintro x y xs env s ⟨ih2,ih1⟩ s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    have hl' := hl
    cases hl with | cons hy hl =>
    rw [eCons] at he
    rw [fCons]
    rcases h1 : evaluate ([x],env,s) with ⟨v1 | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons hx .nil) h1 nofun
      dsimp only at e1
      rw [e1]
      dsimp only at he ⊢
      have ih2' := fun s' res => ih2 _ _ _ ⟨h1,rfl⟩ s' _ res _ q1 (relMonoList _ _ (mono e1) _ _ hl')
      dsimp only at ih2'
      rcases h2 : evaluate (y::xs,env,s1) with ⟨v2 | e,s2⟩
      · rw [h2] at he
        obtain ⟨t2,e2,q2⟩ := ih2' _ _ h2 nofun
        rw [e2]
        cases he
        exact ⟨_,rfl,q2⟩
      · rw [h2] at he
        cases he
        obtain ⟨t2,e2,q2⟩ := ih2' _ _ h2 hne
        rw [e2]
        exact ⟨_,rfl,q2⟩
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons hx .nil) h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro n env s s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx
    rw [eVar] at he
    rw [fVar]
    split at he
    · rename_i hn
      cases he
      rw [if_pos hn]
      exact ⟨_,rfl,hq⟩
    · cases he
      exact absurd rfl hne
  · rintro x1 x2 x3 env s ⟨ih3,ih2,ih1⟩ s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | If a b d =>
    rw [eIf] at he
    rw [fIf]
    rcases h1 : evaluate ([x1],env,s) with ⟨vs | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons a .nil) h1 nofun
      dsimp only at e1
      rw [e1]
      dsimp only at he ⊢
      split at he
      · rename_i hb
        rw [if_pos hb]
        exact ih2 _ _ _ ⟨h1,rfl,hb⟩ _ _ _ _ q1 (.cons (relMono _ _ (mono e1) _ _ b) .nil) he hne
      · rename_i hb
        rw [if_neg hb]
        split at he
        · rename_i hb2
          rw [if_pos hb2]
          exact ih3 _ _ _ ⟨h1,rfl,hb,hb2⟩ _ _ _ _ q1 (.cons (relMono _ _ (mono e1) _ _ d) .nil) he hne
        · cases he
          exact absurd rfl hne
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons a .nil) h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · rintro xs x2 env s ⟨ih2,ih1⟩ s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | Let a b =>
    rw [eLet] at he
    rw [fLet]
    rcases h1 : evaluate (xs,env,s) with ⟨vs | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 nofun
      dsimp only at e1
      rw [e1]
      dsimp only at he ⊢
      exact ih2 _ _ _ ⟨h1,rfl⟩ _ _ _ _ q1 (.cons (relMono _ _ (mono e1) _ _ b) .nil) he hne
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro x1 env s ih1 s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | Raise a =>
    rw [eRaise] at he
    rw [fRaise]
    rcases h1 : evaluate ([x1],env,s) with ⟨vs | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons a .nil) h1 nofun
      dsimp only at e1
      rw [e1]
      cases he
      exact ⟨_,rfl,q1⟩
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq (.cons a .nil) h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro xs env s ih1 s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | Return a =>
    rw [eReturn] at he
    rw [fReturn]
    rcases h1 : evaluate (xs,env,s) with ⟨vs | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 nofun
      dsimp only at e1
      rw [e1]
      cases he
      exact ⟨_,rfl,q1⟩
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro op xs env s ih1 s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | Op _ a =>
    rw [eOp] at he
    rw [fOp]
    rcases h1 : evaluate (xs,env,s) with ⟨vs | e,s1⟩
    · rw [h1] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 nofun
      dsimp only at e1
      rw [e1]
      dsimp only at he ⊢
      have hap := in_do_app_lemma s1 t1 op (REVERSE vs) q1
      rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e
      · rw [h2] at he hap
        cases he
        obtain ⟨t2,q2,e2⟩ := hap
        rw [e2]
        exact ⟨_,rfl,q2⟩
      · rw [h2] at he hap
        cases he
        dsimp only at hap
        rw [hap (fun h => hne (by rw [h]))]
        exact ⟨_,rfl,q1⟩
    · rw [h1] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a h1 hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro x env s ih s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | Tick a =>
    rw [eTick] at he
    rw [fTick,hq.2.1]
    split at he
    · rename_i h0
      cases he
      rw [if_pos h0]
      exact ⟨_,rfl,hq⟩
    · rename_i h0
      rw [if_neg h0]
      exact ih h0 _ _ _ _ (inDec _ _ hq 1) (.cons a .nil) he hne
  · intro loc n env s ih s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx
    rw [eForce] at he
    rw [fForce]
    by_cases hn : n < LENGTH env
    · rw [if_neg (not_not_intro hn)] at he ⊢
      rw [hq.1]
      dsimp only at he ⊢
      rcases hd : dest_thunk (EL n env) s.refs with _ | _ | ⟨m,f⟩
      · rw [hd] at he
        cases he
        exact absurd rfl hne
      · rw [hd] at he
        cases he
        exact absurd rfl hne
      · rw [hd] at he
        cases m
        · cases he
          exact ⟨_,rfl,hq⟩
        · dsimp only at he ⊢
          rcases hf : bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,e⟩
          · rw [hf] at he
            cases he
            exact absurd rfl hne
          · obtain ⟨e',hf',hx'⟩ := in_state_rel_find_code s t _ _ _ _ ⟨hq,hf⟩
            rw [hf] at he
            rw [hf']
            dsimp only at he ⊢
            have hc := hq.2.1
            split at he
            · rename_i h0
              cases he
              rw [if_pos (hc.trans h0)]
              have hz := inClock _ _ hq 0
              rw [hq.1] at hz
              exact ⟨_,rfl,hz⟩
            · rename_i h0
              rw [if_neg (by rw [hc]; exact h0)]
              have ih' := fun s' res => ih _ _ _ _ _ _ ⟨hn,rfl,hd,rfl,hf,rfl,h0⟩ s' _ res _
                (inDec _ _ hq 1) (.cons hx' .nil)
              dsimp only at ih'
              rcases h1 : evaluate ([e],args,dec_clock 1 s) with ⟨r1,s1⟩
              rw [h1] at he
              rcases r1 with v | (v | v) | a
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ h1 hne
                rw [e1]
                exact ⟨_,rfl,q2⟩
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ h1 hne
                rw [e1]
                exact ⟨_,rfl,q2⟩
              · cases he
                exact absurd rfl hne
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ h1 hne
                rw [e1]
                exact ⟨_,rfl,q2⟩
    · rw [if_pos hn] at he
      cases he
      exact absurd rfl hne
  · rintro ticks dest xs handler env s ⟨ih3,ih2,ih1⟩ s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    have call : ∀ ys h1, bvi_inlineProof.Aux.exp_list t.code xs ys →
        bvi_inlineProof.Aux.exp_opt t.code handler h1 →
        ∃ t', evaluate ([.Call ticks dest ys h1],env,t) = (res,t') ∧ in_state_rel s' t' := by
      intro ys h1 hxs hh
      have hsome : h1.isSome = handler.isSome := by cases hh <;> rfl
      rw [eCall] at he
      rw [fCall,hsome]
      by_cases hb : dest = none ∧ handler.isSome
      · rw [if_pos hb] at he
        cases he
        exact absurd rfl hne
      rw [if_neg hb] at he ⊢
      rcases hev : evaluate (xs,env,s) with ⟨vs | e,s1⟩
      · rw [hev] at he
        obtain ⟨t1,e1,q1⟩ := ih1 hb _ _ _ _ hq hxs hev nofun
        dsimp only at e1
        rw [e1]
        dsimp only at he ⊢
        rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
        · rw [hf] at he
          cases he
          exact absurd rfl hne
        obtain ⟨e',hf',hx'⟩ := in_state_rel_find_code s1 t1 _ _ _ _ ⟨q1,hf⟩
        rw [hf] at he
        rw [hf']
        dsimp only at he ⊢
        have hc := q1.2.1
        split at he
        · rename_i h0
          cases he
          rw [if_pos (by rw [hc]; exact h0)]
          exact ⟨_,rfl,inClock _ _ q1 0⟩
        · rename_i h0
          rw [if_neg (by rw [hc]; exact h0)]
          have ih' := fun s' res => ih2 _ _ _ _ _ _ ⟨hb,hev,rfl,hf,rfl,h0⟩ s' _ res _
            (inDec _ _ q1 (ticks+1)) (.cons hx' .nil)
          dsimp only at ih'
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          rcases r2 with v | (v | v) | a
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 hne
            rw [e2]
            exact ⟨_,rfl,q3⟩
          · obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 nofun
            rw [e2]
            cases hh with
            | none =>
              cases he
              exact ⟨_,rfl,q3⟩
            | some hh =>
              rename_i h h1
              dsimp only at he ⊢
              have hh2 := relMono _ _ (mono e2) _ _ (relMono _ _ (mono e1) _ _ hh)
              have ih4 := fun s' res => ih3 _ _ _ _ _ _ _ _ _ _ _ _
                ⟨hb,hev,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,rfl⟩ s' _ res _ q3 (.cons hh2 .nil)
              dsimp only at ih4
              rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
              rw [h3] at he
              rcases r3 with w | (w | w) | a
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ h3 hne
                rw [e3]
                exact ⟨_,rfl,q4⟩
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ h3 hne
                rw [e3]
                exact ⟨_,rfl,q4⟩
              · cases he
                exact absurd rfl hne
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ h3 hne
                rw [e3]
                exact ⟨_,rfl,q4⟩
          · cases he
            exact absurd rfl hne
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 hne
            rw [e2]
            exact ⟨_,rfl,q3⟩
      · rw [hev] at he
        cases he
        obtain ⟨t1,e1,q1⟩ := ih1 hb _ _ _ _ hq hxs hev hne
        dsimp only at e1
        rw [e1]
        exact ⟨_,rfl,q1⟩
    cases hl with | cons hx hl =>
    cases hl
    cases hx with
    | Call _ _ a b => exact call _ _ a b
    | inline _ n a hlk hn =>
      obtain ⟨t',e',q'⟩ := call _ _ a .none
      refine ⟨t',?_,q'⟩
      rw [evaluate_inlined_call n ticks _ _ _ env t ⟨by rw [hlk,hn],by rw [e']; exact hne⟩]
      exact e'
  · rintro rets ticks dest xs y env s ⟨ih3,ih2,ih1⟩ s' t res es1 hq hl he hne
    dsimp only at hq hl ⊢
    cases hl with | cons hx hl =>
    cases hl
    cases hx with | LetCall _ _ _ a b =>
    rw [eLetCall] at he
    rw [fLetCall]
    rcases hev : evaluate (xs,env,s) with ⟨vs | e,s1⟩
    · rw [hev] at he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a hev nofun
      dsimp only at e1
      rw [e1]
      dsimp only at he ⊢
      rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
        exact absurd rfl hne
      obtain ⟨e',hf',hx'⟩ := in_state_rel_find_code s1 t1 _ _ _ _ ⟨q1,hf⟩
      rw [hf] at he
      rw [hf']
      dsimp only at he ⊢
      have hc := q1.2.1
      split at he
      · rename_i h0
        cases he
        rw [if_pos (by rw [hc]; exact h0)]
        exact ⟨_,rfl,inClock _ _ q1 0⟩
      · rename_i h0
        rw [if_neg (by rw [hc]; exact h0)]
        have ih' := fun s' res => ih2 _ _ _ _ _ _ ⟨hev,rfl,hf,rfl,h0⟩ s' _ res _
          (inDec _ _ q1 (ticks+1)) (.cons hx' .nil)
        dsimp only at ih'
        rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
        rw [h2] at he
        rcases r2 with v | (v | v) | a'
        · cases he
          exact absurd rfl hne
        · cases he
          obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 hne
          rw [e2]
          exact ⟨_,rfl,q3⟩
        · obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 nofun
          rw [e2]
          dsimp only at he ⊢
          split at he
          · rename_i hlen
            rw [if_pos hlen]
            have hh2 := relMono _ _ (mono e2) _ _ (relMono _ _ (mono e1) _ _ b)
            exact ih3 _ _ _ _ _ _ _ _ _ _ _ ⟨hev,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,hlen⟩
              _ _ _ _ q3 (.cons hh2 .nil) he hne
          · cases he
            exact absurd rfl hne
        · cases he
          obtain ⟨t2,e2,q3⟩ := ih' _ _ h2 hne
          rw [e2]
          exact ⟨_,rfl,q3⟩
    · rw [hev] at he
      cases he
      obtain ⟨t1,e1,q1⟩ := ih1 _ _ _ _ hq a hev hne
      dsimp only at e1
      rw [e1]
      exact ⟨_,rfl,q1⟩

end Aux.M11PartD

namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps
section Statements
open bviProps bviSem sptree
open semanticPrimitives (Rval Rerr Rabort Rtype_error Rtimeout_error Rffi_error)

/- HOL4: evaluate_inline -/
theorem evaluate_inline {κ φ : Type} : ∀ es env (s s1 : state (HOL.num_map (Nat × bvi.exp) × κ) φ)
    (t : state κ φ) res es1,
    in_state_rel s t ∧ LIST_REL (exp_rel t.code) es es1 ∧ evaluate (es,env,s) = (res,s1) ∧
    res ≠ Rerr (Rabort Rtype_error) → ∃ t1, evaluate (es1,env,t) = (res,t1) ∧ in_state_rel s1 t1 :=
  fun es env s s1 t res es1 ⟨h1,h2,h3,h4⟩ =>
    Aux.M11PartD.inlineSim es env s s1 t res es1 h1 ((Aux.M11PartD.listIff _ _ _).2 h2) h3 h4

/- HOL4: remove_ticks_exps [] = [] -/
theorem remove_ticks_exps_NIL : remove_ticks_exps [] = [] := by simp [remove_ticks_exps]

/- HOL4: ∀s t. remove_state_rel s t ⇒ ∀dest vs.
  find_code dest vs t.code = OPTION_MAP (I ## remove_ticks_exp) (find_code dest vs s.code) -/
theorem remove_state_rel_find_code_eq {κ φ : Type} (s t : state κ φ) :
    remove_state_rel s t → ∀ (dest : Option Nat) (vs : List bvlSem.v),
      bvlSem.find_code dest vs t.code =
        Option.map (fun q => (q.1, remove_ticks_exp q.2)) (bvlSem.find_code dest vs s.code) := by
  rintro ⟨_,_,_,_,_,_,hc,_,_⟩ dest vs
  rw [hc]
  unfold bvlSem.find_code
  rcases dest with _ | l
  · dsimp only
    by_cases hv : vs = []
    · rw [if_pos hv,if_pos hv]; rfl
    · rw [if_neg hv,if_neg hv]
      cases LAST vs <;> try rfl
      dsimp only
      rw [_root_.Aux.lookup_map]
      rcases lookup _ s.code with _ | ⟨n,x,md⟩
      · rfl
      · dsimp only [Option.map]
        split <;> rfl
  · dsimp only
    rw [_root_.Aux.lookup_map]
    rcases lookup _ s.code with _ | ⟨n,x,md⟩
    · rfl
    · dsimp only [Option.map]
      split <;> rfl

/- HOL4: ∀x k:num. x ≠ 0 ∧ x ≤ k ⇒ x - 1 < k -/
theorem clock_sub_lt : ∀ x k : Nat, x ≠ 0 ∧ x ≤ k → x - 1 < k := by
  intro x k h
  omega

/- HOL4: ∀xs env (s:('c,'ffi) bviSem$state) res s1 extra extra'.
  evaluate (xs,env,s with clock := extra + s.clock) = (res,s1) ∧
  res ≠ Rerr (Rabort Rtimeout_error) ⇒
  evaluate (xs,env,s with clock := extra + extra' + s.clock) =
    (res,s1 with clock := extra' + s1.clock) -/
theorem evaluate_add_extra_clock {κ φ : Type} :
    ∀ (xs : List bvi.exp) (env : List bvlSem.v) (s : state κ φ)
      (res : bvi_result) (s1 : state κ φ) (extra extra' : Nat),
      evaluate (xs,env,{s with clock := extra + s.clock}) = (res,s1) ∧
      res ≠ Rerr (Rabort Rtimeout_error) →
      evaluate (xs,env,{s with clock := extra + extra' + s.clock}) =
        (res,{s1 with clock := extra' + s1.clock}) := by
  rintro xs env s res s1 extra extra' ⟨h,hr⟩
  have key := Aux.M11PartD.evalBump extra' _ _ _ _ _ h hr
  have a1 : Aux.M11PartD.bump extra' ({s with clock := extra + s.clock} : state κ φ) =
      {s with clock := extra + extra' + s.clock} := by
    unfold Aux.M11PartD.bump
    dsimp only
    congr 1
    omega
  have a2 : Aux.M11PartD.bump extra' s1 = {s1 with clock := extra' + s1.clock} := by
    unfold Aux.M11PartD.bump
    congr 1
    omega
  rw [a1,a2] at key
  exact key

/- HOL4: clean_prog [] = [] ∧
  clean_prog (p::ps) = (I ## I ## remove_ticks_exp ## I) p :: clean_prog ps -/
theorem clean_prog_CONS {α β γ α' β' γ' : Type} :
    clean_prog (α := α) (β := β) (γ := γ) [] = [] ∧
    ∀ (p : α' × β' × bvi.exp × γ') ps,
      clean_prog (p :: ps) =
        (fun (name,arity,body,md) => (name,arity,remove_ticks_exp body,md)) p :: clean_prog ps := by
  constructor
  · rfl
  · intro p ps
    rfl

/- HOL4: MAP FST (clean_prog prog) = MAP FST prog ∧
  map (I ## remove_ticks_exp ## I) (fromAList prog) = fromAList (clean_prog prog) -/
theorem clean_prog_simps {α β : Type} (prog : List (Nat × α × bvi.exp × β)) :
    (clean_prog prog).map Prod.fst = prog.map Prod.fst ∧
    sptree.map (fun (n,e,md) => (n,remove_ticks_exp e,md)) (fromAList prog) =
      fromAList (clean_prog prog) := by
  constructor
  · unfold clean_prog
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨n,a,e,md⟩ _
    rfl
  · rw [Aux.M11PartD.mapFromAList]
    unfold clean_prog
    congr 1

end Statements
end bvi_inlineProof

namespace Aux.M11PartD
open HOL bvi_inline bvi_inlineProof bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)

theorem rmClock {κ φ : Type} (s t : state κ φ)
    (h : remove_state_rel s t) (k : Nat) : remove_state_rel {s with clock := k} {t with clock := k} := by
  obtain ⟨h1,h2,h⟩ := h
  exact ⟨h1,rfl,h⟩

theorem rmDec {κ φ : Type} (s t : state κ φ)
    (h : remove_state_rel s t) (n : Nat) : remove_state_rel (dec_clock n s) (dec_clock n t) := by
  unfold dec_clock
  rw [h.2.1]
  exact rmClock _ _ h _

theorem rmDomain {κ φ : Type} (s t : state κ φ) (h : remove_state_rel s t) :
    sptree.domain t.code = sptree.domain s.code := by
  rw [h.2.2.2.2.2.2.1]
  exact domainMap _ _

theorem rmInstalled {κ φ : Type} (s t : state κ φ) (h : remove_state_rel s t) :
    remove_state_rel (installed s) (installed t) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  unfold installed
  refine ⟨h1,h2,h3,h4,h5,?_,?_,?_,h9⟩ <;> dsimp only
  · rw [h6]
  · rw [h7,h8,mapUnion,(clean_prog_simps _).2]
    rfl
  · rw [h8]

theorem rmInstallOk {κ φ : Type} (s t : state κ φ) (h : remove_state_rel s t) (args) (x) :
    InstallOk args t x ↔ InstallOk args s x := by
  have hd := rmDomain s t h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hm := (clean_prog_simps (s.compile_oracle 0).2).1
  have hdis : (∀ p ∈ clean_prog (s.compile_oracle 0).2, ¬ sptree.domain s.code p.1) ↔
      (∀ p ∈ (s.compile_oracle 0).2, ¬ sptree.domain s.code p.1) := by
    constructor
    · intro h p hp
      have : p.1 ∈ (clean_prog (s.compile_oracle 0).2).map Prod.fst := by
        rw [hm]
        exact List.mem_map.2 ⟨p,hp,rfl⟩
      obtain ⟨q,hq,hqp⟩ := List.mem_map.1 this
      rw [← hqp]
      exact h q hq
    · intro h p hp
      have : p.1 ∈ (s.compile_oracle 0).2.map Prod.fst := by
        rw [← hm]
        exact List.mem_map.2 ⟨p,hp,rfl⟩
      obtain ⟨q,hq,hqp⟩ := List.mem_map.1 this
      rw [← hqp]
      exact h q hq
  have hc : s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
      t.compile (s.compile_oracle 0).1 (clean_prog (s.compile_oracle 0).2) := by
    rw [h9]
    rfl
  unfold InstallOk
  rw [h1,h8,hd]
  simp only [remove_ticks_co]
  rw [hdis,hm,hc]
  constructor
  · rintro ⟨v1,v2,bytes,data,k,q,ps,ha,hb,hda,hp,hn,hu,hco,hx⟩
    rcases hl : (s.compile_oracle 0).2 with _ | ⟨⟨k',q'⟩,ps'⟩
    · rw [hl] at hp
      cases hp
    · rw [hl] at hp
      simp only [clean_prog,List.map_cons,List.cons.injEq,Prod.mk.injEq] at hp
      obtain ⟨⟨rfl,_⟩,_⟩ := hp
      rw [hl] at hn hu hco
      exact ⟨v1,v2,bytes,data,k',q',ps',ha,hb,hda,rfl,hn,hu,hco,hx⟩
  · rintro ⟨v1,v2,bytes,data,k,q,ps,ha,hb,hda,hp,hn,hu,hco,hx⟩
    exact ⟨v1,v2,bytes,data,k,_,_,ha,hb,hda,by rw [hp]; rfl,hn,hu,hco,hx⟩

end Aux.M11PartD

namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps
section Statements
open bviProps bviSem sptree
open semanticPrimitives (Rval Rerr Rabort Rtype_error Rtimeout_error Rffi_error)

/- HOL4: ∀args (s:('c,'ffi) bviSem$state) t. remove_state_rel s t ⇒
  case do_install args s of
  | Rval (value,s1) => ∃t1. do_install args t = Rval (value,t1) ∧ remove_state_rel s1 t1
  | Rerr err => do_install args t = Rerr err -/
theorem remove_state_rel_do_install {α β κ φ : Type} :
    ∀ (args : List bvlSem.v) (s t : state κ φ), remove_state_rel s t →
      match do_install (α := α) args s with
      | Rval (value,s1) => ∃ t1, do_install (α := β) args t = Rval (value,t1) ∧ remove_state_rel s1 t1
      | Rerr err => do_install (α := α) args t = Rerr err := by
  intro args s t h
  rcases hi : do_install (α := α) args s with ⟨v,s1⟩ | e
  · obtain ⟨hk,rfl⟩ := (Aux.M11PartD.installIff _ _ _ _).1 hi
    exact ⟨_,(Aux.M11PartD.installIff _ _ _ _).2
      ⟨(Aux.M11PartD.rmInstallOk s t h _ _).2 hk,rfl⟩,Aux.M11PartD.rmInstalled s t h⟩
  · dsimp only
    cases Aux.M11PartD.installErr _ _ _ hi
    rcases ht : do_install (α := α) args t with ⟨v,t1⟩ | e
    · obtain ⟨hk,_⟩ := (Aux.M11PartD.installIff _ _ _ _).1 ht
      have := (Aux.M11PartD.installIff (α := α) args s _ v).2
        ⟨(Aux.M11PartD.rmInstallOk s t h _ _).1 hk,rfl⟩
      rw [hi] at this
      cases this
    · rw [Aux.M11PartD.installErr _ _ _ ht]

/- HOL4: ∀op args (s:('c,'ffi) bviSem$state) t. remove_state_rel s t ⇒
  case do_app op args s of
  | Rval (value,s1) => ∃t1. do_app op args t = Rval (value,t1) ∧ remove_state_rel s1 t1
  | Rerr err => do_app op args t = Rerr err -/
theorem remove_state_rel_do_app {κ φ : Type} :
    ∀ (op : closLang.op) (args : List bvlSem.v) (s t : state κ φ), remove_state_rel s t →
      match do_app op args s with
      | Rval (value,s1) => ∃ t1, do_app op args t = Rval (value,t1) ∧ remove_state_rel s1 t1
      | Rerr err => do_app op args t = Rerr err := by
  intro op args s t hrel
  by_cases hI : op = .Install
  · subst hI
    simp only [Aux.M11PartD.doAppInstall]
    have key := remove_state_rel_do_install (α := exn_or_ret) (β := exn_or_ret) args s t hrel
    rcases h : do_install (α := exn_or_ret) args s with ⟨v,s2⟩ | e
    · rw [h] at key
      exact key
    · rw [h] at key
      exact key
  · have hd := Aux.M11PartD.rmDomain s t hrel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hrel
    obtain ⟨k1,k2⟩ := Aux.M11PartD.bviSwap op args s t hI h1 h3 h5 h4 h6
    rcases h : do_app op args s with ⟨v,s2⟩ | e
    · refine ⟨_,k1 (by rw [hd]; exact fun _ h => h) _ _ h,?_⟩
      rw [(Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1]
      exact ⟨rfl,h2,rfl,rfl,h5,rfl,h7,h8,h9⟩
    · exact k2 _ h (Or.inl (by rw [hd]; exact fun _ h => h))

end Statements
end bvi_inlineProof

namespace Aux.M11PartD
open HOL bvi_inline bvi_inlineProof bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)

theorem ticksCall (t d xs h) : remove_ticks_exp (.Call t d xs h) =
    .Call 0 d (remove_ticks_exps xs) (h.map remove_ticks_exp) := by
  cases h <;> simp only [remove_ticks_exp,Option.map]

theorem ticksSim {κ φ : Type} : ∀ (k n : Nat) (es : List bvi.exp), sizeOf es ≤ n →
    ∀ env (t s : state κ φ) res t', remove_state_rel s t → t.clock ≤ k →
      evaluate (remove_ticks_exps es,env,t) = (res,t') →
      ∃ extra s', evaluate (es,env,bump extra s) = (res,s') ∧ remove_state_rel s' t' := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def κ φ
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  have body : ∀ e env (t s : state κ φ) res t', remove_state_rel s t → t.clock < k →
      evaluate ([remove_ticks_exp e],env,t) = (res,t') →
      ∃ extra s', evaluate ([e],env,bump extra s) = (res,s') ∧ remove_state_rel s' t' := by
    intro e env t s res t' hr hc h
    refine ihk _ hc _ [e] (Nat.le_refl _) env t s res t' hr (Nat.le_refl _) ?_
    rw [remove_ticks_exps,remove_ticks_exps]
    exact h
  intro n
  induction n with
  | zero =>
    intro es hs
    cases es <;> simp at hs
  | succ n ih =>
  have one : ∀ e, sizeOf [e] ≤ n → ∀ env (t s : state κ φ) res t', remove_state_rel s t →
      t.clock ≤ k → evaluate ([remove_ticks_exp e],env,t) = (res,t') →
      ∃ extra s', evaluate ([e],env,bump extra s) = (res,s') ∧ remove_state_rel s' t' := by
    intro e hs env t s res t' hr hc h
    refine ih [e] hs env t s res t' hr hc ?_
    rw [remove_ticks_exps,remove_ticks_exps]
    exact h
  intro es hs env t s res t' hr hc he
  rcases es with _ | ⟨x,_ | ⟨y,xs⟩⟩
  · rw [remove_ticks_exps,eNil] at he
    cases he
    exact ⟨0,s,eNil _ _,hr⟩
  · rw [remove_ticks_exps,remove_ticks_exps] at he
    cases x with
    | Var i =>
      rw [remove_ticks_exp,eVar] at he
      refine ⟨0,s,?_,?_⟩
      · rw [eVar]
        split at he
        · rename_i hi
          cases he
          rw [if_pos hi]; rfl
        · rename_i hi
          cases he
          rw [if_neg hi]; rfl
      · split at he <;> cases he <;> exact hr
    | If x1 x2 x3 =>
      have s1' : sizeOf [x1] ≤ n := by simp at hs ⊢; omega
      have s2' : sizeOf [x2] ≤ n := by simp at hs ⊢; omega
      have s3' : sizeOf [x3] ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp,eIf] at he
      rcases h1 : evaluate ([remove_ticks_exp x1],env,t) with ⟨vs | e,t1⟩
      · obtain ⟨a,s1,e1,q1⟩ := one x1 s1' env t s _ _ hr hc h1
        have hc1 := Nat.le_trans (evaluate_clock _ _ _ _ _ h1) hc
        rw [h1] at he
        dsimp only at he
        split at he
        · rename_i hb
          obtain ⟨b,s2,e2,q2⟩ := one x2 s2' env t1 s1 _ _ q1 hc1 he
          refine ⟨a+b,s2,?_,q2⟩
          rw [eIf,moreBump a b _ _ _ _ _ e1 nofun]
          dsimp only
          rw [if_pos hb]
          exact e2
        · rename_i hb
          split at he
          · rename_i hb2
            obtain ⟨b,s2,e2,q2⟩ := one x3 s3' env t1 s1 _ _ q1 hc1 he
            refine ⟨a+b,s2,?_,q2⟩
            rw [eIf,moreBump a b _ _ _ _ _ e1 nofun]
            dsimp only
            rw [if_neg hb,if_pos hb2]
            exact e2
          · rename_i hb2
            cases he
            refine ⟨a,s1,?_,q1⟩
            rw [eIf,e1]
            dsimp only
            rw [if_neg hb,if_neg hb2]
      · obtain ⟨a,s1,e1,q1⟩ := one x1 s1' env t s _ _ hr hc h1
        rw [h1] at he
        cases he
        exact ⟨a,s1,by rw [eIf,e1],q1⟩
    | Let xs x =>
      have s1' : sizeOf xs ≤ n := by simp at hs ⊢; omega
      have s2' : sizeOf [x] ≤ n := by
        have : 0 < sizeOf xs := by cases xs <;> simp <;> omega
        simp at hs ⊢; omega
      rw [remove_ticks_exp,eLet] at he
      rcases h1 : evaluate (remove_ticks_exps xs,env,t) with ⟨vs | e,t1⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        have hc1 := Nat.le_trans (evaluate_clock _ _ _ _ _ h1) hc
        rw [h1] at he
        dsimp only at he
        obtain ⟨b,s2,e2,q2⟩ := one x s2' _ t1 s1 _ _ q1 hc1 he
        refine ⟨a+b,s2,?_,q2⟩
        rw [eLet,moreBump a b _ _ _ _ _ e1 nofun]
        exact e2
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        rw [h1] at he
        cases he
        exact ⟨a,s1,by rw [eLet,e1],q1⟩
    | Raise x =>
      have s1' : sizeOf [x] ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp,eRaise] at he
      rcases h1 : evaluate ([remove_ticks_exp x],env,t) with ⟨vs | e,t1⟩ <;>
        obtain ⟨a,s1,e1,q1⟩ := one x s1' env t s _ _ hr hc h1 <;>
        rw [h1] at he <;> cases he <;> exact ⟨a,s1,by rw [eRaise,e1],q1⟩
    | Return xs =>
      have s1' : sizeOf xs ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp,eReturn] at he
      rcases h1 : evaluate (remove_ticks_exps xs,env,t) with ⟨vs | e,t1⟩ <;>
        obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1 <;>
        rw [h1] at he <;> cases he <;> exact ⟨a,s1,by rw [eReturn,e1],q1⟩
    | Op op xs =>
      have s1' : sizeOf xs ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp,eOp] at he
      rcases h1 : evaluate (remove_ticks_exps xs,env,t) with ⟨vs | e,t1⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        rw [h1] at he
        dsimp only at he
        have hap := remove_state_rel_do_app op (REVERSE vs) s1 t1 q1
        rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e
        · rw [h2] at hap
          obtain ⟨t2,e2,q2⟩ := hap
          rw [e2] at he
          cases he
          exact ⟨a,s2,by rw [eOp,e1]; dsimp only; rw [h2],q2⟩
        · rw [h2] at hap
          dsimp only at hap
          rw [hap] at he
          cases he
          exact ⟨a,s1,by rw [eOp,e1]; dsimp only; rw [h2],q1⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        rw [h1] at he
        cases he
        exact ⟨a,s1,by rw [eOp,e1],q1⟩
    | Tick x =>
      have s1' : sizeOf [x] ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp] at he
      obtain ⟨a,s1,e1,q1⟩ := one x s1' env t s _ _ hr hc he
      refine ⟨a+1,s1,?_,q1⟩
      rw [eTick,if_neg (by rw [bumpClock]; omega),decTick]
      exact e1
    | Force loc i =>
      rw [remove_ticks_exp,eForce] at he
      by_cases hn : i < LENGTH env
      · rw [if_neg (not_not_intro hn),hr.1] at he
        dsimp only at he
        have done : ∀ r, (∀ a, evaluate ([.Force loc i],env,bump a s) = (r,bump a s)) →
            (r,t) = (res,t') → ∃ extra s', evaluate ([.Force loc i],env,bump extra s) = (res,s') ∧
              remove_state_rel s' t' := by
          intro r h hx
          cases hx
          exact ⟨0,s,h 0,hr⟩
        rcases hd : dest_thunk (EL i env) s.refs with _ | _ | ⟨m,f⟩
        · rw [hd] at he
          refine done _ (fun a => ?_) he
          rw [eForce,if_neg (not_not_intro hn),bumpRefs]
          dsimp only
          rw [hd]
        · rw [hd] at he
          refine done _ (fun a => ?_) he
          rw [eForce,if_neg (not_not_intro hn),bumpRefs]
          dsimp only
          rw [hd]
        · rw [hd] at he
          cases m
          · refine done _ (fun a => ?_) he
            rw [eForce,if_neg (not_not_intro hn),bumpRefs]
            dsimp only
            rw [hd]
          · dsimp only at he
            rw [remove_state_rel_find_code_eq s t hr] at he
            rcases hf : bvlSem.find_code (some loc) [EL i env,f] s.code with _ | ⟨args,e⟩
            · rw [hf] at he
              refine done _ (fun a => ?_) he
              rw [eForce,if_neg (not_not_intro hn),bumpRefs]
              dsimp only
              rw [hd]
              dsimp only
              rw [bumpCode,hf]
            · rw [hf] at he
              dsimp only [Option.map] at he
              have hcl := hr.2.1
              split at he
              · rename_i h0
                cases he
                have hz := rmClock _ _ hr 0
                rw [hr.1] at hz
                refine ⟨0,{s with clock := 0},?_,hz⟩
                rw [eForce,if_neg (not_not_intro hn),bumpRefs]
                dsimp only
                rw [hd]
                dsimp only
                rw [bumpCode,hf]
                dsimp only
                rw [if_pos (by rw [bumpClock]; omega)]
                rfl
              · rename_i h0
                rcases h1 : evaluate ([remove_ticks_exp e],args,dec_clock 1 t) with ⟨r1,t1⟩
                obtain ⟨a,s1,e1,q1⟩ := body e args (dec_clock 1 t) (dec_clock 1 s) _ _
                  (rmDec _ _ hr 1) (by
                    have : (dec_clock 1 t).clock = t.clock - 1 := rfl
                    omega) h1
                rw [h1] at he
                refine ⟨a,s1,?_,?_⟩
                · rw [eForce,if_neg (not_not_intro hn),bumpRefs]
                  dsimp only
                  rw [hd]
                  dsimp only
                  rw [bumpCode,hf]
                  dsimp only
                  rw [if_neg (by rw [bumpClock]; omega),decOne _ _ (by omega),e1]
                  rcases r1 with v | (v | v) | b <;> cases he <;> rfl
                · rcases r1 with v | (v | v) | b <;> cases he <;> exact q1
      · rw [if_pos hn] at he
        cases he
        refine ⟨0,s,?_,hr⟩
        rw [eForce,if_pos hn]
        rfl
    | Call ticks dest xs handler =>
      have s1' : sizeOf xs ≤ n := by simp at hs ⊢; omega
      rw [ticksCall,eCall,Option.isSome_map] at he
      by_cases hb : dest = none ∧ handler.isSome
      · rw [if_pos hb] at he
        cases he
        refine ⟨0,s,?_,hr⟩
        rw [eCall,if_pos hb]
        rfl
      rw [if_neg hb] at he
      rcases h1 : evaluate (remove_ticks_exps xs,env,t) with ⟨vs | e,t1⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        have hc1 := Nat.le_trans (evaluate_clock _ _ _ _ _ h1) hc
        rw [h1] at he
        dsimp only at he
        rw [remove_state_rel_find_code_eq s1 t1 q1] at he
        have hcl := q1.2.1
        rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
        · rw [hf] at he
          cases he
          refine ⟨a,s1,?_,q1⟩
          rw [eCall,if_neg hb,e1]
          dsimp only
          rw [hf]
        rw [hf] at he
        dsimp only [Option.map] at he
        split at he
        · rename_i h0
          cases he
          refine ⟨a,_,?_,rmClock _ _ q1 0⟩
          rw [eCall,if_neg hb,e1]
          dsimp only
          rw [hf]
          dsimp only
          rw [if_pos (by omega)]
        · rename_i h0
          rcases h2 : evaluate ([remove_ticks_exp e],args,dec_clock (0+1) t1) with ⟨r2,t2⟩
          have hd1 : (dec_clock (0+1) t1).clock = t1.clock - 1 := rfl
          obtain ⟨b,s2,e2,q2⟩ := body e args _ (dec_clock (0+1) s1) _ _ (rmDec _ _ q1 (0+1))
            (by omega) h2
          have hc2 := evaluate_clock _ _ _ _ _ h2
          have pre : ∀ c, evaluate (xs,env,bump (a+(ticks+(b+c))) s) =
              (Rval vs,bump (ticks+(b+c)) s1) := fun c => moreBump _ _ _ _ _ _ _ e1 nofun
          have cond : ∀ c, ¬ (bump (ticks+(b+c)) s1).clock < ticks+1 := by
            intro c
            rw [bumpClock]
            omega
          have src : ∀ c, (c = 0 ∨ r2 ≠ Rerr (Rabort Rtimeout_error)) →
              evaluate ([e],args,dec_clock (ticks+1) (bump (ticks+(b+c)) s1)) = (r2,bump c s2) := by
            intro c hcc
            rw [decBump _ _ _ (by omega)]
            rcases hcc with rfl | hcc
            · exact e2
            · exact moreBump _ _ _ _ _ _ _ e2 hcc
          have run : ∀ c, (c = 0 ∨ r2 ≠ Rerr (Rabort Rtimeout_error)) →
              evaluate ([.Call ticks dest xs handler],env,bump (a+(ticks+(b+c))) s) =
              match (generalizing := false) r2 with
              | .Rerr (.Rraise (.Exn v)) =>
                (match (generalizing := false) handler with
                | none => (Rerr (Rraise (.Exn v)),bump c s2)
                | some h =>
                  match (generalizing := false) evaluate ([h],v::env,bump c s2) with
                  | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
                  | res => res)
              | .Rerr (.Rraise (.Ret _)) => (Rerr (Rabort Rtype_error),bump c s2)
              | res => (res,bump c s2) := by
            intro c hcc
            rw [eCall,if_neg hb,pre c]
            dsimp only
            rw [bumpCode,hf]
            dsimp only
            rw [if_neg (cond c),src c hcc]
            rcases r2 with v | (v | v) | a <;> rfl
          rw [h2] at he
          rcases r2 with v | (v | v) | x
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
          · rcases handler with _ | h
            · cases he
              exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
            · have s2' : sizeOf [h] ≤ n := by simp at hs ⊢; omega
              dsimp only [Option.map] at he
              rcases h3 : evaluate ([remove_ticks_exp h],v::env,t2) with ⟨r3,t3⟩
              obtain ⟨c,s3,e3,q3⟩ := one h s2' (v::env) t2 s2 _ _ q2 (by omega) h3
              rw [h3] at he
              have hrun := run c (Or.inr nofun)
              dsimp only at hrun
              rw [e3] at hrun
              refine ⟨_,s3,hrun.trans ?_,?_⟩ <;>
                rcases r3 with w | (w | w) | b <;> cases he <;> first | rfl | exact q3
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        rw [h1] at he
        cases he
        exact ⟨a,s1,by rw [eCall,if_neg hb,e1],q1⟩
    | LetCall rets ticks dest xs y =>
      have s1' : sizeOf xs ≤ n := by simp at hs ⊢; omega
      have s2' : sizeOf [y] ≤ n := by simp at hs ⊢; omega
      rw [remove_ticks_exp,eLetCall] at he
      rcases h1 : evaluate (remove_ticks_exps xs,env,t) with ⟨vs | e,t1⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        have hc1 := Nat.le_trans (evaluate_clock _ _ _ _ _ h1) hc
        rw [h1] at he
        dsimp only at he
        rw [remove_state_rel_find_code_eq s1 t1 q1] at he
        have hcl := q1.2.1
        rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
        · rw [hf] at he
          cases he
          refine ⟨a,s1,?_,q1⟩
          rw [eLetCall,e1]
          dsimp only
          rw [hf]
        rw [hf] at he
        dsimp only [Option.map] at he
        split at he
        · rename_i h0
          cases he
          refine ⟨a,_,?_,rmClock _ _ q1 0⟩
          rw [eLetCall,e1]
          dsimp only
          rw [hf]
          dsimp only
          rw [if_pos (by omega)]
        · rename_i h0
          rcases h2 : evaluate ([remove_ticks_exp e],args,dec_clock (0+1) t1) with ⟨r2,t2⟩
          have hd1 : (dec_clock (0+1) t1).clock = t1.clock - 1 := rfl
          obtain ⟨b,s2,e2,q2⟩ := body e args _ (dec_clock (0+1) s1) _ _ (rmDec _ _ q1 (0+1))
            (by omega) h2
          have hc2 := evaluate_clock _ _ _ _ _ h2
          have run : ∀ c, (c = 0 ∨ r2 ≠ Rerr (Rabort Rtimeout_error)) →
              evaluate ([.LetCall rets ticks dest xs y],env,bump (a+(ticks+(b+c))) s) =
              match (generalizing := false) r2 with
              | .Rval _ => (Rerr (Rabort Rtype_error),bump c s2)
              | .Rerr (.Rraise (.Exn v)) => (Rerr (Rraise (.Exn v)),bump c s2)
              | .Rerr (.Rraise (.Ret ret_vs)) =>
                if ret_vs.length = rets then evaluate ([y],ret_vs ++ env,bump c s2)
                else (Rerr (Rabort Rtype_error),bump c s2)
              | .Rerr (.Rabort e) => (Rerr (Rabort e),bump c s2) := by
            intro c hcc
            rw [eLetCall,moreBump a (ticks+(b+c)) _ _ _ _ _ e1 nofun]
            dsimp only
            rw [bumpCode,hf]
            dsimp only
            rw [if_neg (by rw [bumpClock]; omega),decBump _ _ _ (by omega)]
            have src : evaluate ([e],args,bump (b+c) (dec_clock 1 s1)) = (r2,bump c s2) := by
              rcases hcc with rfl | hcc
              · exact e2
              · exact moreBump _ _ _ _ _ _ _ e2 hcc
            rw [src]
            rcases r2 with v | (v | v) | a <;> rfl
          rw [h2] at he
          rcases r2 with v | (v | v) | x
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
          · dsimp only at he
            split at he
            · rename_i hl
              obtain ⟨c,s3,e3,q3⟩ := one y s2' _ t2 s2 _ _ q2 (by omega) he
              have hrun := run c (Or.inr nofun)
              dsimp only at hrun
              rw [if_pos hl,e3] at hrun
              exact ⟨_,_,hrun,q3⟩
            · rename_i hl
              have hrun := run 0 (Or.inl rfl)
              dsimp only at hrun
              rw [if_neg hl] at hrun
              cases he
              exact ⟨_,_,hrun,q2⟩
          · cases he
            exact ⟨_,_,run 0 (Or.inl rfl),q2⟩
      · obtain ⟨a,s1,e1,q1⟩ := ih xs s1' env t s _ _ hr hc h1
        rw [h1] at he
        cases he
        exact ⟨a,s1,by rw [eLetCall,e1],q1⟩
  · have hpos : 1 ≤ sizeOf xs := by cases xs <;> simp <;> omega
    have s1' : sizeOf [x] ≤ n := by simp at hs ⊢; omega
    have s2' : sizeOf (y::xs) ≤ n := by simp at hs ⊢; omega
    have hcons : remove_ticks_exps (y::xs) = remove_ticks_exp y :: remove_ticks_exps xs := by
      rw [remove_ticks_exps]
    rw [remove_ticks_exps,hcons,eCons] at he
    rcases h1 : evaluate ([remove_ticks_exp x],env,t) with ⟨v1 | e,t1⟩
    · obtain ⟨a,s1,e1,q1⟩ := one x s1' env t s _ _ hr hc h1
      have hc1 := Nat.le_trans (evaluate_clock _ _ _ _ _ h1) hc
      rw [h1] at he
      dsimp only at he
      rcases h2 : evaluate (remove_ticks_exp y :: remove_ticks_exps xs,env,t1) with ⟨v2 | e,t2⟩
      · obtain ⟨b,s2,e2,q2⟩ := ih (y::xs) s2' env t1 s1 (Rval v2) t2 q1 hc1 (by rw [hcons]; exact h2)
        rw [h2] at he
        cases he
        exact ⟨a+b,s2,by rw [eCons,moreBump a b _ _ _ _ _ e1 nofun]; dsimp only; rw [e2],q2⟩
      · obtain ⟨b,s2,e2,q2⟩ := ih (y::xs) s2' env t1 s1 (Rerr e) t2 q1 hc1 (by rw [hcons]; exact h2)
        rw [h2] at he
        cases he
        exact ⟨a+b,s2,by rw [eCons,moreBump a b _ _ _ _ _ e1 nofun]; dsimp only; rw [e2],q2⟩
    · obtain ⟨a,s1,e1,q1⟩ := one x s1' env t s _ _ hr hc h1
      rw [h1] at he
      cases he
      exact ⟨a,s1,by rw [eCons,e1],q1⟩

end Aux.M11PartD

namespace bvi_inlineProof
open HOL bvi bvi_inline backend_common backendProps
section Statements
open bviProps bviSem sptree
open semanticPrimitives (Rval Rerr Rabort Rtype_error Rtimeout_error Rffi_error)

/- HOL4: ∀k. (∀e env t s res t1. remove_state_rel s t ∧ t.clock ≤ k ∧
  evaluate ([remove_ticks_exp e],env,t) = (res,t1) ⇒
  ∃extra s1. evaluate ([e],env,s with clock := s.clock + extra) = (res,s1) ∧ remove_state_rel s1 t1) ∧
  ∀es env t s res t1. remove_state_rel s t ∧ t.clock ≤ k ∧
  evaluate (remove_ticks_exps es,env,t) = (res,t1) ⇒
  ∃extra s1. evaluate (es,env,s with clock := s.clock + extra) = (res,s1) ∧ remove_state_rel s1 t1 -/
theorem evaluate_remove_ticks_mutual {κ φ : Type} :
    ∀ k,
      (∀ (e : bvi.exp) (env : List bvlSem.v) (t s : state κ φ) (res : bvi_result) (t1 : state κ φ),
        remove_state_rel s t ∧ t.clock ≤ k ∧ evaluate ([remove_ticks_exp e],env,t) = (res,t1) →
        ∃ extra s1, evaluate ([e],env,{s with clock := s.clock + extra}) = (res,s1) ∧ remove_state_rel s1 t1) ∧
      (∀ (es : List bvi.exp) (env : List bvlSem.v) (t s : state κ φ) (res : bvi_result) (t1 : state κ φ),
        remove_state_rel s t ∧ t.clock ≤ k ∧ evaluate (remove_ticks_exps es,env,t) = (res,t1) →
        ∃ extra s1, evaluate (es,env,{s with clock := s.clock + extra}) = (res,s1) ∧ remove_state_rel s1 t1) := by
  intro k
  constructor
  · rintro e env t s res t1 ⟨h1,h2,h3⟩
    refine Aux.M11PartD.ticksSim k _ [e] (Nat.le_refl _) env t s res t1 h1 h2 ?_
    rw [remove_ticks_exps,remove_ticks_exps]
    exact h3
  · rintro es env t s res t1 ⟨h1,h2,h3⟩
    exact Aux.M11PartD.ticksSim k _ es (Nat.le_refl _) env t s res t1 h1 h2 h3

/- HOL4: ∀k es env t s res t1. remove_state_rel s t ∧ t.clock = k ∧
  evaluate (remove_ticks_exps es,env,t) = (res,t1) ⇒
  ∃extra s1. evaluate (es,env,s with clock := s.clock + extra) = (res,s1) ∧ remove_state_rel s1 t1 -/
theorem evaluate_remove_ticks {κ φ : Type} :
    ∀ k (es : List bvi.exp) (env : List bvlSem.v) (t s : state κ φ) (res : bvi_result) (t1 : state κ φ),
      remove_state_rel s t ∧ t.clock = k ∧ evaluate (remove_ticks_exps es,env,t) = (res,t1) →
      ∃ extra s1, evaluate (es,env,{s with clock := s.clock + extra}) = (res,s1) ∧ remove_state_rel s1 t1 :=
  fun k es env t s res t1 ⟨h1,h2,h3⟩ =>
    (evaluate_remove_ticks_mutual k).2 es env t s res t1 ⟨h1,Nat.le_of_eq h2,h3⟩

/- HOL4: state_cc compile_inc cc = state_cc inline_all (remove_ticks_cc cc) -/
theorem state_cc_compile_inc_eq {α β γ δ ε : Type}
    (cc : α → List (Nat × Nat × bvi.exp × β) → Option (γ × δ × ε)) :
    state_cc compile_inc cc = state_cc inline_all (remove_ticks_cc cc) := by
  funext sc prog
  rfl

/- HOL4: state_co compile_inc co = remove_ticks_co ∘ state_co inline_all co -/
theorem state_co_compile_inc_eq {ι κ α : Type}
    (co : ι → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × α)) :
    state_co compile_inc co = remove_ticks_co ∘ state_co inline_all co := by
  funext n
  rfl

/- HOL4: in_cc cc = state_cc inline_all cc -/
theorem in_cc_eq_state_cc {α β γ δ ε : Type}
    (cc : α → List (Nat × Nat × bvi.exp × ε) → Option (β × γ × δ)) :
    in_cc cc = state_cc inline_all cc := by
  funext sc prog
  unfold in_cc state_cc
  dsimp only
  rcases cc sc.2 (inline_all sc.1 prog).2 with _ | ⟨a,b,c⟩ <;> rfl

/- HOL4: in_co co = state_co inline_all co -/
theorem in_co_eq_state_co {ι κ α : Type}
    (co : ι → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × α)) :
    in_co co = state_co inline_all co := by
  funext n
  rfl

/- HOL4: ∀exps env (s:('c,'ffi) bviSem$state) k extra.
  (SND (evaluate (exps,env,s with clock := k))).ffi.io_events ≼
  (SND (evaluate (exps,env,s with clock := k + extra))).ffi.io_events -/
theorem evaluate_add_clock_io_events_mono {κ φ : Type} :
    ∀ (exps : List bvi.exp) (env : List bvlSem.v) (s : state κ φ) (k extra : Nat),
      isPREFIX (evaluate (exps,env,{s with clock := k})).2.ffi.io_events
        (evaluate (exps,env,{s with clock := k + extra})).2.ffi.io_events :=
  fun exps env s k extra =>
    Aux.M11PartD.evalIOBump extra exps env {s with clock := k} _ _ rfl

/- HOL4: ∀prog cs1 prog1 co ffi cc clk. inline_all LN prog = (cs1,prog1) ∧
  FST (FST (co 0)) = cs1 ∧ ALL_DISTINCT (MAP FST prog) ⇒
  in_state_rel (initial_state ffi (fromAList prog) co (state_cc inline_all cc) pe aw clk)
    (initial_state ffi (fromAList prog1) (state_co inline_all co) cc pe aw clk) -/
theorem inline_initial_state_rel {κ α β φ : Type}
    (prog : List (Nat × Nat × bvi.exp × metadata)) (cs1 : HOL.num_map (Nat × bvi.exp))
    (prog1 : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × metadata))
    (ffi : ffi.ffi_state φ)
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (clk : Nat) :
    inline_all LN prog = (cs1,prog1) ∧ (co 0).1.1 = cs1 ∧
    ALL_DISTINCT (prog.map Prod.fst) →
    in_state_rel
      (initial_state ffi (fromAList prog) co (state_cc inline_all cc) pe aw clk)
      (initial_state ffi (fromAList prog1) (state_co inline_all co) cc pe aw clk) := by
  rintro ⟨h,hc,ha⟩
  have hD {α : Type} : DISJOINT (LIST_TO_SET (prog.map Prod.fst)) (domain (LN : HOL.spt α)) := by
    rw [Aux.M11PartD.disjIff]
    intro x _ hx
    rw [_root_.Aux.domain_iff,_root_.Aux.lookup_LN] at hx
    obtain ⟨_,hx⟩ := hx
    cases hx
  have hs {α : Type} : subspt (LN : HOL.spt α) LN := Aux.M11PartD.subsptRefl _
  have hu {α : Type} (t : HOL.spt α) : union LN t = t := by cases t <;> rfl
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact (in_co_eq_state_co co).symm
  · have key := inline_all_cache_subspt prog LN LN cs1 prog1 ⟨h,hs,hD,ha⟩
    rw [hu] at key
    show subspt (co 0).1.1 _
    rw [hc]
    exact key
  · exact (in_cc_eq_state_cc cc).symm
  · refine Aux.M11PartD.domainAList _ _ ?_
    have := inline_all_MAP_FST LN prog
    rw [h] at this
    exact this
  · intro k arity e md hk
    have hk' : ALOOKUP prog k = some (arity,e,md) := by
      rw [← _root_.Aux.lookup_fromAList]
      exact hk
    have key := inline_all_ALOOKUP prog LN LN cs1 prog1 k arity e md ⟨h,hs,hD,ha,hk'⟩
    rw [hu,← _root_.Aux.lookup_fromAList] at key
    exact key

/- HOL4: ∀prog cs1 prog1 co ffi cc k start r s. inline_all LN prog = (cs1,prog1) ∧
  FST (FST (co 0)) = cs1 ∧ ALL_DISTINCT (MAP FST prog) ∧
  evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi (fromAList prog) co
    (state_cc inline_all cc) pe aw k) = (r,s) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃s2. evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi (fromAList prog1)
    (state_co inline_all co) cc pe aw k) = (r,s2) ∧ in_state_rel s s2 -/
theorem evaluate_inline_compile {κ α β φ : Type}
    (prog : List (Nat × Nat × bvi.exp × metadata)) (cs1 : HOL.num_map (Nat × bvi.exp))
    (prog1 : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × metadata))
    (ffi : ffi.ffi_state φ)
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k start : Nat) (r : bvi_result) (s : state (HOL.num_map (Nat × bvi.exp) × κ) φ) :
    inline_all LN prog = (cs1,prog1) ∧ (co 0).1.1 = cs1 ∧ ALL_DISTINCT (prog.map Prod.fst) ∧
    evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog) co
      (state_cc inline_all cc) pe aw k) = (r,s) ∧ r ≠ Rerr (Rabort Rtype_error) →
    ∃ s2, evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog1)
      (state_co inline_all co) cc pe aw k) = (r,s2) ∧ in_state_rel s s2 := by
  rintro ⟨h1,h2,h3,h4,h5⟩
  have hl : LIST_REL (exp_rel (initial_state ffi (fromAList prog1) (state_co inline_all co) cc pe aw k).code)
      [.Call 0 (some start) [] none] [.Call 0 (some start) [] none] := ⟨exp_rel_refl _ _,trivial⟩
  exact evaluate_inline _ _ _ _ _ _ _
    ⟨inline_initial_state_rel (α := α) (β := β) prog cs1 prog1 co ffi cc pe aw k ⟨h1,h2,h3⟩,hl,h4,h5⟩

/- HOL4: ∀prog co ffi cc k start r s. evaluate ([Call 0 (SOME start) [] NONE],[],
  initial_state ffi (fromAList (clean_prog prog)) (remove_ticks_co ∘ co) cc pe aw k) = (r,s) ⇒
  ∃ck s2. evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi (fromAList prog) co
    (remove_ticks_cc cc) pe aw (k + ck)) = (r,s2) ∧ s2.ffi = s.ffi -/
theorem evaluate_remove_ticks_compile {κ φ : Type}
    (prog : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (ffi : ffi.ffi_state φ)
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) →
      Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k start : Nat) (r : bvi_result)
    (s : state κ φ) :
    evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList (clean_prog prog))
      (remove_ticks_co ∘ co) cc pe aw k) = (r,s) →
    ∃ ck s2, evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog) co
      (remove_ticks_cc cc) pe aw (k + ck)) = (r,s2) ∧ s2.ffi = s.ffi := by
  intro h
  have hr : remove_state_rel (initial_state ffi (fromAList prog) co (remove_ticks_cc cc) pe aw k)
      (initial_state ffi (fromAList (clean_prog prog)) (remove_ticks_co ∘ co) cc pe aw k) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,(clean_prog_simps prog).2.symm,rfl,rfl⟩
  obtain ⟨ck,s2,h1,h2⟩ := evaluate_remove_ticks k [.Call 0 (some start) [] none] [] _ _ r s
    ⟨hr,rfl,by
      rw [remove_ticks_exps,remove_ticks_exps,remove_ticks_exp,remove_ticks_exps]
      exact h⟩
  exact ⟨ck,s2,h1,h2.2.2.2.1.symm⟩

/- HOL4: ∀ffi code co cc start. semantics ffi code co cc pe aw start ≠ Fail ⇒
  ¬∃j e. FST (evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi code co cc pe aw j)) = Rerr e ∧
    e ≠ Rabort Rtimeout_error ∧ ∀f. e ≠ Rabort (Rffi_error f) -/
theorem semantics_not_Fail_cond {κ φ α β : Type}
    (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    semantics io code co cc pe aw start ≠ ffi.Fail →
    ¬ ∃ j e, (evaluate ([.Call 0 (some start) [] none],[],initial_state io code co cc pe aw j)).1 = Rerr e ∧
      e ≠ Rabort Rtimeout_error ∧ ∀ f, e ≠ Rabort (Rffi_error f) :=
  Aux.M11PartD.semNotFail io code co cc pe aw start

/- HOL4: ∀ffi code co cc start. semantics ffi code co cc pe aw start ≠ Fail ⇒
  ∀j e t. evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi code co cc pe aw j) = (Rerr e,t) ⇒
    e = Rabort Rtimeout_error ∨ ∃f. e = Rabort (Rffi_error f) -/
theorem semantics_error_cases {κ φ α β : Type}
    (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    semantics io code co cc pe aw start ≠ ffi.Fail →
    ∀ j e (t : state κ φ), evaluate ([.Call 0 (some start) [] none],[],initial_state io code co cc pe aw j) = (Rerr e,t) →
      e = Rabort Rtimeout_error ∨ ∃ f, e = Rabort (Rffi_error f) := by
  intro h j e t he
  have key := semantics_not_Fail_cond (α := α) (β := β) io code co cc pe aw start h
  by_cases h1 : e = Rabort Rtimeout_error
  · exact Or.inl h1
  · by_cases h2 : ∃ f, e = Rabort (Rffi_error f)
    · exact Or.inr h2
    · exact absurd ⟨j,e,by rw [he],h1,fun f hf => h2 ⟨f,hf⟩⟩ key

/- HOL4: ∀ffi code co cc start k1 r1 t1 k2 r2 t2. evaluations at k1 and k2 terminate without timeout ⇒
  r1 = r2 ∧ t1.ffi = t2.ffi -/
theorem semantics_terminate_unique {κ φ α β : Type}
    (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start k1 k2 : Nat)
    (r1 r2 : bvi_result) (t1 t2 : state κ φ) :
    evaluate ([.Call 0 (some start) [] none],[],initial_state io code co cc pe aw k1) = (r1,t1) ∧
    evaluate ([.Call 0 (some start) [] none],[],initial_state io code co cc pe aw k2) = (r2,t2) ∧
    r1 ≠ Rerr (Rabort Rtimeout_error) ∧ r2 ≠ Rerr (Rabort Rtimeout_error) →
    r1 = r2 ∧ t1.ffi = t2.ffi :=
  fun ⟨h1,h2,n1,n2⟩ => Aux.M11PartD.runUnique io code co cc pe aw _ _ k1 k2 r1 r2 t1 t2 h1 h2 n1 n2

/- HOL4: ∀ffi code co cc start. semantics ffi code co cc pe aw start ≠ Fail ⇒
  ∀j. FST (evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi code co cc pe aw j)) ≠ Rerr (Rabort Rtype_error) -/
theorem semantics_no_type_error {κ φ α β : Type}
    (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    semantics io code co cc pe aw start ≠ ffi.Fail →
    ∀ j, (evaluate ([.Call 0 (some start) [] none],[],initial_state io code co cc pe aw j)).1 ≠ Rerr (Rabort Rtype_error) :=
  fun h j he => semantics_not_Fail_cond (α := α) (β := β) io code co cc pe aw start h
    ⟨j,_,he,nofun,nofun⟩

/- HOL4: evaluate_compile_prog -/
theorem evaluate_compile_prog {κ α β φ : Type} :
    ∀ (prog : List (Nat × Nat × bvi.exp × metadata)) (cs1 : HOL.num_map (Nat × bvi.exp))
      (prog1 : List (Nat × Nat × bvi.exp × metadata))
      (co : Nat → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × metadata))
      (ffi : ffi.ffi_state φ) (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
      (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k start : Nat) (r : bvi_result) (s : state κ φ),
      compile_prog prog = (cs1,prog1) ∧ (co 0).1.1 = cs1 ∧ ALL_DISTINCT (prog.map Prod.fst) ∧
      (∀ j, (evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog) co
        (state_cc compile_inc cc) pe aw j)).1 ≠ Rerr (Rabort Rtype_error)) ∧
      evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog1)
        (state_co compile_inc co) cc pe aw k) = (r,s) →
      ∃ ck s2, evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog) co
        (state_cc compile_inc cc) pe aw (k + ck)) = (r,s2) ∧ s2.ffi = s.ffi := by
  rintro prog cs1 prog1 co ffi cc pe aw k start r s ⟨h1,h2,h3,h4,h5⟩
  rcases hi : inline_all LN prog with ⟨cs2,prog2⟩
  have hp : (cs2,clean_prog prog2) = (cs1,prog1) := by
    rw [← h1]
    simp only [compile_prog,compile_inc,hi]
    rfl
  cases hp
  rw [state_co_compile_inc_eq] at h5
  obtain ⟨ck,s2,h6,h7⟩ := evaluate_remove_ticks_compile prog2 _ ffi cc pe aw k start r s h5
  have h8 := h4 (k+ck)
  rw [state_cc_compile_inc_eq] at h8 ⊢
  rcases h9 : evaluate ([.Call 0 (some start) [] none],[],initial_state ffi (fromAList prog) co
    (state_cc inline_all (remove_ticks_cc cc)) pe aw (k+ck)) with ⟨r3,s3⟩
  rw [h9] at h8
  obtain ⟨s4,h10,h11⟩ := evaluate_inline_compile (α := α) (β := β) prog _ prog2 co ffi
    (remove_ticks_cc cc) pe aw (k+ck) start r3 s3 ⟨hi,h2,h3,h9,h8⟩
  rw [h6] at h10
  cases h10
  exact ⟨ck,s3,h9,h11.2.2.2.1.symm.trans h7⟩

/- HOL4: compile_prog_semantics -/
theorem compile_prog_semantics {κ α β φ : Type}
    (prog : List (Nat × Nat × bvi.exp × metadata)) (cs1 : HOL.num_map (Nat × bvi.exp))
    (prog1 : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → (HOL.num_map (Nat × bvi.exp) × κ) × List (Nat × Nat × bvi.exp × metadata))
    (ffi0 : ffi.ffi_state φ) (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    compile_prog prog = (cs1,prog1) ∧ (co 0).1.1 = cs1 ∧ ALL_DISTINCT (prog.map Prod.fst) →
    semantics ffi0 (fromAList prog) co (state_cc compile_inc cc) pe aw start ≠ ffi.Fail →
    semantics ffi0 (fromAList prog1) (state_co compile_inc co) cc pe aw start =
      semantics ffi0 (fromAList prog) co (state_cc compile_inc cc) pe aw start := by
  rintro ⟨h1,h2,h3⟩ hf
  refine Aux.M11PartD.semRefine _ _ _ _ _ _ _ _ _ _ (fun k => ?_)
  have hn := semantics_no_type_error (α := α) (β := β) _ _ _ _ _ _ _ hf
  obtain ⟨ck,s2,h4,h5⟩ := evaluate_compile_prog (α := α) (β := β) prog cs1 prog1 co ffi0 cc pe aw k
    start _ _ ⟨h1,h2,h3,hn,rfl⟩
  exact ⟨ck,by rw [h4],by rw [h4,h5]⟩
end Statements

end bvi_inlineProof
