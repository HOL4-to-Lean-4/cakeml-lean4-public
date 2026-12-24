import CakeML.Misc.Misc
import CakeML.Prelude.BagExtra
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Compiler.Backend.Semantics.FlatProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

/-! Translation of CakeML `compiler/backend/proofs/flat_patternProofScript.sml`: definitions and theorems.
flatLang and flatSem names are opened; the names of `pattern_semantics` are written qualified. -/

open Classical
noncomputable section
namespace Aux.M9PartD
open HOL flatLang flat_pattern flatSem flatProps

theorem relIdx {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop)
    (xs : List α) (ys : List β) :
    LIST_REL R xs ys ↔ LENGTH xs = LENGTH ys ∧ ∀ i, i < LENGTH xs → R (EL i xs) (EL i ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL, LENGTH]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL,LENGTH]
    | cons y ys =>
      rw [LIST_REL,ih]
      constructor
      · rintro ⟨a,e,r⟩
        refine ⟨congrArg Nat.succ e,?_⟩
        rintro (_|i) h
        · exact a
        · exact r i (Nat.lt_of_succ_lt_succ h)
      · rintro ⟨e,r⟩
        exact ⟨r 0 (Nat.zero_lt_succ _),Nat.succ.inj e,fun i h => r (i+1) (Nat.succ_lt_succ h)⟩

theorem relRev {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (r : LIST_REL R xs ys) : LIST_REL R (REVERSE xs) (REVERSE ys) := by
  have snoc (a : α) (b : β) (h : R a b) (l : List α) (m : List β) (e : LIST_REL R l m) :
      LIST_REL R (l ++ [a]) (m ++ [b]) := by
    induction l generalizing m with
    | nil => cases m <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases m with
      | nil => contradiction
      | cons y ys => exact ⟨e.1,ih _ e.2⟩
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL,REVERSE]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [REVERSE,List.reverse_cons]
      exact snoc x y r.1 _ _ (ih r.2)

theorem allMem {α : Type} {p : α → Prop} {xs : List α} :
    EVERY p xs ↔ ∀ x ∈ xs, p x := by
  induction xs <;> simp [EVERY, *]

theorem refineFilter {α : Type} (P Q : α → Prop) (xs : List α)
    (f : ∀ x, MEM x xs ∧ Q x → P x) : FILTER Q (FILTER P xs) = FILTER Q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have g := ih fun a h => f a ⟨List.mem_cons_of_mem _ h.1,h.2⟩
    have k : Q x → P x := fun h => f x ⟨List.mem_cons_self,h⟩
    by_cases a : P x <;> by_cases b : Q x <;> simp_all [FILTER]

theorem filterMem {α : Type} {P : α → Prop} {xs : List α} {x : α}
    (h : MEM x (FILTER P xs)) : MEM x xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    rw [FILTER] at h
    split at h
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id ih)
    · exact List.mem_cons_of_mem _ (ih h)

theorem relEq {α : Type} (xs ys : List α) : LIST_REL Eq xs ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL]
  | cons x xs ih => cases ys <;> simp [LIST_REL,ih]

theorem emptyUnion : BAG_UNION (EMPTY_BAG : bag Nat) EMPTY_BAG = EMPTY_BAG := rfl

theorem unionNe (x y : bag Nat) :
    BAG_UNION x y ≠ EMPTY_BAG ↔ x ≠ EMPTY_BAG ∨ y ≠ EMPTY_BAG := by
  have h : BAG_UNION x y = EMPTY_BAG ↔ x = EMPTY_BAG ∧ y = EMPTY_BAG := by
    constructor
    · intro e
      constructor <;> funext n <;> have h := congrFun e n <;>
        simp [BAG_UNION,EMPTY_BAG] at h ⊢ <;> first | exact h.1 | exact h.2
    · rintro ⟨rfl,rfl⟩; rfl
  exact (not_congr h).trans (by grind)

theorem elistAppend (xs ys : List exp) :
    elist_globals (xs ++ ys) = BAG_UNION (elist_globals xs) (elist_globals ys) := by
  induction xs <;> funext n <;> simp [elist_globals, *,BAG_UNION,EMPTY_BAG,Nat.add_assoc]

theorem elistRev (xs : List exp) :
    elist_globals (REVERSE xs) = elist_globals xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change elist_globals xs.reverse = _ at ih
    simp only [REVERSE,List.reverse_cons,elistAppend,ih,elist_globals]
    funext n
    simp [BAG_UNION,EMPTY_BAG,Nat.add_comm]

theorem mapExps (cfg : config) (xs : List exp) :
    (compile_exps cfg xs).2.2 = MAP (compile_dec cfg) xs := by
  induction xs <;> simp [MAP,compile_exps,compile_dec, *]

theorem mapMatch (cfg : config) (ps : List (pat × exp)) :
    MAP Prod.snd (compile_match cfg ps).2.2 = MAP (compile_dec cfg) (MAP Prod.snd ps) := by
  induction ps with
  | nil => simp [compile_match,MAP]
  | cons q ps ih =>
    cases q
    simp only [compile_match, MAP, List.map_cons,compile_dec] at *
    rw [ih]

theorem memMapi {α β : Type} (p : β → Prop) (f : Nat → α → β) (xs : List α)
    (h : ∀ i x, p (f i x)) : ∀ y ∈ MAPi f xs, p y := by
  induction xs generalizing f with
  | nil => simp [MAPi]
  | cons x xs ih =>
    simp only [MAPi,List.mem_cons]
    rintro y (rfl|m)
    · exact h _ _
    · exact ih _ (fun i => h (i+1)) _ m

theorem zipRhs {α β γ : Type} (f : α → β) (g : α → γ) (xs : List α) :
    MAP Prod.snd (ZIP (MAP f xs, MAP g xs)) = MAP g xs := by
  induction xs <;> simp [MAP,ZIP, *]


theorem preserveBindings (P : exp → Prop) (t : backend_common.tra)
    (var : ∀ x, P (.Var_local t x))
    (app : ∀ j x, P x → P (.App t (.El j) [x]))
    (letP : ∀ nm x e, P x → P e → P (.Let t (some nm) x e))
    (i : Nat) (bs : List (pat × Nat × exp)) (e : exp) :
    P e → EVERY (fun q => P q.2.2) bs → P (compile_pat_bindings t i bs e).2 := by
  have fold (x : exp) (hx : P x) (l : List ((Nat × mlstring.mlstring) × pat × Nat × exp)) (b : exp)
      (hb : P b) : P (FOLDR (fun q y => exp.Let t (some q.1.2) (.App t (.El q.1.1) [x]) y) b l) := by
    induction l with
    | nil => exact hb
    | cons q l ih => exact letP _ _ _ (app _ _ hx) ih
  induction i,bs,e using compile_pat_bindings.induct t <;>
    simp only [compile_pat_bindings,EVERY] <;> intro he h
  · exact he
  · rename_i ih; exact ih he h.2
  · rename_i ih; exact letP _ _ _ h.1 (ih he h.2)
  · rename_i ih; exact ih he h.2
  · rename_i ih
    apply fold _ h.1
    apply ih he
    simp +zetaDelta only [allMem, MAP, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun q _ => var _,allMem.mp h.2⟩
  · rename_i ih
    exact letP _ _ _ h.1 (letP _ _ _ (var _) (ih he ⟨var _,h.2⟩))
  · rename_i ih
    exact letP _ _ _ (app _ _ h.1) (ih he ⟨var _,h.2⟩)

theorem preserveNaive (P : exp → Prop) (t : backend_common.tra)
    (boolP : ∀ b, P (flatLang.Bool t b))
    (app : ∀ j x, P x → P (.App t (.El j) [x]))
    (lit : ∀ l x, P x → P (.App t (.Src .Equality) [x,.Lit t l]))
    (tag : ∀ i n x, P x → P (.App t (.TagLenEq i n) [x]))
    (smart : ∀ a b c, P a → P b → P c → P (SmartIf t a b c))
    (xs : List (pat × exp)) :
    EVERY (fun q => P q.2) xs → P (naive_pattern_match t xs) := by
  have more (v : exp) (ps : List pat) (m : List (pat × exp)) (h : P v)
      (k : EVERY (fun q => P q.2) m) :
      EVERY (fun q => P q.2) (MAPi (fun i p => (p,exp.App t (.El i) [v])) ps ++ m) := by
    rw [allMem,List.forall_mem_append]
    exact ⟨memMapi _ _ _ (fun _ _ => app _ _ h),allMem.mp k⟩
  induction xs using naive_pattern_match.induct t <;>
    simp only [naive_pattern_match,EVERY] <;> intro h
  all_goals first
    | exact boolP _
    | (apply_assumption; exact h.2)
    | (apply_assumption; exact more _ _ _ h.1 h.2)
    | (apply_assumption; exact ⟨h.1,h.2⟩)
    | (apply_assumption; exact ⟨app _ _ h.1,h.2⟩)
    | exact smart _ _ _ (lit _ _ h.1) (by apply_assumption; exact h.2) (boolP _)
    | exact smart _ _ _ (tag _ _ _ h.1) (by apply_assumption; exact more _ _ _ h.1 h.2) (boolP _)

theorem emptyLeft (b : bag Nat) : BAG_UNION EMPTY_BAG b = b := by
  funext n
  simp [BAG_UNION,EMPTY_BAG]

theorem emptyRight (b : bag Nat) : BAG_UNION b EMPTY_BAG = b := rfl

theorem noEffectsBindings (t : backend_common.tra) (i : Nat) (bs : List (pat × Nat × exp)) (e : exp) :
    EVERY (fun q => set_globals q.2.2 = EMPTY_BAG) bs →
    set_globals (compile_pat_bindings t i bs e).2 = set_globals e := by
  have fold (x : exp) (hx : set_globals x = EMPTY_BAG)
      (l : List ((Nat × mlstring.mlstring) × pat × Nat × exp)) (b : exp) :
      set_globals (FOLDR (fun q y => exp.Let t (some q.1.2) (.App t (.El q.1.1) [x]) y) b l)
        = set_globals b := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [FOLDR,List.foldr_cons,set_globals,elist_globals,op_gbag,hx,emptyLeft] at *
      exact ih
  induction i,bs,e using compile_pat_bindings.induct t <;>
    simp only [compile_pat_bindings,EVERY] <;> intro h
  · trivial
  all_goals rename_i ih
  all_goals try simp only [set_globals,elist_globals,op_gbag,h.1,emptyLeft]
  · exact ih h.2
  · exact ih h.2
  · exact ih h.2
  · rw [fold _ h.1]
    apply ih
    simp +zetaDelta only [allMem, MAP, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun q _ => by simp [set_globals],allMem.mp h.2⟩
  · exact ih ⟨by simp [set_globals],h.2⟩
  · exact ih ⟨by simp [set_globals],h.2⟩

theorem byExpSize (P : exp → Prop)
    (h : ∀ x, (∀ y, sizeOf y < sizeOf x → P y) → P x) : ∀ x, P x :=
  fun x => (_root_.measure sizeOf).wf.induction x h

theorem hasGlobal {α : Type} (f : α → exp) (xs : List α) :
    elist_globals (MAP f xs) ≠ EMPTY_BAG ↔ ∃ x ∈ xs, set_globals (f x) ≠ EMPTY_BAG := by
  simp [elist_globals_eq_empty,MAP,MEM]

theorem expFlagList (cfg : config) (xs : List exp) :
    (compile_exps cfg xs).2.1 ↔ ∃ x ∈ xs, (compile_exp cfg x).2.1 := by
  induction xs <;> simp [compile_exps, *]

theorem matchFlagList (cfg : config) (xs : List (pat × exp)) :
    (compile_match cfg xs).2.1 ↔ ∃ x ∈ xs, (compile_exp cfg x.2).2.1 := by
  induction xs with
  | nil => simp [compile_match]
  | cons a xs ih => cases a; simp [compile_match,ih]

theorem exMem {α : Type} (p : α → Prop) (xs : List α) :
    EXISTS p xs ↔ ∃ x ∈ xs, p x := by
  induction xs <;> simp [EXISTS, *]

theorem subPoint (x y : bag Nat) : SUB_BAG x y ↔ ∀ i, x i ≤ y i :=
  ⟨fun h i => h i _ (Nat.le_refl _),fun h i _ a => Nat.le_trans a (h i)⟩

theorem subMapGlobals {α : Type} (f g : α → exp) (xs : List α)
    (h : ∀ a ∈ xs, SUB_BAG (set_globals (f a)) (set_globals (g a))) :
    SUB_BAG (elist_globals (MAP f xs)) (elist_globals (MAP g xs)) := by
  simp only [subPoint] at *
  induction xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons a xs ih =>
    intro i
    simp only [MAP,List.map_cons,elist_globals,BAG_UNION]
    exact Nat.add_le_add (h a List.mem_cons_self i)
      (ih (fun x m => h x (List.mem_cons_of_mem _ m)) i)


open semanticPrimitives (Rval)

theorem evEl {κ φ : Type} (s : state κ φ) (env : environment v) (t : backend_common.tra)
    (n : Nat) (x : exp) (u w : v) (h : evaluate env s [x] = (s,Rval [u]))
    (g : do_app s (.El n) [u] = some (s,Rval w)) :
    evaluate env s [.App t (.El n) [x]] = (s,Rval [w]) := by
  simp [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,REVERSE,h,g,evaluate.list_result]

theorem evEq {κ φ : Type} (s : state κ φ) (env : environment v) (t : backend_common.tra)
    (x y : exp) (u w z : v) (h : evaluate env s [x] = (s,Rval [u]))
    (k : evaluate env s [y] = (s,Rval [w]))
    (g : do_app s (.Src .Equality) [u,w] = some (s,Rval z)) :
    evaluate env s [.App t (.Src .Equality) [x,y]] = (s,Rval [z]) := by
  have e : evaluate env s [y,x] = (s,Rval [w,u]) := by
    rw [evaluate_cons,k]; simp [h]
  simp [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,REVERSE,e,g,evaluate.list_result]

theorem evIf {κ φ : Type} (s : state κ φ) (env : environment v) (t : backend_common.tra)
    (x y z : exp) (b : Prop) (h : evaluate env s [x] = (s,Rval [Boolv b]))
    (k : do_if (Boolv b) y z = some (if b then y else z)) :
    evaluate env s [.If t x y z] = evaluate env s [if b then y else z] := by
  simp [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1,h,HD,k]

theorem appEqRule {κ φ : Type} (s : state κ φ) (x y : v) :
    do_app s (.Src .Equality) [x,y] =
      match do_cmp x y with
      | .Cmp_type_error => none
      | .Cmp_val n => some (s,Rval (Boolv (n = 0))) := by rfl

theorem appElCon {κ φ : Type} (s : state κ φ) (c) (xs : List v) (n : Nat) :
    do_app s (.El n) [Conv c xs] =
    if n < LENGTH xs then some (s,Rval (EL n xs)) else none := by rfl

theorem appElLoc {κ φ : Type} (s : state κ φ) (b : Prop) (i : Nat) :
    do_app s (.El 0) [Loc b i] =
    match semanticPrimitives.store_lookup i s.refs with
    | some (.Refv x) => some (s,Rval x)
    | _ => none := by
  change (if (0 : Nat) ≠ 0 then none else _) = _
  rw [if_neg (by simp)]
  rfl

theorem appTag {κ φ : Type} (s : state κ φ) (i ty xs n l) :
    do_app s (.TagLenEq n l) [Conv (some (i,ty)) xs] =
      some (s,Rval (Boolv (encode_ctor_tag i ty = n ∧ LENGTH xs = l))) := by rfl
theorem enumSnd {α : Type} (xs : List α) (n : Nat) : (misc.enumerate n xs).map Prod.snd = xs := by
  induction xs generalizing n <;> simp [misc.enumerate, *]

theorem enumRel {α β γ : Type} [Nonempty α] [Nonempty β] (R : γ → β → Prop)
    (f : Nat × α → γ) (xs : List α) (ys : List β) (n : Nat)
    (l : LENGTH xs = LENGTH ys) (a : List γ) (b : List β) (h : LIST_REL R a b)
    (g : ∀ i, i < LENGTH xs → R (f (n+i,EL i xs)) (EL i ys)) :
    LIST_REL R ((misc.enumerate n xs).map f ++ a) (ys ++ b) := by
  induction xs generalizing ys n with
  | nil => cases ys <;> simp_all [LENGTH,misc.enumerate]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LENGTH] at l
    | cons y ys =>
      simp only [misc.enumerate,List.map_cons,List.cons_append,LIST_REL]
      refine ⟨g 0 (Nat.zero_lt_succ _),ih ys (n+1) (Nat.succ.inj l) ?_⟩
      intro i k
      rw [show n+1+i = n+(i+1) by omega]
      exact g (i+1) (Nat.succ_lt_succ k)

theorem filtIff {α : Type} (x : α) (P : α → Prop) (xs : List α) :
    x ∈ FILTER P xs ↔ x ∈ xs ∧ P x := by
  induction xs with
  | nil => simp [FILTER]
  | cons a xs ih =>
    by_cases h : P a <;> by_cases e : x = a <;> simp_all [FILTER]

theorem getAdded {α : Type} (xs : List α) (f : α → ast.varN) (g : α → v)
    (env : List (ast.varN × v)) (a : α) (h : a ∈ xs)
    (k : ∀ b ∈ xs, f b = f a → g b = g a) :
    ALOOKUP (xs.map (fun x => (f x,g x)) ++ env) (f a) = some (g a) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,ALOOKUP]
    split
    · rename_i e
      exact congrArg some (k x List.mem_cons_self (by first | exact e | exact e.symm))
    · apply ih _ (fun b m => k b (List.mem_cons_of_mem _ m))
      rcases List.mem_cons.mp h with rfl|m
      · contradiction
      · exact m

theorem patSubBound (j : Nat) (ps : List pat)
    (h : EVERY (fun n => flat_pattern.dec_name_to_num n < j) (pats_bindings ps)) :
    ∀ p ∈ ps, EVERY (fun n => flat_pattern.dec_name_to_num n < j) (pat_bindings p) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [pats_bindings,allMem,List.forall_mem_append] at h
    rintro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact allMem.mpr h.2
    · exact ih (allMem.mpr h.1) _ m

end Aux.M9PartD

namespace flat_patternProof
open _root_.Aux.M9PartD
open HOL misc flatLang flat_pattern flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error Rval store_v)
open semanticPrimitivesProps (sv_rel)

/- HOL4: op_sets_globals op = (op_gbag op <> {||}) -/
theorem op_sets_globals_gbag (op : flatLang.op) :
    op_sets_globals op ↔ op_gbag op ≠ EMPTY_BAG := by
  cases op <;> simp [op_sets_globals, op_gbag]
  rename_i n
  intro h
  have := congrFun h n
  simp [BAG_INSERT, EMPTY_BAG] at this

/- HOL4: (!cfg x. FST (SND (compile_exp cfg x)) =
    (set_globals x <> {||})) /\
   (!cfg xs. FST (SND (compile_exps cfg xs)) =
    (elist_globals xs <> {||})) /\
  (!cfg ps. FST (SND (compile_match cfg ps)) =
    (elist_globals (MAP SND ps) <> {||})) -/
theorem compile_exp_set_globals_FST_SND :
    (∀ cfg x, (compile_exp cfg x).2.1 ↔ set_globals x ≠ EMPTY_BAG) ∧
    (∀ cfg xs, (compile_exps cfg xs).2.1 ↔ elist_globals xs ≠ EMPTY_BAG) ∧
    (∀ cfg ps, (compile_match cfg ps).2.1 ↔ elist_globals (MAP Prod.snd ps) ≠ EMPTY_BAG) := by
  have go (cfg : config) : ∀ x, (compile_exp cfg x).2.1 ↔ set_globals x ≠ EMPTY_BAG := by
    apply byExpSize
    intro x ih
    have rows (ps : List (pat × exp)) (h : sizeOf ps < sizeOf x) :
        (compile_match cfg ps).2.1 ↔ elist_globals (MAP Prod.snd ps) ≠ EMPTY_BAG := by
      rw [matchFlagList,hasGlobal]
      exact exists_congr fun a => and_congr_right fun m => ih _ (by hol_decr)
    have seq (xs : List exp) (h : sizeOf xs < sizeOf x) :
        (compile_exps cfg (REVERSE xs)).2.1 ↔ elist_globals xs ≠ EMPTY_BAG := by
      rw [expFlagList]
      simp [REVERSE,elist_globals_eq_empty,MEM]
      exact exists_congr fun a => and_congr_right fun m => ih _ (by hol_decr)
    cases x with
    | Handle t e ps | Mat t e ps =>
      rw [compile_exp,set_globals,unionNe]
      exact or_congr (ih _ (by hol_decr)) (rows ps (by hol_decr))
    | Con t id xs => rw [compile_exp,set_globals]; exact seq xs (by hol_decr)
    | App t op xs =>
      rw [compile_exp,set_globals,unionNe]
      exact or_congr (seq xs (by hol_decr)) (op_sets_globals_gbag _)
    | Letrec t fs e =>
      rw [compile_exp,set_globals,unionNe,or_comm]
      apply or_congr _ (ih e (by hol_decr))
      rw [exMem,hasGlobal]
      constructor
      · rintro ⟨z,m,h⟩
        obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
        clear m
        exact ⟨q,mq,(ih q.2.2 (by hol_decr)).mp h⟩
      · rintro ⟨q,mq,h⟩
        exact ⟨_,List.mem_map.mpr ⟨q,mq,rfl⟩,(ih q.2.2 (by hol_decr)).mpr h⟩
    | If t a b c =>
      rw [compile_exp,set_globals,unionNe,unionNe,or_assoc]
      exact or_congr (ih _ (by hol_decr)) (or_congr (ih _ (by hol_decr)) (ih _ (by hol_decr)))
    | Let t n a b =>
      cases n <;> rw [compile_exp,set_globals,unionNe]
      all_goals exact or_congr (ih _ (by hol_decr)) (ih _ (by hol_decr))
    | Raise t a | Tick t a | Fun t _ a => rw [compile_exp,set_globals]; exact ih a (by hol_decr)
    | _ => simp [compile_exp,set_globals]
  refine ⟨go,?_,?_⟩
  · intro cfg xs
    simp [expFlagList,go,elist_globals_eq_empty,MEM]
  · intro cfg ps
    rw [matchFlagList,hasGlobal]
    simp only [go]

/- HOL4: (!cfg x i sg y. compile_exp cfg x = (i, sg, y) ==>
    sg = (set_globals x <> {||})) /\
   (!cfg xs i sg ys. compile_exps cfg xs = (i, sg, ys) ==>
    sg = (elist_globals xs <> {||})) /\
  (!cfg ps i sg ps2. compile_match cfg ps = (i, sg, ps2) ==>
    sg = (elist_globals (MAP SND ps) <> {||})) -/
theorem compile_exp_set_globals_tup :
    (∀ cfg x i sg y, compile_exp cfg x = (i, sg, y) → (sg ↔ set_globals x ≠ EMPTY_BAG)) ∧
    (∀ cfg xs i sg ys, compile_exps cfg xs = (i, sg, ys) → (sg ↔ elist_globals xs ≠ EMPTY_BAG)) ∧
    (∀ cfg ps i sg ps2, compile_match cfg ps = (i, sg, ps2) →
      (sg ↔ elist_globals (MAP Prod.snd ps) ≠ EMPTY_BAG)) := by
  obtain ⟨a,b,c⟩ := compile_exp_set_globals_FST_SND
  refine ⟨?_, ?_, ?_⟩
  · intro cfg x i sg y h
    simpa only [h] using a cfg x
  · intro cfg xs i sg ys h
    simpa only [h] using b cfg xs
  · intro cfg ps i sg ps2 h
    simpa only [h] using c cfg ps

/- HOL4: sum_string_ords i s = SUM (MAP (\c. ORD c - 35) (DROP i (explode s))) -/
theorem sum_string_ords_eq (i : Nat) (s : mlstring.mlstring) :
    sum_string_ords i s = SUM (MAP (fun c => ORD c - 35) (DROP i (mlstring.explode s))) := by
  cases s with
  | implode xs =>
    rw [mlstring.explode_implode]
    induction i using sum_string_ords.induct (mlstring.implode xs) with
    | case1 i h ih =>
      rw [sum_string_ords, if_pos h, ih]
      have e : DROP i xs = EL i xs :: DROP (i+1) xs := by
        change i < xs.length at h
        clear ih
        induction i generalizing xs with
        | zero => cases xs <;> simp_all [DROP, EL, HD]
        | succ i ih =>
          cases xs with
          | nil => simp at h
          | cons x xs => exact ih xs (Nat.lt_of_succ_lt_succ h)
      rw [e]
      rfl
    | case2 i h =>
      rw [sum_string_ords, if_neg h]
      change ¬ i < xs.length at h
      simp [DROP, List.drop_eq_nil_of_le (Nat.le_of_not_lt h), MAP, SUM]

/- HOL4: !xs. dec_name_to_num (implode (enc_num_to_name_aux i xs)) =
  i + SUM (MAP (\c. ORD c - 35) xs) -/
theorem dec_enc_aux (i : Nat) :
    ∀ xs, dec_name_to_num (mlstring.implode (enc_num_to_name_aux i xs)) =
      i + SUM (MAP (fun c => ORD c - 35) xs) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro xs
    rw [enc_num_to_name_aux]
    split
    · rename_i h
      rw [dec_name_to_num, if_neg (by simp [mlstring.strlen_implode, LENGTH]),
        if_pos (by exact ⟨rfl,rfl⟩), sum_string_ords_eq, mlstring.explode_implode]
      change ORD (CHR (i + 35)) - 35 + SUM _ = _
      have hi : i + 35 < 256 := by omega
      simp [ORD, CHR, hi]
    · rw [ih (i-90) (by omega)]
      change i - 90 + (90 + SUM (MAP (fun c => ORD c - 35) xs)) = _
      omega

/- HOL4: dec_name_to_num (enc_num_to_name i) = i -/
theorem dec_enc (i : Nat) : dec_name_to_num (enc_num_to_name i) = i := by
  simpa [enc_num_to_name, MAP, SUM] using dec_enc_aux i []

/- HOL4: (enc_num_to_name i = enc_num_to_name j) = (i = j) -/
theorem enc_num_to_name_inj (i j : Nat) : enc_num_to_name i = enc_num_to_name j ↔ i = j := by
  constructor
  · intro h
    simpa only [dec_enc] using congrArg dec_name_to_num h
  · exact congrArg enc_num_to_name

/- HOL4: !xs ys. LIST_REL R xs ys /\
  (!x y. R x y /\ MEM x xs /\ MEM y ys /\ (v = FST x \/ v = FST y) ==>
    FST x = FST y /\ R2 (SND x) (SND y))
  ==> OPTREL R2 (ALOOKUP xs v) (ALOOKUP ys v) -/
theorem LIST_REL_ALOOKUP_OPTREL {α β γ : Type} (R : α × β → α × γ → Prop) (R2 : β → γ → Prop) (v : α) :
    ∀ xs ys, LIST_REL R xs ys ∧
      (∀ x y, R x y ∧ MEM x xs ∧ MEM y ys ∧ (v = x.1 ∨ v = y.1) → x.1 = y.1 ∧ R2 x.2 y.2) →
      OPTREL R2 (ALOOKUP xs v) (ALOOKUP ys v) := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL, ALOOKUP, OPTREL]
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil => simp [LIST_REL]
    | cons b ys =>
      rcases a with ⟨x,u⟩
      rcases b with ⟨y,w⟩
      simp only [LIST_REL, MEM, List.mem_cons, ALOOKUP]
      rintro ⟨⟨r,rs⟩,f⟩
      by_cases e : v = x ∨ v = y
      · obtain ⟨eq, rr⟩ := f _ _ ⟨r, .inl rfl, .inl rfl, e⟩
        change x = y at eq
        subst y
        have : v = x := e.elim id id
        subst v
        simpa [OPTREL] using rr
      · rw [if_neg (fun h => e (.inl h.symm)), if_neg (fun h => e (.inr h.symm))]
        exact ih ys ⟨rs, fun a b h => f a b ⟨h.1,.inr h.2.1,.inr h.2.2.1,h.2.2.2⟩⟩

/- HOL4: !xs ys. LIST_REL R xs ys /\
  (!x y. R x y /\ MEM x xs /\ MEM y ys /\ (v = FST x \/ v = FST y) ==> x = y)
  ==> ALOOKUP xs v = ALOOKUP ys v -/
theorem LIST_REL_ALOOKUP {α β : Type} (R : α × β → α × β → Prop) (v : α) :
    ∀ xs ys, LIST_REL R xs ys ∧
      (∀ x y, R x y ∧ MEM x xs ∧ MEM y ys ∧ (v = x.1 ∨ v = y.1) → x = y) →
      ALOOKUP xs v = ALOOKUP ys v := by
  rintro xs ys ⟨r,f⟩
  have h := LIST_REL_ALOOKUP_OPTREL R Eq v xs ys ⟨r, fun a b h => by
    rw [f a b h]; exact ⟨rfl,rfl⟩⟩
  revert h
  cases ALOOKUP xs v <;> cases ALOOKUP ys v <;> simp [OPTREL]

/- HOL4: !xs ys. LIST_REL R (FILTER P1 xs) (FILTER P2 ys) /\
  (!x. MEM x xs /\ P3 x ==> P1 x) /\
  (!y. MEM y ys /\ P4 y ==> P2 y) /\
  (!x y. MEM x xs /\ MEM y ys /\ R x y ==> P3 x = P4 y)
  ==> LIST_REL R (FILTER P3 xs) (FILTER P4 ys) -/
theorem LIST_REL_FILTER_MONO {α β : Type} (R : α → β → Prop) (P1 P3 : α → Prop) (P2 P4 : β → Prop) :
    ∀ xs ys, LIST_REL R (FILTER P1 xs) (FILTER P2 ys) ∧
      (∀ x, MEM x xs ∧ P3 x → P1 x) ∧
      (∀ y, MEM y ys ∧ P4 y → P2 y) ∧
      (∀ x y, MEM x xs ∧ MEM y ys ∧ R x y → (P3 x ↔ P4 y)) →
      LIST_REL R (FILTER P3 xs) (FILTER P4 ys) := by
  rintro xs ys ⟨r,f,g,h⟩
  rw [← refineFilter P1 P3 xs f, ← refineFilter P2 P4 ys g]
  have k : ∀ x y, MEM x (FILTER P1 xs) ∧ MEM y (FILTER P2 ys) ∧ R x y → (P3 x ↔ P4 y) :=
    fun x y e => h x y ⟨filterMem e.1, filterMem e.2.1,e.2.2⟩
  generalize FILTER P1 xs = as at r k ⊢
  generalize FILTER P2 ys = bs at r k ⊢
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [LIST_REL,FILTER]
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have eq := k a b ⟨List.mem_cons_self,List.mem_cons_self,r.1⟩
      have t := ih bs r.2 fun x y e => k x y ⟨List.mem_cons_of_mem _ e.1,List.mem_cons_of_mem _ e.2.1,e.2.2⟩
      rw [FILTER,FILTER,eq]
      split
      · exact ⟨r.1,t⟩
      · exact t

/- HOL4: ~ P ==> ((if P then x else y) = y) -/
theorem COND_false {α : Type} (P : Prop) (x y : α) : ¬ P → (if P then x else y) = y := by
  exact fun h => if_neg h

/- HOL4: P ==> ((if P then x else y) = x) -/
theorem COND_true {α : Type} (P : Prop) (x y : α) : P → (if P then x else y) = x := by
  exact fun h => if_pos h

/- HOL4: ∀xs ys.
    FILTER P1 xs = FILTER P2 ys ∧ (∀x. MEM x xs ∧ P3 x ⇒ P1 x) ∧ (∀y. MEM y ys ∧ P4 y ⇒ P2 y) ∧
    (∀x y. MEM x xs ∧ MEM y ys ∧ x = y ⇒ (P3 x ⇔ P4 y)) ⇒
    FILTER P3 xs = FILTER P4 ys -/
theorem FILTER_EQ_MONO {α : Type} (P1 P2 P3 P4 : α → Prop) :
    ∀ xs ys, FILTER P1 xs = FILTER P2 ys ∧
      (∀ x, MEM x xs ∧ P3 x → P1 x) ∧
      (∀ y, MEM y ys ∧ P4 y → P2 y) ∧
      (∀ x y, MEM x xs ∧ MEM y ys ∧ x = y → (P3 x ↔ P4 y)) →
      FILTER P3 xs = FILTER P4 ys := by
  rintro xs ys ⟨h,f⟩
  exact (relEq _ _).mp (LIST_REL_FILTER_MONO Eq P1 P3 P2 P4 xs ys ⟨(relEq _ _).mpr h,f⟩)

/- HOL4: ∀xs ys.
    FILTER P1 xs = ys ∧ (∀x. MEM x xs ∧ P3 x ⇒ P1 x) ∧ (∀x y. MEM x xs ∧ MEM y ys ∧ x = y ⇒ (P3 x ⇔ P3 y)) ⇒
    FILTER P3 xs = FILTER P3 ys -/
theorem FILTER_EQ_MONO_TRANS {α : Type} (P1 P3 : α → Prop) :
    ∀ xs ys, FILTER P1 xs = ys ∧
      (∀ x, MEM x xs ∧ P3 x → P1 x) ∧
      (∀ x y, MEM x xs ∧ MEM y ys ∧ x = y → (P3 x ↔ P3 y)) →
      FILTER P3 xs = FILTER P3 ys := by
  rintro xs _ ⟨rfl,f,_⟩
  exact (refineFilter P1 P3 xs f).symm

/- HOL4: !xs ys. FILTER P xs = ys /\ (!z. P (x, z)) ==>
  ALOOKUP xs x = ALOOKUP ys x -/
theorem FILTER_EQ_ALOOKUP_EQ {α β : Type} (P : α × β → Prop) (x : α) :
    ∀ xs ys, FILTER P xs = ys ∧ (∀ z, P (x, z)) → ALOOKUP xs x = ALOOKUP ys x := by
  rintro xs _ ⟨rfl,h⟩
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    by_cases e : a = x
    · subst a; simp [FILTER, h, ALOOKUP]
    · by_cases k : P (a,b) <;> simp [FILTER, k, ALOOKUP, e, ih]

/- HOL4: ∀xs. (∀z. P (x,z)) ⇒ ALOOKUP (FILTER P xs) x = ALOOKUP xs x -/
theorem ALOOKUP_FILTER_EQ {α β : Type} (P : α × β → Prop) (x : α) :
    ∀ xs, (∀ z, P (x, z)) → ALOOKUP (FILTER P xs) x = ALOOKUP xs x := by
  intro xs h
  exact (FILTER_EQ_ALOOKUP_EQ P x xs _ ⟨rfl,h⟩).symm

/- HOL4: !xs i x. MEM x (enumerate i xs) = (?j. j < LENGTH xs /\ x = (i + j, EL j xs)) -/
theorem MEM_enumerate_EL {α : Type} [Nonempty α] :
    ∀ (xs : List α) (i : Nat) (x : Nat × α),
      MEM x (enumerate i xs) ↔ ∃ j, j < LENGTH xs ∧ x = (i + j, EL j xs) := by
  intro xs
  induction xs with
  | nil => simp [enumerate, MEM, LENGTH]
  | cons a xs ih =>
    intro i x
    simp only [enumerate, MEM, List.mem_cons, ih, LENGTH, List.length_cons]
    constructor
    · rintro (rfl | ⟨j,h,rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨j+1, by omega, by simp [EL, TL, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm]; omega⟩
    · rintro ⟨_ | j,h,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j, by omega, by simp [EL, TL, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm]; omega⟩

/- HOL4: !xs i. ALL_DISTINCT (enumerate i xs) -/
theorem ALL_DISTINCT_enumerate {α : Type} :
    ∀ (xs : List α) (i : Nat), ALL_DISTINCT (enumerate i xs) := by
  intro xs
  induction xs with
  | nil => intro i; trivial
  | cons a xs ih =>
    intro i
    letI : Nonempty α := ⟨a⟩
    refine ⟨?_,ih _⟩
    intro m
    obtain ⟨j,_,e⟩ := (MEM_enumerate_EL xs (i+1) (i,a)).mp m
    have := congrArg Prod.fst e
    simp at this
    omega

/- HOL4: pure_eval_to s env exp v = (evaluate env s [exp] = (s, Rval [v])) -/
def pure_eval_to {κ φ : Type} (s : state κ φ) (env : environment v) (exp : exp) (v : v) : Prop :=
  evaluate env s [exp] = (s, Rval [v])

/- HOL4: !xs ys env env' s. pmatch_list s xs ys env = Match env' ==>
  LENGTH xs = LENGTH ys -/
theorem pmatch_list_Match_IMP_LENGTH {κ φ : Type} :
    ∀ xs ys env env' (s : state κ φ), pmatch_list s xs ys env = Match env' →
      LENGTH xs = LENGTH ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [pmatch_list]
  | cons p ps ih =>
    intro ys env env' s
    cases ys with
    | nil => simp [pmatch_list]
    | cons y ys =>
      rw [pmatch_list]
      split
      · simp
      · intro h; exact congrArg Nat.succ (ih _ _ _ _ h)
      · split <;> simp

/- HOL4: !xs xs'. LENGTH xs = LENGTH xs' ==>
  (xs ++ ys = xs' ++ ys' <=> xs = xs' /\ ys = ys') -/
theorem APPEND_LENGTH_EQ {α : Type} (ys ys' : List α) :
    ∀ xs xs' : List α, LENGTH xs = LENGTH xs' →
      (xs ++ ys = xs' ++ ys' ↔ xs = xs' ∧ ys = ys') := by
  intro xs
  induction xs with
  | nil => intro xs'; cases xs' <;> simp [LENGTH]
  | cons x xs ih =>
    intro xs'
    cases xs' with
    | nil => simp [LENGTH]
    | cons a as =>
      intro e
      simp [ih as (Nat.succ.inj e), and_assoc]

/- HOL4: (pmatch_list s (xs ++ ys) vs pre_bindings = Match bindings) =
  (?vs1 vs2 bindings1. vs = vs1 ++ vs2 /\
  pmatch_list s xs vs1 pre_bindings = Match bindings1 /\
  pmatch_list s ys vs2 bindings1 = Match bindings) -/
theorem pmatch_list_append_Match_exists {κ φ : Type} (s : state κ φ) (xs ys : List pat) (vs : List v)
    (pre_bindings bindings : List (varN × v)) :
    pmatch_list s (xs ++ ys) vs pre_bindings = Match bindings ↔
    ∃ vs1 vs2 bindings1, vs = vs1 ++ vs2 ∧
      pmatch_list s xs vs1 pre_bindings = Match bindings1 ∧
      pmatch_list s ys vs2 bindings1 = Match bindings := by
  have step (p : pat) (ps : List pat) (x : v) (xs : List v) (bs out : List (varN × v)) :
      pmatch_list s (p::ps) (x::xs) bs = Match out ↔
      ∃ mid, pmatch s p x bs = Match mid ∧ pmatch_list s ps xs mid = Match out := by
    rw [pmatch_list]
    cases pmatch s p x bs <;> simp
    split <;> simp
  induction xs generalizing vs pre_bindings with
  | nil =>
    constructor
    · exact fun h => ⟨[],vs,pre_bindings,rfl,by rw [pmatch_list],h⟩
    · rintro ⟨a,b,c,rfl,h,k⟩
      cases a <;> simp [pmatch_list] at h
      subst c; exact k
  | cons p ps ih =>
    constructor
    · cases vs with
      | nil => simp [pmatch_list]
      | cons x xs =>
        rw [List.cons_append,step]
        rintro ⟨mid,h,k⟩
        obtain ⟨a,b,c,rfl,r,t⟩ := (ih _ _).mp k
        exact ⟨x::a,b,c,rfl,(step ..).mpr ⟨mid,h,r⟩,t⟩
    · rintro ⟨a,b,c,rfl,h,k⟩
      cases a with
      | nil => simp [pmatch_list] at h
      | cons x xs =>
        obtain ⟨mid,r,t⟩ := (step ..).mp h
        rw [List.cons_append,List.cons_append,step]
        exact ⟨mid,r,(ih _ _).mpr ⟨xs,b,c,rfl,t,k⟩⟩

/- HOL4: ALOOKUP_rel P R env1 env2 =
  (!x. P x ==> OPTREL R (ALOOKUP env1 x) (ALOOKUP env2 x)) -/
def ALOOKUP_rel {α β γ : Type} (P : α → Prop) (R : β → γ → Prop) (env1 : List (α × β))
    (env2 : List (α × γ)) : Prop :=
  ∀ x, P x → OPTREL R (ALOOKUP env1 x) (ALOOKUP env2 x)

/- HOL4: ALOOKUP_rel P R [] [] -/
theorem ALOOKUP_rel_empty {α β γ : Type} (P : α → Prop) (R : β → γ → Prop) :
    ALOOKUP_rel P R [] [] := by
  intro x _
  trivial

/- HOL4: (~ P x ==> ALOOKUP_rel P R ((x, y) :: env1) env2 = ALOOKUP_rel P R env1 env2)
  /\
  (~ P x ==> ALOOKUP_rel P R env1 ((x, y) :: env2) = ALOOKUP_rel P R env1 env2) -/
theorem ALOOKUP_rel_cons_false {α β : Type} (P : α → Prop) (R : β → β → Prop) (x : α) (y : β)
    (env1 env2 : List (α × β)) :
    (¬ P x → (ALOOKUP_rel P R ((x, y) :: env1) env2 ↔ ALOOKUP_rel P R env1 env2)) ∧
    (¬ P x → (ALOOKUP_rel P R env1 ((x, y) :: env2) ↔ ALOOKUP_rel P R env1 env2)) := by
  constructor <;> intro h <;> unfold ALOOKUP_rel <;> apply forall_congr' <;>
    intro a <;> by_cases e : x = a <;> simp_all [ALOOKUP]

/- HOL4: EVERY ((~) o P o FST) xs ==>
  ALOOKUP_rel P R (xs ++ ys) zs =
  ALOOKUP_rel P R ys zs -/
theorem ALOOKUP_rel_APPEND_L_false {α β γ : Type} (P : α → Prop) (R : β → γ → Prop)
    (xs ys : List (α × β)) (zs : List (α × γ)) :
    EVERY (Not ∘ P ∘ Prod.fst) xs →
    (ALOOKUP_rel P R (xs ++ ys) zs ↔ ALOOKUP_rel P R ys zs) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    intro h
    rw [List.cons_append, ← ih h.2]
    unfold ALOOKUP_rel
    apply forall_congr'
    intro q
    by_cases e : a = q
    · subst q; simp [show ¬ P a from h.1]
    · simp [ALOOKUP,e]

/- HOL4: (!x y. P x /\ MEM (x, y) xs ==> R y y) ==> ALOOKUP_rel P R xs xs -/
theorem ALOOKUP_rel_refl {α β : Type} (P : α → Prop) (R : β → β → Prop) (xs : List (α × β)) :
    (∀ x y, P x ∧ MEM (x, y) xs → R y y) → ALOOKUP_rel P R xs xs := by
  intro h x px
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [ALOOKUP]
    split
    · subst a; exact h x b ⟨px, List.mem_cons_self⟩
    · exact ih fun u v g => h u v ⟨g.1,List.mem_cons_of_mem _ g.2⟩

/- HOL4: (P x ==> R y z) /\ ALOOKUP_rel P R ys zs ==>
  ALOOKUP_rel P R ((x, y) :: ys) ((x, z) :: zs) -/
theorem ALOOKUP_rel_cons {α β γ : Type} (P : α → Prop) (R : β → γ → Prop) (x : α) (y : β) (z : γ)
    (ys : List (α × β)) (zs : List (α × γ)) :
    (P x → R y z) ∧ ALOOKUP_rel P R ys zs →
    ALOOKUP_rel P R ((x, y) :: ys) ((x, z) :: zs) := by
  rintro ⟨h,r⟩ a p
  simp only [ALOOKUP]
  split
  · subst a; exact h p
  · exact r a p

/- HOL4: ALOOKUP_rel P R xs ys /\
  (!x y z. P' x ==> P x) /\
  (!x y z. P' x /\ R y z ==> R' y z) ==>
  ALOOKUP_rel P' R' xs ys -/
theorem ALOOKUP_rel_mono {α β γ δ ε : Type} [Nonempty δ] [Nonempty ε] (P P' : α → Prop)
    (R R' : β → γ → Prop) (xs : List (α × β)) (ys : List (α × γ)) :
    ALOOKUP_rel P R xs ys ∧
    (∀ (x : α) (_y : δ) (_z : ε), P' x → P x) ∧
    (∀ x y z, P' x ∧ R y z → R' y z) →
    ALOOKUP_rel P' R' xs ys := by
  rintro ⟨r,f,g⟩ x p
  have h := r x (f x (Classical.ofNonempty) (Classical.ofNonempty) p)
  revert h
  cases ALOOKUP xs x <;> cases ALOOKUP ys x <;> simp [OPTREL]
  exact fun h => g x _ _ ⟨p,h⟩

/- HOL4: (!y z. R y z ==> R' y z) ==>
  ALOOKUP_rel P R xs ys ==>
  ALOOKUP_rel P R' xs ys -/
theorem ALOOKUP_rel_mono_rel {α β γ : Type} (P : α → Prop) (R R' : β → γ → Prop)
    (xs : List (α × β)) (ys : List (α × γ)) :
    (∀ y z, R y z → R' y z) → ALOOKUP_rel P R xs ys → ALOOKUP_rel P R' xs ys := by
  intro f r
  exact ALOOKUP_rel_mono (δ := Unit) (ε := Unit) P P R R' xs ys
    ⟨r,fun _ _ _ => id,fun _ a b h => f a b h.2⟩

/- HOL4: ALOOKUP_rel P R xs1 xs3 /\ ALOOKUP_rel P R xs2 xs4 ==>
  ALOOKUP_rel P R (xs1 ++ xs2) (xs3 ++ xs4) -/
theorem ALOOKUP_rel_append_suff {α β γ : Type} (P : α → Prop) (R : β → γ → Prop)
    (xs1 xs2 : List (α × β)) (xs3 xs4 : List (α × γ)) :
    ALOOKUP_rel P R xs1 xs3 ∧ ALOOKUP_rel P R xs2 xs4 →
    ALOOKUP_rel P R (xs1 ++ xs2) (xs3 ++ xs4) := by
  rintro ⟨r,s⟩ x p
  have app {τ : Type} (as bs : List (α × τ)) :
      ALOOKUP (as ++ bs) x = (ALOOKUP as x).or (ALOOKUP bs x) := by
    induction as with
    | nil => rfl
    | cons a as ih => cases a; simp only [List.cons_append, ALOOKUP, ih]; split <;> rfl
  rw [app,app]
  have h := r x p
  revert h
  cases ALOOKUP xs1 x <;> cases ALOOKUP xs3 x <;> simp [OPTREL,Option.or,s x p]
  exact s x p

/- HOL4: ALOOKUP_rel P (=) xs ys /\ P x ==>
  ALOOKUP xs x = ALOOKUP ys x -/
theorem ALOOKUP_rel_EQ_ALOOKUP {α β : Type} (P : α → Prop) (xs ys : List (α × β)) (x : α) :
    ALOOKUP_rel P Eq xs ys ∧ P x → ALOOKUP xs x = ALOOKUP ys x := by
  rintro ⟨r,p⟩
  have h := r x p
  revert h
  cases ALOOKUP xs x <;> cases ALOOKUP ys x <;> simp [OPTREL]

/- HOL4: !xs ys.
  LIST_REL (\x y. FST x = FST y /\ (P (FST x) ==> R (SND x) (SND y))) xs ys ==>
  ALOOKUP_rel P R xs ys -/
theorem ALOOKUP_rel_eq_fst {α β γ : Type} (P : α → Prop) (R : β → γ → Prop) :
    ∀ (xs : List (α × β)) (ys : List (α × γ)),
      LIST_REL (fun x y => x.1 = y.1 ∧ (P x.1 → R x.2 y.2)) xs ys →
      ALOOKUP_rel P R xs ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL, ALOOKUP_rel_empty]
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil => simp [LIST_REL]
    | cons b ys =>
      cases a; cases b
      simp only [LIST_REL]
      rintro ⟨⟨rfl,h⟩,rs⟩
      exact ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨h,ih _ rs⟩

/- HOL4: an_env with <| v := env.v |> = env -/
theorem env_set_v_noop {α β : Type} (an_env : environment α) (env : environment β) :
    ({ an_env with v := env.v } : environment β) = env := by
  rfl

/- HOL4: !h xs.
  (!x. MEM x xs ==> IS_SOME (f x)) /\
  (!x. IMAGE (THE o f) (set xs) ⊆ new_names) /\
  (!x. MEM x xs ==> (!env2.
    ALOOKUP_rel (\x. x ∉ new_names) (=) env2.v env.v ==>
    evaluate env2 s [g x] = (s, Rval [h x])))
  ==>
  !env2.
  ALOOKUP_rel (\x. x ∉ new_names) (=) env2.v env.v ==>
  evaluate env2 s
    [FOLDR (λx exp. flatLang$Let t (f x) (g x) exp) exp xs] =
  evaluate (env2 with v := MAP (λx. (THE (f x), h x)) (REVERSE xs) ++ env2.v)
        s [exp] -/
theorem pat_bindings_evaluate_FOLDR_lemma {α β κ φ : Type} [Nonempty β] (f : α → Option varN)
    (new_names : set varN) (env : environment v) (s : state κ φ) (g : α → flatLang.exp)
    (t : backend_common.tra) (e : flatLang.exp) :
    ∀ (h : α → v) (xs : List α),
      (∀ x, MEM x xs → IS_SOME (f x)) ∧
      (∀ _x : β, SUBSET (IMAGE (THE ∘ f) (LIST_TO_SET xs)) new_names) ∧
      (∀ x, MEM x xs → ∀ env2 : environment v,
        ALOOKUP_rel (fun x => ¬ IN x new_names) Eq env2.v env.v →
        evaluate env2 s [g x] = (s, Rval [h x])) →
      ∀ env2 : environment v,
        ALOOKUP_rel (fun x => ¬ IN x new_names) Eq env2.v env.v →
        evaluate env2 s [FOLDR (fun x e => flatLang.exp.Let t (f x) (g x) e) e xs] =
        evaluate { env2 with v := MAP (fun x => (THE (f x), h x)) (REVERSE xs) ++ env2.v } s [e] := by
  intro h xs
  induction xs with
  | nil => intros; rfl
  | cons a xs ih =>
    rintro ⟨someF,names,ev⟩ env2 rel
    have g := ev a List.mem_cons_self env2 rel
    have p := someF a List.mem_cons_self
    cases eq : f a with
    | none => simp [eq,IS_SOME] at p
    | some n =>
      have hn : IN n new_names :=
        names Classical.ofNonempty n ⟨a,by simp [eq,THE],List.mem_cons_self⟩
      have k : ALOOKUP_rel (fun x => ¬ IN x new_names) Eq ((n,h a)::env2.v) env.v :=
        ((ALOOKUP_rel_cons_false (fun x => ¬ IN x new_names) Eq n (h a) env2.v env.v).1 (not_not.mpr hn)).mpr rel
      have z := ih ⟨fun x m => someF x (List.mem_cons_of_mem _ m),by
        intro b y hy
        obtain ⟨x,e,m⟩ := hy
        exact names b y ⟨x,e,List.mem_cons_of_mem _ m⟩,
        fun x m => ev x (List.mem_cons_of_mem _ m)⟩ ⟨(n,h a)::env2.v⟩ k
      rw [FOLDR,List.foldr_cons,evaluate,g]
      simpa [eq,fix_clock,opt_bind,HD,MAP,THE,REVERSE,FOLDR,List.append_assoc] using z

/- HOL4: (!i j x. P (f i x) = P (f j x)) ==>
  EVERY P (MAPi f xs) = EVERY P (MAP (f 0) xs) -/
theorem EVERY_MAPi_simple {α β : Type} (P : β → Prop) (f : Nat → α → β) (xs : List α) :
    (∀ i j x, P (f i x) ↔ P (f j x)) →
    (EVERY P (MAPi f xs) ↔ EVERY P (MAP (f 0) xs)) := by
  intro h
  suffices ∀ k, EVERY P (MAPi (fun i => f (i+k)) xs) ↔ EVERY P (MAP (f 0) xs) from this 0
  induction xs with
  | nil => simp [MAPi,MAP]
  | cons x xs ih =>
    intro k
    simp only [MAPi, MAP, List.map_cons, EVERY]
    rw [h (0+k) 0, ← ih (1+k)]
    simp [Nat.add_assoc]

/- HOL4: ! t i n_bindings exp exp2 spt s vs pre_bindings bindings env s2 res vset.
  compile_pat_bindings t i n_bindings exp = (spt, exp2) /\
  pmatch_list s (MAP FST n_bindings) vs pre_bindings = Match bindings /\
  evaluate env s [exp2] = (s2, res) /\
  LIST_REL (\(_, k, v_exp) v. !env2. k ∈ domain spt /\
        ALOOKUP_rel ((\k. k > j /\ k < i) o dec_name_to_num) (=) env2.v env.v
        ==>
        pure_eval_to s env2 v_exp v)
    n_bindings vs /\
  EVERY ((\k. k < j) o dec_name_to_num o FST) pre_bindings /\
  j < i /\
  ALOOKUP_rel ((\k. k < j) o dec_name_to_num) (=) env.v
    (pre_bindings ++ base_vs) /\
  EVERY (\(p, k, _). EVERY (\nm. dec_name_to_num nm < j) (pat_bindings p) /\
        j < k /\ k < i) n_bindings
  ==>
  ?env2. evaluate env2 s [exp] = (s2, res) /\
  ALOOKUP_rel ((\k. k < j) o dec_name_to_num) (=) env2.v (bindings ++ base_vs) -/
set_option maxHeartbeats 2500000 in
theorem compile_pat_bindings_simulation {κ φ γ : Type} [Nonempty γ] (j : Nat)
    (base_vs : List (varN × v)) :
    ∀ (t : backend_common.tra) (i : Nat) (n_bindings : List (pat × Nat × flatLang.exp))
      (e exp2 : flatLang.exp) (spt : HOL.spt Unit) (s : state κ φ) (vs : List v)
      (pre_bindings bindings : List (varN × v)) (env : environment v) (s2 : state κ φ)
      (res : semanticPrimitives.result (List v) v) (_vset : γ),
      compile_pat_bindings t i n_bindings e = (spt, exp2) ∧
      pmatch_list s (MAP Prod.fst n_bindings) vs pre_bindings = Match bindings ∧
      evaluate env s [exp2] = (s2, res) ∧
      LIST_REL (fun (q : pat × Nat × flatLang.exp) (v : v) => ∀ env2 : environment flatSem.v,
          IN q.2.1 (sptree.domain spt) ∧
          ALOOKUP_rel ((fun k => k > j ∧ k < i) ∘ dec_name_to_num) Eq env2.v env.v →
          pure_eval_to s env2 q.2.2 v) n_bindings vs ∧
      EVERY ((fun k => k < j) ∘ dec_name_to_num ∘ Prod.fst) pre_bindings ∧
      j < i ∧
      ALOOKUP_rel ((fun k => k < j) ∘ dec_name_to_num) Eq env.v (pre_bindings ++ base_vs) ∧
      EVERY (fun q => EVERY (fun nm => dec_name_to_num nm < j) (pat_bindings q.1) ∧
        j < q.2.1 ∧ q.2.1 < i) n_bindings →
      ∃ env2, evaluate env2 s [e] = (s2, res) ∧
        ALOOKUP_rel ((fun k => k < j) ∘ dec_name_to_num) Eq env2.v (bindings ++ base_vs) := by
  intro t
  let inside := fun i n => j < dec_name_to_num n ∧ dec_name_to_num n < i
  let valid := fun i (q : pat × Nat × exp) =>
    EVERY (fun nm => dec_name_to_num nm < j) (pat_bindings q.1) ∧ j < q.2.1 ∧ q.2.1 < i
  let good := fun i (tree : spt Unit) (s : state κ φ) (env : environment v)
      (q : pat × Nat × exp) (y : v) => ∀ w : environment v,
      IN q.2.1 (sptree.domain tree) ∧ ALOOKUP_rel (inside i) Eq w.v env.v →
      pure_eval_to s w q.2.2 y
  have ins (tree : spt Unit) (k n : Nat) :
      IN n (sptree.domain (sptree.insert k () tree)) ↔ n = k ∨ IN n (sptree.domain tree) := by
    change sptree.domain _ _ ↔ _ ∨ sptree.domain _ _
    rw [Aux.domain_iff,Aux.domain_iff,Aux.lookup_insert]
    by_cases eq : n = k <;> simp [eq]
  have lift {i i' : Nat} {tree tree' : spt Unit} {s : state κ φ} {env env' : environment v}
      {qs : List (pat × Nat × exp)} {ys : List v}
      (l : i ≤ i') (dom : ∀ n, IN n (sptree.domain tree') → IN n (sptree.domain tree))
      (a : ALOOKUP_rel (inside i) Eq env'.v env.v)
      (r : LIST_REL (good i tree s env) qs ys) :
      LIST_REL (good i' tree' s env') qs ys := by
    induction qs generalizing ys with
    | nil => cases ys <;> exact r
    | cons q qs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        refine ⟨?_,ih r.2⟩
        rintro w ⟨d,g⟩
        apply r.1 w ⟨dom _ d,?_⟩
        intro n hn
        rw [ALOOKUP_rel_EQ_ALOOKUP _ _ _ n ⟨g,hn.1,Nat.lt_of_lt_of_le hn.2 l⟩]
        exact a n hn
  have widen {i i' : Nat} {qs} (l : i ≤ i') (h : EVERY (valid i) qs) : EVERY (valid i') qs :=
    allMem.mpr fun q a => let b := allMem.mp h q a; ⟨b.1,b.2.1,Nat.lt_of_lt_of_le b.2.2 l⟩
  have fresh {i tree s} {env : environment v} {p k y} (lo : j < k) (hi : k < i)
      (a : ALOOKUP env.v (enc_num_to_name k) = some y) :
      good i tree s env (p,k,.Var_local t (enc_num_to_name k)) y := by
    rintro w ⟨_,g⟩
    have eq := ALOOKUP_rel_EQ_ALOOKUP _ _ _ (enc_num_to_name k) ⟨g,by simp [inside,dec_enc,lo,hi]⟩
    simp [pure_eval_to,evaluate,eq,a]
  have letStep (env : environment v) (s : state κ φ) (n : varN) (x z : exp) (y : v)
      (h : pure_eval_to s env x y) :
      evaluate env s [.Let t (some n) x z] = evaluate ⟨(n,y)::env.v⟩ s [z] := by
    unfold pure_eval_to at h
    rw [evaluate,h]
    simp [fix_clock,opt_bind,HD]
  intro i qs e
  induction i,qs,e using compile_pat_bindings.induct t <;>
    rintro body tree s vs pre bs env s2 res a ⟨cc,pm,ev,r,bnd,ji,old,ok⟩ <;>
    rw [compile_pat_bindings] at cc
  · cases vs <;> simp [MAP,pmatch_list] at pm
    cases cc
    subst bs
    exact ⟨env,ev,old⟩
  all_goals
    rcases vs with _|⟨y,ys⟩
    · simp [MAP,pmatch_list] at pm
    simp only [MAP,List.map_cons,pmatch_list] at pm
    split at pm <;> try contradiction
    all_goals try (split at pm <;> contradiction)
  · rename_i ih _ mid g
    rw [pmatch] at g
    cases g
    exact ih _ _ _ _ _ _ _ _ _ a ⟨cc,pm,ev,r.2,bnd,ji,old,ok.2⟩
  · rename_i i n k x ms e tr z eq ih _ mid g
    rw [eq] at cc
    cases cc
    rw [pmatch] at g
    cases g
    have hx := r.1 env ⟨(ins _ k k).mpr (.inl rfl),ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)⟩
    rw [letStep _ _ _ _ _ _ hx] at ev
    have lo : dec_name_to_num n < j := by simpa [pat_bindings,EVERY] using ok.1.1
    let w : environment v := ⟨(n,y)::env.v⟩
    have fr : ALOOKUP_rel (inside i) Eq w.v env.v := by
      rw [show w.v = _ from rfl,(ALOOKUP_rel_cons_false _ _ n y env.v _).1 (by simp [inside]; omega)]
      exact ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)
    exact ih _ _ s ys _ _ w _ _ a ⟨eq,pm,ev,lift (Nat.le_refl _) (fun q h => (ins _ _ _).mpr (.inr h)) fr r.2,
      ⟨lo,bnd⟩,ji,ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => rfl,old⟩,ok.2⟩
  · rename_i ih _ mid g
    cases y <;> simp only [pmatch] at g <;> try contradiction
    split at g
    · cases g
      exact ih _ _ _ _ _ _ _ _ _ a ⟨cc,pm,ev,r.2,bnd,ji,old,ok.2⟩
    · split at g <;> contradiction
  · rename_i i c ps k x ms e ns tr z eq ih _ mid g
    rw [eq] at cc
    cases cc
    cases y <;> simp only [pmatch] at g <;> try contradiction
    rename_i d xs
    split at g <;> try contradiction
    split at g <;> try contradiction
    rename_i stamps
    have len := stamps.2
    let Q := (Nat × varN) × pat × Nat × exp
    let mk := fun (n : Nat) (p : pat) =>
      ((n,enc_num_to_name (i+1+n)),p,i+1+n,exp.Var_local t (enc_num_to_name (i+1+n)))
    let used := FILTER (fun q => IS_SOME (sptree.lookup q.2.2.1 tr)) ns
    let tree := if NULL used then tr else sptree.insert k () tr
    let new : set varN := fun n => i < dec_name_to_num n
    let added := (REVERSE used).map (fun q => (q.1.2,EL q.1.1 xs))
    let w : environment v := ⟨added ++ env.v⟩
    change LIST_REL (good i tree s env) _ _ at r
    have spec (q : Q) (m : q ∈ used) :
        q.1.1 < LENGTH ps ∧ q.1.2 = enc_num_to_name (i+1+q.1.1) := by
      obtain ⟨u,h,rfl⟩ := List.mem_map.mp ((filtIff _ _ _).mp m).1
      obtain ⟨n,l,rfl⟩ := (MEM_enumerate_EL _ _ _).mp h
      simp [l]
    have newM (q : Q) (m : q ∈ used) : new q.1.2 := by
      simp [new,(spec q m).2,dec_enc]; omega
    have fe := pat_bindings_evaluate_FOLDR_lemma (α := Q) (β := Unit)
      (fun q => some q.1.2) new env s (fun q => .App t (.El q.1.1) [x]) t z
      (fun q => EL q.1.1 xs) used
    have back : ALOOKUP_rel (fun n => ¬ IN n new) Eq w.v env.v := by
      apply (ALOOKUP_rel_APPEND_L_false _ _ added _ _ ?_).mpr
      · exact ALOOKUP_rel_refl _ _ _ fun _ _ _ => rfl
      · rw [allMem]
        intro b hb
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
        exact not_not.mpr (newM _ (List.mem_reverse.mp hq))
    have ez : evaluate w s [z] = (s2,res) := by
      have run := fe ⟨fun _ _ => trivial,?_,?_⟩ env (ALOOKUP_rel_refl _ _ _ fun _ _ _ => rfl)
      · rw [run] at ev
        exact ev
      · rintro _ n ⟨q,rfl,hq⟩
        exact newM _ hq
      · intro q hq u hu
        have nt : ¬ NULL used := by
          cases hh : used with
          | nil => rw [hh] at hq; contradiction
          | cons => simp [NULL]
        have px := r.1 u ⟨by simp only [tree,if_neg nt]; exact (ins _ _ _).mpr (.inl rfl),
          fun n hn => hu n (Nat.not_lt_of_ge (Nat.le_of_lt hn.2))⟩
        exact evEl _ _ _ _ _ _ _ px (by rw [appElCon,if_pos (len ▸ (spec _ hq).1)])
    have sdom (n) (h : IN n (sptree.domain tr)) : IN n (sptree.domain tree) := by
      unfold tree
      split
      · exact h
      · exact (ins _ _ _).mpr (.inr h)
    have bt : ALOOKUP_rel (inside i) Eq w.v env.v :=
      fun n hn => back n (Nat.not_lt_of_ge (Nat.le_of_lt hn.2))
    have num : i ≤ i + 2 + LENGTH ps := by omega
    refine ih _ _ s (xs ++ ys) pre bs w _ _ a ⟨eq,?_,ez,?_,bnd,by omega,?_,?_⟩
    · have sn : MAP Prod.fst (MAP Prod.snd ns) = ps := by
        simpa [ns,MAP,Function.comp_def] using enumSnd ps 0
      rw [show MAP Prod.fst (MAP Prod.snd ns ++ ms) = ps ++ MAP Prod.fst ms by
        rw [← sn]; exact List.map_append,pmatch_list_append _ _ _ _ _ _ len,g]
      exact pm
    · have tail := lift num sdom bt r.2
      change LIST_REL (good _ tr s w) _ _
      simp only [ns,MAP,List.map_map]
      apply enumRel _ _ ps xs 0 len _ _ tail
      intro n hn
      simp only [Function.comp_apply,Nat.zero_add]
      rintro u ⟨dom,rel⟩
      have mem : mk n (EL n ps) ∈ used := by
        apply (filtIff ..).mpr
        refine ⟨List.mem_map.mpr ⟨(n,EL n ps),(MEM_enumerate_EL ..).mpr ⟨n,hn,by simp⟩,rfl⟩,?_⟩
        obtain ⟨v,e⟩ := (Aux.domain_iff tr (i+1+n)).mp dom
        simp [mk,e,IS_SOME]
      have look : ALOOKUP w.v (enc_num_to_name (i+1+n)) = some (EL n xs) := by
        apply getAdded (REVERSE used) (fun q => q.1.2) (fun q => EL q.1.1 xs)
          env.v (mk n (EL n ps)) (List.mem_reverse.mpr mem)
        intro b hb e
        rw [(spec _ (List.mem_reverse.mp hb)).2] at e
        have e' := congrArg dec_name_to_num e
        simp [mk,dec_enc] at e'
        rw [e']
      exact fresh (p := EL n ps) (by omega) (by omega) look u ⟨dom,rel⟩
    · intro n hn
      change dec_name_to_num n < j at hn
      rw [ALOOKUP_rel_EQ_ALOOKUP _ _ _ n ⟨back,show ¬ i < dec_name_to_num n by omega⟩]
      exact old n hn
    · change EVERY (valid (i+2+LENGTH ps)) _
      rw [allMem,List.forall_mem_append]
      refine ⟨?_,allMem.mp (widen num ok.2)⟩
      intro b hb
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      obtain ⟨n,l,rfl⟩ := (MEM_enumerate_EL ..).mp hu
      have sb := ok.1.1
      rw [pat_bindings] at sb
      have el : EL n ps ∈ ps := by rw [Aux.EL_eq _ _ l]; exact List.getElem_mem _
      exact ⟨patSubBound j ps sb _ el,by simp; omega,by simp; omega⟩
  · rename_i i p n k x ms e nm tr z eq ih _ mid g
    rw [eq] at cc
    cases cc
    have hx := r.1 env ⟨(ins _ k k).mpr (.inl rfl),ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)⟩
    rw [pmatch] at g
    have b := ok.1.1
    rw [pat_bindings,allMem,List.forall_mem_append] at b
    have lo := b.2 n List.mem_cons_self
    let env1 : environment v := ⟨(n,y)::env.v⟩
    rw [letStep _ _ _ _ _ _ hx,letStep env1 _ nm (.Var_local t n) z y
      (by simp [pure_eval_to,evaluate,env1,ALOOKUP])] at ev
    let w : environment v := ⟨(nm,y)::env1.v⟩
    have fr : ALOOKUP_rel (inside i) Eq w.v env.v := by
      simp only [w,env1]
      rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [inside,nm,dec_enc])]
      rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [inside]; omega)]
      exact ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)
    refine ih _ _ s (y::ys) ((n,y)::pre) bs w _ _ a ⟨eq,?_,ev,
      ⟨fresh (by omega) (by omega) (by simp [w,nm,ALOOKUP]),
       lift (by omega) (fun q h => (ins _ _ _).mpr (.inr h)) fr r.2⟩,
      ⟨lo,bnd⟩,by omega,?_,⟨⟨?_,by simp; omega,by simp⟩,widen (by omega) ok.2⟩⟩
    · simp only [MAP,List.map_cons,pmatch_list,g]
      exact pm
    · simp only [w,env1,List.cons_append]
      rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [nm,dec_enc]; omega)]
      exact ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => rfl,old⟩
    · exact allMem.mpr b.1
  · rename_i i p k x ms e nm tr z eq ih _ mid g
    rw [eq] at cc
    cases cc
    have hx := r.1 env ⟨(ins _ k k).mpr (.inl rfl),ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)⟩
    cases y <;> simp only [pmatch] at g <;> try contradiction
    rename_i flag loc
    split at g <;> try contradiction
    rename_i u lu
    rw [letStep _ _ _ _ _ u (evEl _ _ _ _ _ _ _ hx (by rw [appElLoc,lu]))] at ev
    let w : environment v := ⟨(nm,u)::env.v⟩
    have fr : ALOOKUP_rel (inside i) Eq w.v env.v := by
      simp only [w]
      rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [inside,nm,dec_enc])]
      exact ALOOKUP_rel_refl _ _ _ (fun _ _ _ => rfl)
    refine ih _ _ s (u::ys) pre bs w _ _ a ⟨eq,?_,ev,
      ⟨fresh (by omega) (by omega) (by simp [w,nm,ALOOKUP]),
       lift (by omega) (fun q h => (ins _ _ _).mpr (.inr h)) fr r.2⟩,
      bnd,by omega,?_,⟨⟨?_,by simp; omega,by simp⟩,widen (by omega) ok.2⟩⟩
    · simp only [MAP,List.map_cons,pmatch_list,g]
      exact pm
    · simp only [w]
      rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [nm,dec_enc]; omega)]
      exact old
    · simpa [pat_bindings] using ok.1.1

/- HOL4: (!v v'. simple_basic_val_rel v v' /\
    LIST_REL v_rel (v_container_xs v) (v_container_xs v') ==>
    v_rel v v') /\
  (!N env1 n x env2 cfg.
     env_rel N env1 env2 /\
     FST (compile_exp cfg x) < N ==>
     v_rel (Closure env1 n x)
       (Closure env2 n (SND (SND (compile_exp cfg x))))) /\
  (!N env1 fs x env2 cfg.
     env_rel N env1 env2 /\
     EVERY (\(n,m,e). FST (compile_exp cfg e) < N) fs ==>
     v_rel (Recclosure env1 fs x) (Recclosure env2
         (MAP (\(n,m,e). (n,m, SND (SND (compile_exp cfg e)))) fs) x)) -/
mutual
inductive v_rel : v → v → Prop where
  | basic {x y} : simple_basic_val_rel x y →
      LENGTH (v_container_xs x) = LENGTH (v_container_xs y) →
      (∀ i, i < LENGTH (v_container_xs x) →
        v_rel (EL i (v_container_xs x)) (EL i (v_container_xs y))) → v_rel x y
  | closure {N env1 n x env2 cfg} : env_rel N env1 env2 → (compile_exp cfg x).1 < N →
      v_rel (Closure env1 n x) (Closure env2 n (compile_exp cfg x).2.2)
  | recclosure {N env1 fs x env2 cfg} : env_rel N env1 env2 →
      EVERY (fun q => (compile_exp cfg q.2.2).1 < N) fs →
      v_rel (Recclosure env1 fs x)
        (Recclosure env2 (MAP (fun q => (q.1, q.2.1, (compile_exp cfg q.2.2).2.2)) fs) x)

/- HOL4: (!N env1 env2.
     ALOOKUP_rel (\x. dec_name_to_num x < N) v_rel env1.v env2.v ==>
     env_rel N env1 env2)

The two premises are `ALOOKUP_rel` with `OPTREL` unfolded. -/
inductive env_rel : Nat → environment v → environment v → Prop where
  | intro {N} {env1 env2 : environment v} :
      (∀ x, dec_name_to_num x < N → (ALOOKUP env1.v x = none ↔ ALOOKUP env2.v x = none)) →
      (∀ x y z, dec_name_to_num x < N → ALOOKUP env1.v x = some y → ALOOKUP env2.v x = some z →
        v_rel y z) → env_rel N env1 env2
end

/- HOL4: (v_rel (Litv l) v2 ⇔ v2 = Litv l ∧ v_container_xs v2 = []) ∧
  (v_rel (Conv o' l) v2 ⇔ (∃vs2. v2 = Conv o' vs2) ∧ LIST_REL v_rel l (v_container_xs v2)) ∧
  (v_rel (Closure e m e0) v2 ⇔
   ∃N env2 cfg. v2 = Closure env2 m (SND (SND (compile_exp cfg e0))) ∧ env_rel N e env2 ∧ FST (compile_exp cfg e0) < N) ∧
  (v_rel (Recclosure e l m) v2 ⇔
   ∃N env2 cfg.
     v2 = Recclosure env2 (MAP (λ(n,m,e). (n,m,SND (SND (compile_exp cfg e)))) l) m ∧ env_rel N e env2 ∧
     EVERY (λ(n,m,e). FST (compile_exp cfg e) < N) l) ∧ (v_rel (Loc b n) v2 ⇔ v2 = Loc b n ∧ v_container_xs v2 = []) ∧
  (v_rel (Vectorv l) v2 ⇔ (∃vs2. v2 = Vectorv vs2) ∧ LIST_REL v_rel l (v_container_xs v2)) -/
theorem v_rel_l_cases (v2 : v) (l : ast.lit) (o' : Option (ctor_id × type_id)) (vs : List v)
    (e : environment v) (m : varN) (e0 : exp) (funs : List (varN × varN × exp)) (b : Prop) (n : Nat) :
    (v_rel (Litv l) v2 ↔ v2 = Litv l ∧ v_container_xs v2 = []) ∧
    (v_rel (Conv o' vs) v2 ↔ (∃ vs2, v2 = Conv o' vs2) ∧ LIST_REL v_rel vs (v_container_xs v2)) ∧
    (v_rel (Closure e m e0) v2 ↔
      ∃ N env2 cfg, v2 = Closure env2 m (compile_exp cfg e0).2.2 ∧ env_rel N e env2 ∧
        (compile_exp cfg e0).1 < N) ∧
    (v_rel (Recclosure e funs m) v2 ↔
      ∃ N env2 cfg,
        v2 = Recclosure env2 (MAP (fun q => (q.1, q.2.1, (compile_exp cfg q.2.2).2.2)) funs) m ∧
        env_rel N e env2 ∧ EVERY (fun q => (compile_exp cfg q.2.2).1 < N) funs) ∧
    (v_rel (Loc b n) v2 ↔ v2 = Loc b n ∧ v_container_xs v2 = []) ∧
    (v_rel (Vectorv vs) v2 ↔ (∃ vs2, v2 = Vectorv vs2) ∧ LIST_REL v_rel vs (v_container_xs v2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro h
      cases h with
      | basic e _ _ => change v2 = Litv l at e; subst v2; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,_⟩
      exact .basic rfl rfl (by simp [v_container_xs,LENGTH])
  · constructor
    · intro h
      cases h with
      | basic e l r => exact ⟨e,(relIdx _ _ _).mpr ⟨l,r⟩⟩
    · rintro ⟨e,r⟩
      exact .basic e ((relIdx _ _ _).mp r).1 ((relIdx _ _ _).mp r).2
  · constructor
    · intro h
      cases h with
      | basic e => contradiction
      | closure r k => exact ⟨_,_,_,rfl,r,k⟩
    · rintro ⟨_,_,_,rfl,r,k⟩
      exact .closure r k
  · constructor
    · intro h
      cases h with
      | basic e => contradiction
      | recclosure r k => exact ⟨_,_,_,rfl,r,k⟩
    · rintro ⟨_,_,_,rfl,r,k⟩
      exact .recclosure r k
  · constructor
    · intro h
      cases h with
      | basic e _ _ => change v2 = Loc b n at e; subst v2; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,_⟩
      exact .basic rfl rfl (by simp [v_container_xs,LENGTH])
  · constructor
    · intro h
      cases h with
      | basic e l r => exact ⟨e,(relIdx _ _ _).mpr ⟨l,r⟩⟩
    · rintro ⟨e,r⟩
      exact .basic e ((relIdx _ _ _).mp r).1 ((relIdx _ _ _).mp r).2

/- HOL4: install_conf_rel pat_cfg ic1 ic2 <=>
    (ic2.compile_oracle =
        pure_co (MAP (compile_dec pat_cfg)) o ic1.compile_oracle) /\
    (ic1.compile = pure_cc (MAP (compile_dec pat_cfg)) ic2.compile) -/
def install_conf_rel {κ : Type} (pat_cfg : config) (ic1 ic2 : install_config κ) : Prop :=
  ic2.compile_oracle = pure_co (MAP (compile_dec pat_cfg)) ∘ ic1.compile_oracle ∧
  ic1.compile = pure_cc (MAP (compile_dec pat_cfg)) ic2.compile

/- HOL4: state_rel cfg ^s ^t <=>
    t.clock = s.clock /\
    LIST_REL (sv_rel v_rel) s.refs t.refs /\
    t.ffi = s.ffi /\
    LIST_REL (OPTREL v_rel) s.globals t.globals /\
    install_conf_rel cfg s.eval_config t.eval_config /\
    t.ptr_eq_oracle = s.ptr_eq_oracle

`^s` and `^t` stand for variables of type `('c, 'ffi) flatSem$state`. -/
def state_rel {κ φ : Type} (cfg : config) (s t : state κ φ) : Prop :=
  t.clock = s.clock ∧ LIST_REL (sv_rel v_rel) s.refs t.refs ∧ t.ffi = s.ffi ∧
  LIST_REL (OPTREL v_rel) s.globals t.globals ∧ install_conf_rel cfg s.eval_config t.eval_config ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: install_conf_rel cfg ic1 ic2 ==>
  state_rel cfg (initial_state ffi k ic1 pe)
    (initial_state ffi k ic2 pe) -/
theorem state_rel_initial_state {κ φ : Type} (cfg : config) (ic1 ic2 : install_config κ)
    (ffi : ffi.ffi_state φ) (k : Nat) (pe : Nat → Nat → Prop) :
    install_conf_rel cfg ic1 ic2 →
    state_rel cfg (initial_state ffi k ic1 pe) (initial_state ffi k ic2 pe) := by
  exact fun h => ⟨rfl,True.intro,rfl,True.intro,h,rfl⟩

/- HOL4: state_rel cfg s t ==> t.clock = s.clock -/
theorem state_rel_IMP_clock {κ φ : Type} (cfg : config) (s t : state κ φ) :
    state_rel cfg s t → t.clock = s.clock := by
  exact fun h => h.1

/- HOL4: Overload nv_rel[local] =
  ``\N. ALOOKUP_rel (\x. dec_name_to_num x < N) v_rel`` -/
abbrev nv_rel (N : Nat) : List (varN × v) → List (varN × v) → Prop :=
  ALOOKUP_rel (fun x => dec_name_to_num x < N) v_rel

/- HOL4: (match_rel N (Match env1) (Match env2) <=> nv_rel N env1 env2) /\
  (match_rel N No_match No_match <=> T) /\
  (match_rel N Match_type_error Match_type_error <=> T) /\
  (match_rel N _ _ <=> F) -/
def match_rel (N : Nat) : match_result (List (varN × v)) → match_result (List (varN × v)) → Prop
  | Match env1, Match env2 => nv_rel N env1 env2
  | No_match, No_match => True
  | Match_type_error, Match_type_error => True
  | _, _ => False

/- HOL4: (match_rel N Match_type_error e <=> e = Match_type_error) /\
   (match_rel N e Match_type_error <=> e = Match_type_error) /\
   (match_rel N No_match e <=> e = No_match) /\
   (match_rel N e No_match <=> e = No_match) -/
theorem match_rel_thms (N : Nat) (e : match_result (List (varN × v))) :
    (match_rel N Match_type_error e ↔ e = Match_type_error) ∧
    (match_rel N e Match_type_error ↔ e = Match_type_error) ∧
    (match_rel N No_match e ↔ e = No_match) ∧
    (match_rel N e No_match ↔ e = No_match) := by
  cases e <;> simp [match_rel]

/- HOL4: match_rel N e e' ==>
    (e = No_match /\ e = e')
    \/ (e = Match_type_error /\ e = e')
    \/ (? env1 env2. e = Match env1 /\ e' = Match env2 /\ nv_rel N env1 env2) -/
theorem match_rel_IMP (N : Nat) (e e' : match_result (List (varN × v))) :
    match_rel N e e' →
    (e = No_match ∧ e = e') ∨
    (e = Match_type_error ∧ e = e') ∨
    (∃ env1 env2, e = Match env1 ∧ e' = Match env2 ∧ nv_rel N env1 env2) := by
  cases e <;> cases e' <;> simp [match_rel]

/- HOL4: (MAX i j + k < l) = (i + k < l /\ j + k < l) -/
theorem MAX_ADD_LESS (i j k l : Nat) : MAX i j + k < l ↔ i + k < l ∧ j + k < l := by
  unfold MAX; split <;> omega

/- HOL4: (l < MAX i j + k) = (l < i + k \/ l < j + k) -/
theorem LESS_MAX_ADD (l i j k : Nat) : l < MAX i j + k ↔ l < i + k ∨ l < j + k := by
  unfold MAX; split <;> omega

/- HOL4: (MAX i j + k <= l) = (i + k <= l /\ j + k <= l) -/
theorem MAX_ADD_LE (i j k l : Nat) : MAX i j + k ≤ l ↔ i + k ≤ l ∧ j + k ≤ l := by
  unfold MAX; split <;> omega

/- HOL4: env_rel i env1 env2 /\ j <= i ==>
  env_rel j env1 env2 -/
theorem env_rel_mono (i j : Nat) (env1 env2 : environment v) :
    env_rel i env1 env2 ∧ j ≤ i → env_rel j env1 env2 := by
  rintro ⟨⟨f,g⟩,e⟩
  exact ⟨fun x h => f x (Nat.lt_of_lt_of_le h e),fun x y z h => g x y z (Nat.lt_of_lt_of_le h e)⟩

/- HOL4: env_rel N env1 env2 /\ dec_name_to_num n < N ==>
  OPTREL v_rel (ALOOKUP env1.v n) (ALOOKUP env2.v n) -/
theorem env_rel_ALOOKUP (N : Nat) (env1 env2 : environment v) (n : varN) :
    env_rel N env1 env2 ∧ dec_name_to_num n < N →
    OPTREL v_rel (ALOOKUP env1.v n) (ALOOKUP env2.v n) := by
  rintro ⟨⟨f,g⟩,e⟩
  have h := f n e
  cases a : ALOOKUP env1.v n <;> cases b : ALOOKUP env2.v n <;> simp [a,b,OPTREL] at h ⊢
  exact g _ _ _ e a b

/- HOL4: (!x. MEM x xs ==> FST (f x) = FST x) ==>
  ALOOKUP (MAP f xs) x = OPTION_MAP (\y. SND (f (x, y))) (ALOOKUP xs x) -/
theorem ALOOKUP_MAP_3 {α β γ : Type} (f : α × β → α × γ) (xs : List (α × β)) (x : α) :
    (∀ x, MEM x xs → (f x).1 = x.1) →
    ALOOKUP (MAP f xs) x = OPTION_MAP (fun y => (f (x, y)).2) (ALOOKUP xs x) := by
  induction xs with
  | nil => intro; rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    intro h
    have e := h (a,b) List.mem_cons_self
    have t := ih fun z m => h z (List.mem_cons_of_mem _ m)
    simp only [MAP,List.map_cons] at *
    rw [← Prod.eta (f (a,b)), ALOOKUP,ALOOKUP,e]
    by_cases p : a = x
    · subst a; simp [OPTION_MAP]
    · simp [p,t]

/- HOL4: (!x. MEM x xs ==> FST (f x) = FST (g x) /\
    (P (FST (g x)) ==> R (SND (f x)) (SND (g x)))) ==>
  ALOOKUP_rel P R (MAP f xs) (MAP g xs) -/
theorem ALOOKUP_rel_MAP_same {α β γ δ : Type} (P : β → Prop) (R : γ → δ → Prop) (f : α → β × γ)
    (g : α → β × δ) (xs : List α) :
    (∀ x, MEM x xs → (f x).1 = (g x).1 ∧ (P (g x).1 → R (f x).2 (g x).2)) →
    ALOOKUP_rel P R (MAP f xs) (MAP g xs) := by
  intro h
  apply ALOOKUP_rel_eq_fst
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨e,g⟩ := h x List.mem_cons_self
    exact ⟨⟨e,by rw [e]; exact g⟩,ih fun y m => h y (List.mem_cons_of_mem _ m)⟩

/- HOL4: do_opapp vs1 = SOME (env1, exp) /\ LIST_REL v_rel vs1 vs2
  ==>
  ?i sg exp' env2 cfg. compile_exp cfg exp = (i, sg, exp') /\
  env_rel (i + 1) env1 env2 /\ do_opapp vs2 = SOME (env2, exp') -/
theorem do_opapp_thm (vs1 vs2 : List v) (env1 : environment v) (e : exp) :
    do_opapp vs1 = some (env1, e) ∧ LIST_REL v_rel vs1 vs2 →
    ∃ i sg exp' env2 cfg, compile_exp cfg e = (i, sg, exp') ∧
      env_rel (i + 1) env1 env2 ∧ do_opapp vs2 = some (env2, exp') := by
  have fromNv (i : Nat) (a b : environment v) (h : nv_rel i a.v b.v) : env_rel i a b := by
    constructor
    · intro n l
      have g := h n l
      revert g
      cases ALOOKUP a.v n <;> cases ALOOKUP b.v n <;> simp [OPTREL]
    · intro n x y l e f
      have g := h n l
      rw [e,f] at g
      exact g
  have toNv {i : Nat} {a b : environment v} (h : env_rel i a b) : nv_rel i a.v b.v :=
    fun n l => env_rel_ALOOKUP _ _ _ _ ⟨h,l⟩
  rintro ⟨app,r⟩
  rcases vs1 with _|⟨f,_|⟨x,_|⟨u,us⟩⟩⟩ <;> try (simp [do_opapp] at app; done)
  rcases vs2 with _|⟨g,_|⟨y,_|⟨w,ws⟩⟩⟩ <;> simp [LIST_REL] at r
  obtain ⟨rf,rx⟩ := r
  cases rf with
  | basic b =>
    cases f <;> simp [simple_basic_val_rel,do_opapp] at b app
  | @closure N a m body b cfg h l =>
    rw [do_opapp] at app
    cases app
    refine ⟨_,_,_,⟨(m,y)::b.v⟩,cfg,rfl,?_,by rw [do_opapp]⟩
    apply env_rel_mono N
    exact ⟨fromNv _ _ _ (ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => rx,toNv h⟩),l⟩
  | @recclosure N a fs nm b cfg h l =>
    rw [do_opapp] at app
    split at app <;> try contradiction
    rename_i d
    split at app <;> try contradiction
    rename_i m body eq
    cases app
    let F := fun q : varN × varN × exp => (q.1,q.2.1,(compile_exp cfg q.2.2).2.2)
    have find : semanticPrimitives.find_recfun nm (MAP F fs) =
        some (m,(compile_exp cfg e).2.2) ∧ (compile_exp cfg e).1 < N := by
      clear d
      induction fs with
      | nil => simp [semanticPrimitives.find_recfun] at eq
      | cons q qs ih =>
        obtain ⟨n,k,u⟩ := q
        rw [semanticPrimitives.find_recfun] at eq
        simp only [MAP,List.map_cons,F,semanticPrimitives.find_recfun]
        split at eq
        · cases eq
          rw [if_pos ‹_›]
          exact ⟨rfl,l.1⟩
        · rw [if_neg ‹_›]
          exact ih l.2 eq
    have recEnv : nv_rel N (build_rec_env fs a a.v) (build_rec_env (MAP F fs) b b.v) := by
      have aux (gs : List (varN × varN × exp)) : nv_rel N
          (FOLDR (fun q zs => (q.1,Recclosure a fs q.1)::zs) a.v gs)
          (FOLDR (fun q zs => (q.1,Recclosure b (MAP F fs) q.1)::zs) b.v (MAP F gs)) := by
        induction gs with
        | nil => exact toNv h
        | cons q gs ih =>
          exact ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => .recclosure h l,ih⟩
      exact aux fs
    refine ⟨_,_,_,⟨(m,y)::build_rec_env (MAP F fs) b b.v⟩,cfg,rfl,?_,?_⟩
    · apply env_rel_mono N
      exact ⟨fromNv _ _ _ (ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => rx,recEnv⟩),find.2⟩
    · change do_opapp [Recclosure b (MAP F fs) nm,y] = _
      have ad : ALL_DISTINCT (MAP Prod.fst (MAP F fs)) := by
        simpa [MAP,List.map_map,F,Function.comp_def] using d
      rw [do_opapp,if_pos ad,find.1]

/- HOL4: do_opapp (REVERSE vs1) = SOME (env1, exp) /\ LIST_REL v_rel vs1 vs2
  ==>
  ?i sg exp' env2 cfg.
  compile_exp cfg exp = (i, sg, exp') /\
  env_rel (i + 1) env1 env2 /\
  do_opapp (REVERSE vs2) = SOME (env2, exp') -/
theorem do_opapp_thm_REVERSE (vs1 vs2 : List v) (env1 : environment v) (e : exp) :
    do_opapp (REVERSE vs1) = some (env1, e) ∧ LIST_REL v_rel vs1 vs2 →
    ∃ i sg exp' env2 cfg, compile_exp cfg e = (i, sg, exp') ∧
      env_rel (i + 1) env1 env2 ∧ do_opapp (REVERSE vs2) = some (env2, exp') := by
  exact fun h => do_opapp_thm _ _ _ _ ⟨h.1,relRev h.2⟩

/- HOL4: (! ^s p v vs r s1 v1 vs1.
    pmatch s p v vs = r /\
    r <> Match_type_error /\
    state_rel cfg s s1 /\
    v_rel v v1 /\
    nv_rel N vs vs1
    ==> ?r1. pmatch s1 p v1 vs1 = r1 /\ match_rel N r r1) /\
  (! ^s ps v vs r s1 v1 vs1.
    pmatch_list s ps v vs = r /\
    r <> Match_type_error /\
    state_rel cfg s s1 ∧
    LIST_REL v_rel v v1 /\
    nv_rel N vs vs1
    ==> ?r1. pmatch_list s1 ps v1 vs1 = r1 /\ match_rel N r r1) -/
theorem pmatch_thm {κ φ : Type} (cfg : config) (N : Nat) :
    (∀ (s : state κ φ) p v vs r (s1 : state κ φ) v1 vs1,
      pmatch s p v vs = r ∧ r ≠ Match_type_error ∧ state_rel cfg s s1 ∧ v_rel v v1 ∧
      nv_rel N vs vs1 →
      ∃ r1, pmatch s1 p v1 vs1 = r1 ∧ match_rel N r r1) ∧
    (∀ (s : state κ φ) ps v vs r (s1 : state κ φ) v1 vs1,
      pmatch_list s ps v vs = r ∧ r ≠ Match_type_error ∧ state_rel cfg s s1 ∧
      LIST_REL v_rel v v1 ∧ nv_rel N vs vs1 →
      ∃ r1, pmatch_list s1 ps v1 vs1 = r1 ∧ match_rel N r r1) := by
  let ok := fun (a b : match_result (List (varN × v))) =>
    a ≠ Match_type_error → match_rel N a b
  let one := fun (s t : state κ φ) p => ∀ x y a b, v_rel x y → nv_rel N a b →
    ok (pmatch s p x a) (pmatch t p y b)
  have many (s t : state κ φ) (ps : List pat) (f : ∀ p ∈ ps, one s t p) (xs ys a b)
      (r : LIST_REL v_rel xs ys) (k : nv_rel N a b) :
      ok (pmatch_list s ps xs a) (pmatch_list t ps ys b) := by
    induction ps generalizing xs ys a b with
    | nil =>
      cases xs <;> cases ys <;> simp_all [LIST_REL,pmatch_list,ok,match_rel]
    | cons p ps ih =>
      cases xs with
      | nil => simp [pmatch_list,ok]
      | cons x xs =>
        cases ys with
        | nil => simp [LIST_REL] at r
        | cons y ys =>
          have tail := ih (fun q m => f q (List.mem_cons_of_mem _ m)) xs ys
          have head := f p List.mem_cons_self x y a b r.1 k
          unfold ok at head ⊢
          rw [pmatch_list,pmatch_list]
          cases ha : pmatch s p x a <;> rw [ha] at head <;>
            cases hb : pmatch t p y b <;> rw [hb] at head <;>
            simp [match_rel] at head ⊢
          · have g := tail a b r.2 k
            unfold ok at g
            cases u : pmatch_list s ps xs a <;> rw [u] at g <;>
              cases w : pmatch_list t ps ys b <;> rw [w] at g <;> simp_all [match_rel]
          · exact tail _ _ r.2 head
  have go (s t : state κ φ) (st : state_rel cfg s t) (z : pat) : one s t z := by
    apply (_root_.measure sizeOf).wf.induction z
    intro p ih x y a b r k
    unfold ok
    cases p with
    | Pany => rw [pmatch,pmatch]; exact fun _ => k
    | Pvar m =>
      rw [pmatch,pmatch]
      exact fun _ => ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => r,k⟩
    | Pas p m =>
      rw [pmatch,pmatch]
      exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ _ _ r
        (ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => r,k⟩)
    | Plit l =>
      cases x <;> try (simp [pmatch]; done)
      cases r with
      | basic e =>
        simp only [simple_basic_val_rel] at e
        subst y
        rw [pmatch,pmatch]
        repeat' split
        all_goals simp [match_rel,k]
    | Pcon c ps =>
      cases x <;> try (simp [pmatch]; done)
      rename_i d xs
      cases r with
      | basic e l g =>
        obtain ⟨ys,rfl⟩ := e
        change LENGTH xs = LENGTH ys at l
        rw [pmatch,pmatch,← l]
        split
        · simp
        split
        · exact many s t ps (fun q m => ih q (by change sizeOf _ < sizeOf _; hol_decr))
            _ _ _ _ ((relIdx _ xs ys).mpr ⟨l,g⟩) k
        · simp [match_rel]
    | Pref p =>
      cases x <;> try (simp [pmatch]; done)
      rename_i br n
      cases r with
      | basic e =>
        simp only [simple_basic_val_rel] at e
        subst y
        rw [pmatch,pmatch]
        cases u : semanticPrimitives.store_lookup n s.refs with
        | none => simp
        | some w =>
          cases w <;> try (simp; done)
          obtain ⟨w,h,rw'⟩ := semanticPrimitivesProps.LIST_REL_sv_rel_store_lookup v_rel _ _ _ _ ⟨st.2.1,u⟩
          cases w <;> simp [sv_rel] at rw'
          rw [h]
          exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ _ _ rw' k
  constructor
  · rintro s p x a _ t y b ⟨rfl,h,st,r,k⟩
    exact ⟨_,rfl,go s t st p x y a b r k h⟩
  · rintro s ps xs a _ t ys b ⟨rfl,h,st,r,k⟩
    exact ⟨_,rfl,many s t ps (fun p _ => go s t st p) xs ys a b r k h⟩

/- HOL4: simple_basic_val_rel x y ==> ~ isClosure x /\ ~ isClosure y -/
theorem simple_val_rel_step_isClosure (x y : v) :
    simple_basic_val_rel x y → ¬ isClosure x ∧ ¬ isClosure y := by
  cases x <;> cases y <;> simp [simple_basic_val_rel,isClosure]

/- HOL4: simple_val_rel v_rel -/
theorem simple_val_rel : flatProps.simple_val_rel v_rel := by
  constructor
  · intro x y h
    cases h with
    | basic b =>
      obtain ⟨a,c⟩ := simple_val_rel_step_isClosure _ _ b
      simp [a,c]
    | _ => simp [isClosure]
  · intro x y h
    constructor
    · intro r
      cases r with
      | basic b l g => exact ⟨b,(relIdx _ _ _).mpr ⟨l,g⟩⟩
      | _ => simp [isClosure] at h
    · rintro ⟨b,r⟩
      obtain ⟨l,g⟩ := (relIdx _ _ _).mp r
      exact .basic b l g

/- HOL4: simple_state_rel v_rel (state_rel cfg) -/
theorem simple_state_rel {κ φ : Type} (cfg : config) :
    flatProps.simple_state_rel v_rel (state_rel (κ := κ) (φ := φ) cfg) := by
  exact ⟨fun _ _ h => h.2.1, fun _ _ _ _ h => ⟨h.1.1,h.2,h.1.2.2⟩,
    fun _ _ h => h.2.2.2.1, fun _ _ _ _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2,h.1.2.2.2.2⟩,
    fun _ _ h => h.2.2.1.symm, fun _ _ _ _ h => ⟨h.1.1,h.1.2.1,h.2.symm,h.1.2.2.2⟩,
    fun _ _ h => h.2.2.2.2.2.symm,
    fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,rfl⟩⟩

/- HOL4: ∀s1 vs1 t1 r1 s2 vs2.
    do_app s1 op vs1 = SOME (t1,r1) ⇒
    state_rel cfg s1 s2 ∧ LIST_REL v_rel vs1 vs2 ⇒
    ∃t2 r2. result_rel v_rel v_rel r1 r2 ∧ state_rel cfg t1 t2 ∧ do_app s2 op vs2 = SOME (t2,r2) -/
theorem do_app_thm {κ φ : Type} (cfg : config) (op : flatLang.op) :
    ∀ (s1 : state κ φ) vs1 t1 r1 (s2 : state κ φ) vs2,
      do_app s1 op vs1 = some (t1, r1) →
      state_rel cfg s1 s2 ∧ LIST_REL v_rel vs1 vs2 →
      ∃ t2 r2, semanticPrimitivesProps.result_rel v_rel v_rel r1 r2 ∧ state_rel cfg t1 t2 ∧
        do_app s2 op vs2 = some (t2, r2) := by
  exact simple_do_app_thm v_rel (state_rel cfg) op ⟨simple_val_rel,simple_state_rel cfg⟩

/- HOL4: do_app s1 op (REVERSE vs1) = SOME (t1, r1) /\
  state_rel cfg s1 s2 /\ LIST_REL v_rel vs1 vs2
  ==>
  ?t2 r2. result_rel v_rel v_rel r1 r2 /\
  state_rel cfg t1 t2 /\ do_app s2 op (REVERSE vs2) = SOME (t2, r2) -/
theorem do_app_thm_REVERSE {κ φ : Type} (cfg : config) (op : flatLang.op) (s1 s2 t1 : state κ φ)
    (vs1 vs2 : List v) (r1 : semanticPrimitives.result v v) :
    do_app s1 op (REVERSE vs1) = some (t1, r1) ∧ state_rel cfg s1 s2 ∧ LIST_REL v_rel vs1 vs2 →
    ∃ t2 r2, semanticPrimitivesProps.result_rel v_rel v_rel r1 r2 ∧ state_rel cfg t1 t2 ∧
      do_app s2 op (REVERSE vs2) = some (t2, r2) := by
  exact fun h => do_app_thm cfg op _ _ _ _ _ _ h.1 ⟨h.2.1,relRev h.2.2⟩

/- HOL4: do_if b x y = SOME e /\ v_rel b b' ==>
  ((b' = Boolv T) = (b = Boolv T)) /\ ((b' = Boolv F) = (b = Boolv F)) -/
theorem do_if_helper {α : Type} (b b' : v) (x y e : α) :
    do_if b x y = some e ∧ v_rel b b' →
    (b' = Boolv True ↔ b = Boolv True) ∧ (b' = Boolv False ↔ b = Boolv False) := by
  intro h
  exact ⟨iff_of_eq (Aux.M4PartA.bool_eq simple_val_rel h.2 True).symm,
    iff_of_eq (Aux.M4PartA.bool_eq simple_val_rel h.2 False).symm⟩

/- HOL4: (MAX_LIST xs < N) = (0 < N /\ EVERY (\x. x < N) xs) -/
theorem MAX_LIST_LESS_EVERY (xs : List Nat) (N : Nat) :
    MAX_LIST xs < N ↔ 0 < N ∧ EVERY (fun x => x < N) xs := by
  induction xs with
  | nil => simp [MAX_LIST,EVERY]
  | cons a xs ih =>
    rw [MAX_LIST,EVERY,← Nat.add_zero (MAX _ _),MAX_ADD_LESS]
    simp [ih,and_left_comm]

/- HOL4: (max_dec_name ns < N) = (0 < N /\ EVERY (\n. dec_name_to_num n < N) ns) -/
theorem max_dec_name_LESS_EVERY (ns : List mlstring.mlstring) (N : Nat) :
    max_dec_name ns < N ↔ 0 < N ∧ EVERY (fun n => dec_name_to_num n < N) ns := by
  induction ns with
  | nil => simp [max_dec_name,EVERY]
  | cons a xs ih =>
    rw [max_dec_name,EVERY,← Nat.add_zero (MAX _ _),MAX_ADD_LESS]
    simp [ih,and_left_comm]

/- HOL4: encode_val (Litv l) = Litv l /\
  encode_val (Conv stmp xs) = Term
    (case stmp of NONE => NONE | SOME (i, ty) => SOME (encode_ctor_tag i ty))
    (MAP encode_val xs) /\
  encode_val (Loc _ n) = RefPtr n /\
  encode_val others = Other -/
def encode_val : v → pattern_semantics.term
  | Litv l => .Litv l
  | Conv stmp xs =>
      .Term
        (match stmp with
          | none => none
          | some (i, ty) => some (encode_ctor_tag i ty))
        (xs.map fun x => encode_val x)
  | Loc _ n => .RefPtr n
  | _ => .Other
termination_by x => sizeOf x
decreasing_by hol_decr

/- HOL4: do_app s (Src Equality) [Litv l1; Litv l2] =
    if lit_same_type l1 l2 then SOME (s, Rval (Boolv (l1 = l2))) else NONE -/
theorem do_app_Equality_Litv {κ φ : Type} (s : state κ φ) (l1 l2 : ast.lit) :
    do_app s (.Src .Equality) [Litv l1, Litv l2] =
    if semanticPrimitives.lit_same_type l1 l2 then some (s, Rval (Boolv (l1 = l2))) else none := by
  have h := semanticPrimitives.compare_lit_eq l1 l2
  rw [appEqRule,do_cmp]
  cases e : semanticPrimitives.compare_lit l1 l2 <;> rw [e] at h <;>
    (try split) <;> simp_all
  split at h <;> simp_all

/- HOL4: dt_test test enc_v = SOME b /\
  pure_eval_to s env x v /\
  enc_v = encode_val v
  ==>
  pure_eval_to s env (decode_test tr test x) (Boolv b) -/
theorem decode_test_simulation {κ φ : Type} (test : pattern_semantics.dTest)
    (enc_v : pattern_semantics.term) (b : Prop) (s : state κ φ) (env : environment v) (x : exp) (v : v)
    (tr : backend_common.tra) :
    pattern_semantics.dt_test test enc_v = some b ∧ pure_eval_to s env x v ∧ enc_v = encode_val v →
    pure_eval_to s env (decode_test tr test x) (Boolv b) := by
  rintro ⟨h,k,rfl⟩
  unfold pure_eval_to at *
  cases test with
  | LitEq l =>
    cases v <;> rw [encode_val.eq_def] at h <;> simp [pattern_semantics.dt_test] at h
    rename_i l'
    rw [← propext h.2]
    exact evEq _ _ _ _ _ _ _ _ k (by rw [evaluate])
      (by rw [do_app_Equality_Litv,if_pos (semanticPrimitivesProps.lit_same_type_sym _ _ h.1),eq_comm (a := l')])
  | TagLenEq n l =>
    cases v <;> simp [encode_val,pattern_semantics.dt_test] at h
    rename_i c xs
    rcases c with _|⟨i,ty⟩ <;> simp [encode_val,pattern_semantics.dt_test,LENGTH] at h
    rw [← propext h]
    simp [decode_test,flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,REVERSE,k,
      appTag,evaluate.list_result,LENGTH,eq_comm]

/- HOL4: !xs n. app_pos refs (Pos n pos) (Term c xs) = SOME y ==>
  n < LENGTH xs /\ app_pos refs pos (EL n xs) = SOME y -/
theorem app_pos_Term_IMP (refs : fmap Nat pattern_semantics.term) (pos : pattern_common.position)
    (c : Option pattern_semantics.tag) (y : pattern_semantics.term) :
    ∀ xs n, pattern_semantics.app_pos refs (.Pos n pos) (.Term c xs) = some y →
      n < LENGTH xs ∧ pattern_semantics.app_pos refs pos (EL n xs) = some y := by
  intro xs
  induction xs with
  | nil => intro n; cases n <;> simp [pattern_semantics.app_pos]
  | cons a xs ih =>
    intro n
    cases n with
    | zero =>
      rw [pattern_semantics.app_pos]
      exact fun h => ⟨Nat.zero_lt_succ _,h⟩
    | succ n =>
      rw [pattern_semantics.app_pos]
      intro h
      exact ⟨Nat.succ_lt_succ (ih n h).1,(ih n h).2⟩

/- HOL4: encode_refs s = FUN_FMAP (\i. encode_val (case EL i s.refs of Refv v => v))
    (count (LENGTH s.refs) ∩ {i | ?v. EL i s.refs = Refv v})

The missing cases of the inner `case` are `ARB`, as in HOL4; the domain of the map excludes them. -/
def encode_refs {κ φ : Type} (s : state κ φ) : fmap Nat pattern_semantics.term :=
  FUN_FMAP (fun i => encode_val (match EL i s.refs with | .Refv v => v | _ => ARB))
    (INTER (count (LENGTH s.refs)) (fun i => ∃ v, EL i s.refs = store_v.Refv v))

/- HOL4: FLOOKUP (encode_refs s) n = if n < LENGTH s.refs
  then (case EL n s.refs of Refv v => SOME (encode_val v) | _ => NONE)
  else NONE -/
theorem FLOOKUP_encode_refs {κ φ : Type} (s : state κ φ) (n : Nat) :
    FLOOKUP (encode_refs s) n =
    if n < LENGTH s.refs then
      (match EL n s.refs with
        | .Refv v => some (encode_val v)
        | _ => none)
    else none := by
  have fin (P : set Nat) (k : Nat) : FINITE (INTER (count k) P) := by
    induction k with
    | zero =>
      rw [show INTER (count 0) P = EMPTY by funext i; simp [INTER,count,EMPTY]]
      exact .empty
    | succ k ih =>
      by_cases e : P k
      · have eq : INTER (count (k+1)) P = INSERT k (INTER (count k) P) := by
          funext i
          by_cases g : i = k
          · subst i; simp [INTER,count,INSERT,e]
          · simp [INTER,count,INSERT,g,show i < k+1 ↔ i < k by omega]
        rw [eq]; exact .insert _ _ ih
      · have eq : INTER (count (k+1)) P = INTER (count k) P := by
          funext i
          by_cases g : i = k
          · subst i; simp [INTER,e]
          · simp [INTER,count,show i < k+1 ↔ i < k by omega]
        rw [eq]; exact ih
  unfold encode_refs FUN_FMAP
  rw [dif_pos (fin _ _)]
  simp only [FLOOKUP,INTER,count]
  cases EL n s.refs <;> simp

/- HOL4: !pos exp x. app_pos (encode_refs s) pos (encode_val x) = SOME enc_y /\
  pure_eval_to s env exp x
  ==>
  ?y. enc_y = encode_val y /\
  pure_eval_to s env (decode_pos tr exp pos) y -/
theorem decode_pos_simulation {κ φ : Type} (s : state κ φ) (enc_y : pattern_semantics.term)
    (env : environment v) (tr : backend_common.tra) :
    ∀ pos e x, pattern_semantics.app_pos (encode_refs s) pos (encode_val x) = some enc_y ∧
      pure_eval_to s env e x →
      ∃ y, enc_y = encode_val y ∧ pure_eval_to s env (decode_pos tr e pos) y := by
  intro pos
  induction pos with
  | EmptyPos =>
    rintro e x ⟨h,k⟩
    rw [pattern_semantics.app_pos] at h
    exact ⟨x,(Option.some.inj h).symm,k⟩
  | Pos n pos ih =>
    rintro e x ⟨h,k⟩
    rw [decode_pos]
    cases x with
    | Conv c xs =>
      rw [encode_val.eq_def] at h
      dsimp only at h
      obtain ⟨l,r⟩ := app_pos_Term_IMP _ _ _ _ _ _ h
      have g : n < xs.length := by simpa [LENGTH] using l
      rw [Aux.EL_eq _ _ l,List.getElem_map] at r
      exact ih _ _ ⟨r,evEl _ _ _ _ _ _ _ k (by simp [appElCon,g,LENGTH,Aux.EL_eq n xs g])⟩
    | Loc b i =>
      cases n with
      | succ => simp [encode_val,pattern_semantics.app_pos] at h
      | zero =>
        rw [encode_val,pattern_semantics.app_pos,FLOOKUP_encode_refs] at h
        by_cases a : i < LENGTH s.refs
        · rw [if_pos a] at h
          cases f : EL i s.refs <;> rw [f] at h <;> simp only [reduceCtorEq] at h
          exact ih _ _ ⟨h,evEl _ _ _ _ _ _ _ k (by simp [appElLoc,semanticPrimitives.store_lookup,a,f])⟩
        · simp [a] at h
    | _ => cases n <;> simp [encode_val,pattern_semantics.app_pos] at h

/- HOL4: (∀b. Conv (SOME (bool_to_tag b,SOME bool_id)) [] = Boolv b) ∧
  ∀b. (if b then true_tag else false_tag) = bool_to_tag b -/
theorem fold_Boolv :
    (∀ b : Prop, Conv (some (backend_common.bool_to_tag b, some bool_id)) [] = Boolv b) ∧
    (∀ b : Prop, (if b then backend_common.true_tag else backend_common.false_tag) =
      backend_common.bool_to_tag b) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/- HOL4: do_cmp (Boolv x) (Boolv y) = Cmp_val (if x = y then 0 else if x then 1 else -1) -/
theorem do_cmp_Boolv (x y : Prop) :
    do_cmp (Boolv x) (Boolv y) = .Cmp_val (if x = y then 0 else if x then 1 else -1) := by
  by_cases hx : x <;> by_cases hy : y <;>
    simp [hx,hy,Boolv,do_cmp,do_cmp_list,ctor_same_type,backend_common.true_tag,
      backend_common.false_tag,semanticPrimitives.compare_int,NULL]

/- HOL4: do_if (Boolv x) y z = SOME (if x then y else z) -/
theorem do_if_Boolv {α : Type} (x : Prop) (y z : α) :
    do_if (Boolv x) y z = some (if x then y else z) := by
  by_cases h : x <;> simp [do_if, Boolv,h,backend_common.true_tag,backend_common.false_tag]

/- HOL4: evaluate env s [Bool t b] = (s, Rval [Boolv b]) -/
theorem evaluate_Bool {κ φ : Type} (env : environment v) (s : state κ φ) (t : backend_common.tra)
    (b : Prop) : evaluate env s [flatLang.Bool t b] = (s, Rval [Boolv b]) := by
  unfold flatLang.Bool
  rw [evaluate,show REVERSE ([] : List exp) = [] from rfl,evaluate]
  rfl

/- HOL4: SmartIf t e p q =
    if ?t. e = Bool t T then p else
    if ?t. e = Bool t F then q else
    If t e p q -/
theorem SmartIf_thm (t : backend_common.tra) (e p q : exp) :
    SmartIf t e p q =
    if ∃ t, e = flatLang.Bool t True then p else
    if ∃ t, e = flatLang.Bool t False then q else
    .If t e p q := by
  unfold SmartIf flatLang.Bool
  simp only [backend_common.bool_to_tag,if_true, if_false]
  split
  · simp only [exp.Con.injEq, Option.some.injEq, Prod.mk.injEq, exists_eq', and_true]
    (repeat' split) <;> simp_all [backend_common.true_tag,backend_common.false_tag]
  · rename_i h
    rw [if_neg,if_neg] <;> rintro ⟨_,rfl⟩ <;> exact h _ _ _ rfl

/- HOL4: evaluate env s [SmartIf t x y z] = evaluate env s [If t x y z] -/
theorem evaluate_SmartIf {κ φ : Type} (env : environment v) (s : state κ φ) (t : backend_common.tra)
    (x y z : exp) : evaluate env s [SmartIf t x y z] = evaluate env s [.If t x y z] := by
  rw [SmartIf_thm]
  split
  · rename_i h
    obtain ⟨tr,rfl⟩ := h
    conv => rhs; rw [evaluate,evaluate_Bool]
    simp [fix_clock,HD]
    split <;> simp_all [do_if_Boolv]
  · split
    · rename_i h
      obtain ⟨tr,rfl⟩ := h
      conv => rhs; rw [evaluate,evaluate_Bool]
      simp [fix_clock,HD]
      split <;> simp_all [do_if_Boolv]
    · rfl

/- HOL4: !b. dt_eval_guard (encode_refs s) (encode_val y) gd = SOME b /\
  pure_eval_to s env x y
  ==>
  pure_eval_to s env (decode_guard tr x gd) (Boolv b) -/
theorem decode_guard_simulation {κ φ : Type} (s : state κ φ) (y : v) (gd : pattern_semantics.dGuard)
    (env : environment v) (x : exp) (tr : backend_common.tra) :
    ∀ b, pattern_semantics.dt_eval_guard (encode_refs s) (encode_val y) gd = some b ∧
      pure_eval_to s env x y →
      pure_eval_to s env (decode_guard tr x gd) (Boolv b) := by
  induction gd with
  | True =>
    rintro b ⟨h,_⟩
    cases h
    exact evaluate_Bool _ _ _ _
  | PosTest pos d =>
    rintro b ⟨h,k⟩
    rw [pattern_semantics.dt_eval_guard] at h
    split at h <;> try contradiction
    rename_i z e
    obtain ⟨v,rfl,f⟩ := decode_pos_simulation _ _ _ tr _ _ _ ⟨e,k⟩
    exact decode_test_simulation _ _ _ _ _ _ _ _ ⟨h,f,rfl⟩
  | Not gd ih =>
    rintro b ⟨h,k⟩
    rw [pattern_semantics.dt_eval_guard] at h
    split at h <;> try contradiction
    rename_i a e
    cases h
    exact evEq _ _ _ _ _ _ _ _ (ih _ ⟨e,k⟩) (evaluate_Bool _ _ _ _)
      (by rw [appEqRule,do_cmp_Boolv]; by_cases ha : a <;> simp [ha])
  | Conj a b ia ib | Disj a b ia ib =>
    rintro c ⟨h,k⟩
    rw [pattern_semantics.dt_eval_guard] at h
    split at h <;> try contradiction
    rename_i p e
    have g := ia _ ⟨e,k⟩
    unfold pure_eval_to at g ⊢
    rw [decode_guard,evaluate_SmartIf,evIf _ _ _ _ _ _ _ g (do_if_Boolv ..)]
    by_cases hp : p <;> simp [hp] at h ⊢
    all_goals first | exact ib _ ⟨h,k⟩ | (simp [evaluate_Bool,h])

/- HOL4: !gd x. dt_eval_guard r v gd = SOME x ==>
  dt_eval_guard r v (simp_guard gd) = SOME x -/
theorem simp_guard_thm (r : fmap Nat pattern_semantics.term) (v : pattern_semantics.term) :
    ∀ gd x, pattern_semantics.dt_eval_guard r v gd = some x →
      pattern_semantics.dt_eval_guard r v (simp_guard gd) = some x := by
  intro gd
  induction gd with
  | True | PosTest => exact fun _ => id
  | Not a ih =>
    intro x h
    rw [pattern_semantics.dt_eval_guard] at h
    split at h <;> try contradiction
    rename_i p e
    have k := ih _ e
    cases h
    rw [simp_guard]
    generalize simp_guard a = g at k ⊢
    match g with
    | .Not .True => simp [pattern_semantics.dt_eval_guard] at k ⊢; exact k
    | .Not b =>
      rw [pattern_semantics.dt_eval_guard] at k
      split at k <;> try contradiction
      rename_i q eq
      cases k
      cases b <;> simp [pattern_semantics.dt_eval_guard] at eq ⊢ <;> exact eq
    | .True | .Conj .. | .Disj .. | .PosTest .. =>
      rw [pattern_semantics.dt_eval_guard,k]
  | Conj a b ia ib | Disj a b ia ib =>
    intro x h
    rw [pattern_semantics.dt_eval_guard] at h
    split at h <;> try contradiction
    rename_i p e
    have f := ia _ e
    rw [simp_guard]
    split at h
    all_goals
      try have g := ib _ h
      try cases h
      repeat' split
    all_goals
      try rw [pattern_semantics.dt_eval_guard]
    all_goals
      (try simp_all only [pattern_semantics.dt_eval_guard,Option.some.injEq,↓reduceIte,not_true_eq_false]) <;>
        grind [pattern_semantics.dt_eval_guard]

/- HOL4: pattern_semantics$dt_eval (encode_refs s) (encode_val y) dtree = SOME v /\
  pure_eval_to s env x y
  ==>
  evaluate env s [decode_dtree tr exps x default_x dtree] =
  evaluate env s [case v of MatchSuccess i => (case lookup i exps of
    SOME exp => exp | NONE => default_x) | _ => default_x] -/
theorem decode_dtree_simulation {κ φ : Type} (s : state κ φ) (y : v) (dtree : pattern_semantics.dTree)
    (v : pattern_common.matchResult) (env : environment flatSem.v) (x default_x : exp)
    (exps : spt exp) (tr : backend_common.tra) :
    pattern_semantics.dt_eval (encode_refs s) (encode_val y) dtree = some v ∧
    pure_eval_to s env x y →
    evaluate env s [decode_dtree tr exps x default_x dtree] =
    evaluate env s
      [match v with
        | .MatchSuccess i =>
          (match sptree.lookup i exps with
            | some e => e
            | none => default_x)
        | _ => default_x] := by
  rintro ⟨h,k⟩
  induction dtree with
  | Leaf n => cases h; rfl
  | Fail => cases h; rfl
  | TypeFail => contradiction
  | If gd a b ia ib =>
    rw [pattern_semantics.dt_eval] at h
    split at h <;> try contradiction
    rename_i p e
    have g := simp_guard_thm _ _ _ _ e
    have f := decode_guard_simulation s y _ env x tr p ⟨g,k⟩
    simp only [decode_dtree]
    split
    · rename_i eq
      rw [eq,pattern_semantics.dt_eval_guard] at g
      cases g; exact ia (by simpa using h)
    split
    · rename_i eq
      simp [eq,pattern_semantics.dt_eval_guard] at g
      exact ib (by simpa [g] using h)
    rw [evaluate_SmartIf,evIf _ _ _ _ _ _ _ f (do_if_Boolv ..)]
    split <;> split at h <;> first | contradiction | exact ia h | exact ib h

/- HOL4: pmatch_stamps_ok stamp stamp' (LENGTH ps) (LENGTH vs) ⇒
  pattern_semantics$pmatch refs (encode_pat (Pcon stamp ps))
    (encode_val (Conv stamp' vs)) =
  if OPTION_MAP FST stamp = OPTION_MAP FST stamp' ∧ LENGTH ps = LENGTH vs
  then pattern_semantics$pmatch_list refs (MAP encode_pat ps) (MAP encode_val vs)
  else PMatchFailure -/
theorem encode_ctor_pmatch (stamp : Option (ctor_id × type_group_id))
    (stamp' : Option (ctor_id × type_id)) (ps : List pat) (vs : List v)
    (refs : fmap Nat pattern_semantics.term) :
    pmatch_stamps_ok stamp stamp' (LENGTH ps) (LENGTH vs) →
    pattern_semantics.pmatch refs (encode_pat (.Pcon stamp ps)) (encode_val (Conv stamp' vs)) =
    if OPTION_MAP Prod.fst stamp = OPTION_MAP Prod.fst stamp' ∧ LENGTH ps = LENGTH vs then
      pattern_semantics.pmatch_list refs (MAP encode_pat ps) (MAP encode_val vs)
    else .PMatchFailure := by
  intro h
  cases h with
  | exn => simp [encode_pat,encode_val,pattern_semantics.pmatch,pattern_semantics.is_sibling,
      encode_ctor_tag_eq,OPTION_MAP,LENGTH,MAP]
  | tuple h =>
    simp [encode_pat,encode_val,pattern_semantics.pmatch,OPTION_MAP,h,MAP]
  | @ctor c d t u cs _ _ eq a b =>
    subst u
    have sib : MEM (encode_ctor_tag d (some t),LENGTH vs)
        (MAP (fun q => (encode_ctor_tag q.1 (some t),q.2)) cs) :=
      List.mem_map.mpr ⟨(d,LENGTH vs),b,rfl⟩
    simp only [encode_pat,encode_val,pattern_semantics.pmatch,pattern_semantics.is_sibling,
      OPTION_MAP,MAP,LENGTH,List.length_map,encode_ctor_tag_eq] at *
    simp [sib]

/- HOL4: (! ^s pat v pre_bindings res.
  flatSem$pmatch s pat v pre_bindings = res /\
  res <> Match_type_error
  ==>
  pattern_semantics$pmatch (encode_refs s) (encode_pat pat) (encode_val v) =
  (if res = No_match then PMatchFailure else PMatchSuccess)
  ) /\
  (! ^s ps vs pre_bindings res.
  flatSem$pmatch_list s ps vs pre_bindings = res /\
  res <> Match_type_error
  ==>
  pattern_semantics$pmatch_list (encode_refs s) (MAP encode_pat ps)
    (MAP encode_val vs) =
  (if res = No_match then PMatchFailure else PMatchSuccess)) -/
theorem encode_pat_match_simulation {κ φ : Type} :
    (∀ (s : state κ φ) pat v pre_bindings res,
      flatSem.pmatch s pat v pre_bindings = res ∧ res ≠ Match_type_error →
      pattern_semantics.pmatch (encode_refs s) (encode_pat pat) (encode_val v) =
      if res = No_match then .PMatchFailure else .PMatchSuccess) ∧
    (∀ (s : state κ φ) ps vs pre_bindings res,
      flatSem.pmatch_list s ps vs pre_bindings = res ∧ res ≠ Match_type_error →
      pattern_semantics.pmatch_list (encode_refs s) (MAP encode_pat ps) (MAP encode_val vs) =
      if res = No_match then .PMatchFailure else .PMatchSuccess) := by
  let one := fun (s : state κ φ) (p : pat) => ∀ x bs,
    pmatch s p x bs ≠ Match_type_error →
    pattern_semantics.pmatch (encode_refs s) (encode_pat p) (encode_val x) =
    if pmatch s p x bs = No_match then .PMatchFailure else .PMatchSuccess
  have many (s : state κ φ) (ps : List pat) (f : ∀ p ∈ ps, one s p) (xs : List v) (bs) :
      pmatch_list s ps xs bs ≠ Match_type_error →
      pattern_semantics.pmatch_list (encode_refs s) (MAP encode_pat ps) (MAP encode_val xs) =
      if pmatch_list s ps xs bs = No_match then .PMatchFailure else .PMatchSuccess := by
    induction ps generalizing xs bs with
    | nil => cases xs <;> simp [pmatch_list,MAP,pattern_semantics.pmatch_list]
    | cons p ps ih =>
      cases xs with
      | nil => simp [pmatch_list]
      | cons x xs =>
        intro h
        have tail := ih (fun q m => f q (List.mem_cons_of_mem _ m)) xs
        rw [pmatch_list] at h ⊢
        cases e : pmatch s p x bs <;> rw [e] at h <;> try contradiction
        all_goals
          have head := f p List.mem_cons_self x bs (by rw [e]; simp)
          simp only [e,reduceCtorEq,if_true,if_false] at head
          simp only [MAP,List.map_cons,pattern_semantics.pmatch_list,head]
        · cases k : pmatch_list s ps xs bs <;> rw [k] at h <;> try contradiction
          all_goals
            have g := tail bs (by rw [k]; simp)
            simp [MAP,k] at g
            simp [g]
        · exact tail _ h
  have go (s : state κ φ) : ∀ p, one s p := by
    intro z
    apply (_root_.measure sizeOf).wf.induction z
    intro p ih x bs h
    cases p with
    | Pany | Pvar =>
      simp [encode_pat,pattern_semantics.pmatch,pmatch]
    | Pas p n =>
      rw [encode_pat]
      rw [pmatch] at h ⊢
      exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ h
    | Plit l =>
      cases x <;> simp [pmatch] at h
      rename_i l'
      by_cases e : l = l'
      · subst l'
        simp [encode_pat,encode_val,pmatch,pattern_semantics.pmatch,
          semanticPrimitivesProps.lit_same_type_refl]
      · have k : semanticPrimitives.lit_same_type l l' := by simpa [e] using h
        simp [encode_pat,encode_val,pmatch,pattern_semantics.pmatch,k,e]
    | Pcon c ps =>
      cases x <;> try (simp [pmatch] at h; done)
      rename_i d xs
      rw [pmatch] at h ⊢
      split at h <;> try contradiction
      rename_i g
      rw [encode_ctor_pmatch _ _ _ _ _ (not_not.mp g), if_neg g]
      split
      · split at h <;> try contradiction
        exact many _ _ (fun q m => ih q (by change sizeOf _ < sizeOf _; hol_decr)) _ _ h
      · simp
    | Pref p =>
      cases x <;> try (simp [pmatch] at h; done)
      rename_i b i
      rw [pmatch] at h ⊢
      split at h <;> try contradiction
      rename_i u e
      rw [encode_pat,encode_val,pattern_semantics.pmatch,FLOOKUP_encode_refs]
      unfold semanticPrimitives.store_lookup at e
      split at e <;> try contradiction
      rw [if_pos ‹_›,Option.some.inj e]
      exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ h
  exact ⟨by rintro s p x bs _ ⟨rfl,h⟩; exact go s p x bs h,
    by rintro s ps xs bs _ ⟨rfl,h⟩; exact many s ps (fun p _ => go s p) xs bs h⟩

/- HOL4: !pats j_offs.
  pmatch_rows pats s v <> Match_type_error
  ==>
  case (pattern_semantics$match (encode_refs s)
    (MAPi (λj (p,_). (encode_pat p, j + j_offs)) pats)
        (encode_val v))
    of NONE => F
    | SOME (MatchSuccess n) => ?i env. n = i + j_offs /\ i < LENGTH pats /\
        pmatch s (FST (EL i pats)) v [] = Match env /\
        pmatch_rows pats s v = Match (env, EL i pats)
    | _ => pmatch_rows pats s v = No_match -/
theorem pmatch_rows_encode {κ φ α : Type} [Nonempty α] (s : state κ φ) (v : v) :
    ∀ (pats : List (pat × α)) (j_offs : Nat),
      pmatch_rows pats s v ≠ Match_type_error →
      match pattern_semantics.«match» (encode_refs s)
          (MAPi (fun j q => (encode_pat q.1, j + j_offs)) pats) (encode_val v) with
      | none => False
      | some (.MatchSuccess n) =>
        ∃ i env, n = i + j_offs ∧ i < LENGTH pats ∧
          pmatch s (EL i pats).1 v [] = Match env ∧
          pmatch_rows pats s v = Match (env, EL i pats)
      | _ => pmatch_rows pats s v = No_match := by
  intro pats
  induction pats with
  | nil => intro j; simp [MAPi,pattern_semantics.«match»,pmatch_rows]
  | cons q ps ih =>
    obtain ⟨p,x⟩ := q
    intro j h
    rw [pmatch_rows] at h ⊢
    rw [MAPi,pattern_semantics.«match»]
    simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 j]
    cases e : pmatch s p v [] <;> rw [e] at h <;> try contradiction
    all_goals
      have eh := encode_pat_match_simulation.1 s p v [] _ ⟨e,by simp⟩
      simp only [reduceCtorEq,if_true,if_false,eh] at eh ⊢
    · have g := ih (j+1) h
      generalize pattern_semantics.«match» _ _ _ = res at g ⊢
      rcases res with _|(_|_) <;> simp only at g ⊢
      all_goals first
        | exact g
        | (obtain ⟨i,bs,a,b,c,d⟩ := g
           exact ⟨i+1,bs,by omega,Nat.succ_lt_succ b,c,d⟩)
    · rename_i bs
      have k : pmatch_rows ps s v ≠ Match_type_error := by
        intro a; rw [a] at h; exact h rfl
      have g := ih (j+1) k
      generalize pattern_semantics.«match» _ _ _ = res at g ⊢
      cases res
      · exact False.elim g
      · refine ⟨0,bs,by omega,Nat.zero_lt_succ _,e,?_⟩
        cases f : pmatch_rows ps s v <;> simp_all [EL,HD]

/- HOL4: !t mats vs bindings exp res.
  LIST_REL (pure_eval_to s env) (MAP SND mats) vs /\
  pmatch_list s (MAP FST mats) vs bindings = res /\
  res <> Match_type_error /\
  naive_pattern_match t mats = exp ==>
  pure_eval_to s env exp (Boolv (res <> No_match)) -/
theorem naive_pattern_match_correct {κ φ : Type} (s : state κ φ) (env : environment v) :
    ∀ t mats vs bindings e res,
      LIST_REL (pure_eval_to s env) (MAP Prod.snd mats) vs ∧
      pmatch_list s (MAP Prod.fst mats) vs bindings = res ∧
      res ≠ Match_type_error ∧
      naive_pattern_match t mats = e →
      pure_eval_to s env e (Boolv (res ≠ No_match)) := by
  intro t mats
  have fields (x : exp) (c) (xs : List v) (h : pure_eval_to s env x (Conv c xs))
      (ps : List pat) (ms : List (pat × exp)) (vs : List v)
      (k : LIST_REL (pure_eval_to s env) (MAP Prod.snd ms) vs) (l : LENGTH ps = LENGTH xs) :
      let m := MAPi (fun i p => (p,exp.App t (.El i) [x])) ps ++ ms
      LIST_REL (pure_eval_to s env) (MAP Prod.snd m) (xs ++ vs) ∧ MAP Prod.fst m = ps ++ MAP Prod.fst ms := by
    suffices ∀ (ys : List v) (qs : List pat) (f : Nat → Nat), LENGTH qs = LENGTH ys →
        (∀ i, i < LENGTH ys → f i < LENGTH xs ∧ EL (f i) xs = EL i ys) →
        let m := MAPi (fun i p => (p,exp.App t (.El (f i)) [x])) qs ++ ms
        LIST_REL (pure_eval_to s env) (MAP Prod.snd m) (ys ++ vs) ∧ MAP Prod.fst m = qs ++ MAP Prod.fst ms from
      this xs ps id l (fun i e => ⟨e,rfl⟩)
    intro ys
    induction ys with
    | nil =>
      intro qs f le r
      cases qs <;> simp_all only [LENGTH,List.length_nil,List.length_cons,Nat.succ_ne_zero,
        MAPi,List.nil_append,and_self]
    | cons y ys ih =>
      intro qs f le r
      cases qs with
      | nil => simp [LENGTH] at le
      | cons p qs =>
        obtain ⟨a,b⟩ := r 0 (Nat.zero_lt_succ _)
        obtain ⟨u,w⟩ := ih qs (fun i => f (i+1)) (Nat.succ.inj le)
          (fun i e => r (i+1) (Nat.succ_lt_succ e))
        simp only [MAPi,List.cons_append,MAP,List.map_cons,LIST_REL,List.cons.injEq]
        exact ⟨⟨evEl _ _ _ _ _ _ _ h (by rw [appElCon,if_pos a,b]; rfl),u⟩,trivial,w⟩
  induction mats using naive_pattern_match.induct t <;>
    rintro vs bs e res ⟨h,m,ne,rfl⟩ <;> rw [naive_pattern_match]
  · cases vs <;> simp [MAP,LIST_REL] at h
    simp [pmatch_list] at m
    subst res
    simpa [pure_eval_to] using evaluate_Bool env s t True
  all_goals
    rcases vs with _|⟨y,ys⟩
    · simp [MAP,LIST_REL] at h
    simp only [MAP,List.map_cons,LIST_REL] at h
    simp only [MAP,List.map_cons,pmatch_list] at m
  · rename_i ih
    rw [pmatch] at m
    exact ih _ _ _ _ ⟨h.2,m,ne,rfl⟩
  · rename_i ih
    rw [pmatch] at m
    exact ih _ _ _ _ ⟨h.2,m,ne,rfl⟩
  · rename_i l x ms ih
    cases y <;> simp only [pmatch] at m <;> try (subst res; contradiction)
    rename_i l'
    have ty : semanticPrimitives.lit_same_type l l' := by
      by_cases e : l = l'
      · subst l'; exact semanticPrimitivesProps.lit_same_type_refl _
      · apply Classical.byContradiction
        intro k
        simp [e,k] at m
        exact ne m.symm
    have a := evEq s env t x (.Lit t l) _ (Litv l) (Boolv (l' = l)) h.1 (by rw [evaluate])
      (by rw [do_app_Equality_Litv,if_pos (semanticPrimitivesProps.lit_same_type_sym _ _ ty)])
    unfold pure_eval_to
    rw [evaluate_SmartIf,evIf _ _ _ _ _ _ _ a (do_if_Boolv ..)]
    by_cases eq : l' = l
    · rw [if_pos eq]
      simp only [eq,↓reduceIte] at m
      exact ih _ _ _ _ ⟨h.2,m,ne,rfl⟩
    · rw [if_neg eq]
      simp only [if_neg (Ne.symm eq),if_pos ty] at m
      split at m <;> subst res <;> try contradiction
      simpa using evaluate_Bool env s t False
  · rename_i ps x ms ih
    cases y <;> simp only [pmatch] at m <;> try (subst res; contradiction)
    rename_i c xs
    by_cases ok : pmatch_stamps_ok none c (LENGTH ps) (LENGTH xs)
    case neg =>
      simp [ok] at m
      exact (ne m.symm).elim
    rw [if_neg (not_not.mpr ok)] at m
    cases ok with
    | tuple le =>
      obtain ⟨a,b⟩ := fields _ _ _ h.1 ps ms ys h.2 le
      apply ih _ bs _ _ ⟨a,?_,ne,rfl⟩
      rw [b,pmatch_list_append _ _ _ _ _ _ le]
      cases z : pmatch_list s ps xs bs <;> simpa [OPTION_MAP,le,z] using m
  · rename_i p i x ms ih
    rw [pmatch] at m
    apply ih (y::ys) ((i,y)::bs) _ _ ⟨⟨h.1,h.2⟩,?_,ne,rfl⟩
    simp only [MAP,List.map_cons,pmatch_list]
    cases a : pmatch s p y ((i,y)::bs) <;> rw [a] at m <;> try exact m
    cases b : pmatch_list s (List.map Prod.fst ms) ys bs <;> rw [b] at m
    · rw [pmatch_any_no_match.2 _ _ _ _ b ((i,y)::bs)]; exact m
    · exact (ne m.symm).elim
    · rename_i out
      obtain ⟨u,e⟩ := pmatch_any_match.2 _ _ _ _ _ b ((i,y)::bs)
      rw [e]; exact m
  · rename_i st ps x ms ih
    cases y <;> simp only [pmatch] at m <;> try (subst res; contradiction)
    rename_i c xs
    by_cases ok : pmatch_stamps_ok (some st) c (LENGTH ps) (LENGTH xs)
    case neg =>
      simp [ok] at m
      exact (ne m.symm).elim
    rw [if_neg (not_not.mpr ok)] at m
    rcases st with ⟨i,ty⟩
    rcases c with _|⟨j,ty'⟩
    · cases ok
    let test := encode_ctor_tag i (OPTION_MAP Prod.fst ty)
    have tag : pure_eval_to s env (.App t (.TagLenEq test (LENGTH ps)) [x])
        (Boolv (j = i ∧ LENGTH xs = LENGTH ps)) := by
      unfold pure_eval_to at *
      have a := h.1
      cases ok <;>
        simp [test,flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,REVERSE,a,
          appTag,evaluate.list_result,encode_ctor_tag_eq,OPTION_MAP]
    unfold pure_eval_to
    rw [evaluate_SmartIf,evIf _ _ _ _ _ _ _ tag (do_if_Boolv ..)]
    split
    · rename_i eq
      obtain ⟨rfl,le⟩ := eq
      obtain ⟨a,b⟩ := fields _ _ _ h.1 ps ms ys h.2 le.symm
      apply ih _ bs _ _ ⟨a,?_,ne,rfl⟩
      rw [b,pmatch_list_append _ _ _ _ _ _ le.symm]
      cases z : pmatch_list s ps xs bs <;> simpa [OPTION_MAP,le,z] using m
    · rename_i eq
      have g : ¬ (i = j ∧ LENGTH ps = LENGTH xs) := fun k => eq ⟨k.1.symm,k.2.symm⟩
      simp only [OPTION_MAP,Option.some.injEq,if_neg g] at m
      split at m <;> subst res <;> try contradiction
      simpa using evaluate_Bool env s t False
  · rename_i p x ms ih
    cases y <;> simp only [pmatch] at m <;> try (subst res; contradiction)
    rename_i b n
    cases eq : semanticPrimitives.store_lookup n s.refs with
    | none => simp [eq] at m; exact (ne m.symm).elim
    | some u =>
      cases u <;> simp only [eq] at m <;> try (subst res; contradiction)
      rename_i z
      have a := evEl s env t 0 x _ z h.1 (by rw [appElLoc,eq])
      apply ih (z::ys) bs _ _ ⟨⟨a,h.2⟩,?_,ne,rfl⟩
      simp only [MAP,List.map_cons,pmatch_list]
      exact m

/- HOL4: ∀x v t s p env.
    pure_eval_to s env x v ∧ pmatch_list s [p] [v] [] ≠ Match_type_error ⇒
    evaluate env s [naive_pattern_match t [(p,x)]] =
    (s,Rval [Boolv (pmatch_list s [p] [v] [] ≠ No_match)]) -/
theorem naive_pattern_match_correct_inst {κ φ : Type} :
    ∀ x v t (s : state κ φ) p env,
      pure_eval_to s env x v ∧ pmatch_list s [p] [v] [] ≠ Match_type_error →
      evaluate env s [naive_pattern_match t [(p, x)]] =
      (s, Rval [Boolv (pmatch_list s [p] [v] [] ≠ No_match)]) := by
  rintro x v t s p env ⟨h,k⟩
  exact naive_pattern_match_correct s env t [(p,x)] [v] [] _ _
    ⟨⟨h,True.intro⟩,rfl,k,rfl⟩

/- HOL4: !t x mats dflt exp v res.
  naive_pattern_matches t x mats dflt = exp /\
  pure_eval_to s env x v /\
  pmatch_rows mats s v = res /\
  res <> Match_type_error ==>
  evaluate env s [exp] = (case res of Match (_, _, exp) =>
      evaluate env s [exp]
    | _ => evaluate env s [dflt]) -/
theorem naive_pattern_matches_correct {κ φ : Type} (s : state κ φ) (env : environment v) :
    ∀ t x mats dflt e v res,
      naive_pattern_matches t x mats dflt = e ∧ pure_eval_to s env x v ∧
      pmatch_rows mats s v = res ∧ res ≠ Match_type_error →
      evaluate env s [e] =
      match res with
      | Match (_, _, e) => evaluate env s [e]
      | _ => evaluate env s [dflt] := by
  intro t x mats
  induction mats with
  | nil =>
    rintro dflt e v r ⟨rfl,_,rfl,_⟩
    rfl
  | cons a mats ih =>
    obtain ⟨p,y⟩ := a
    rintro dflt e v res ⟨rfl,h,rfl,ok⟩
    rw [naive_pattern_matches,evaluate_SmartIf,evaluate]
    rw [pmatch_rows] at ok ⊢
    cases r : pmatch s p v [] <;> rw [r] at ok <;> try contradiction
    all_goals
      have test := naive_pattern_match_correct_inst x v t s p env
        ⟨h,by simp [pmatch_list,r]⟩
      rw [test]
      simp only [fix_clock,Nat.min_self,pmatch_list,r,HD,do_if_Boolv,ne_eq,reduceCtorEq,
        not_true_eq_false,not_false_eq_true,if_true,if_false] at ok ⊢
    all_goals split <;> simp_all only [do_if_Boolv,if_true,if_false,Option.some.injEq,reduceCtorEq]
    all_goals subst_vars
    all_goals try simp only [↓reduceIte,not_false_eq_true]
    all_goals first
      | exact ih _ _ _ _ ⟨rfl,h,rfl,ok⟩
      | (cases q : pmatch_rows mats s v <;> simp_all only [ne_eq,not_true_eq_false])
    all_goals
      rw [if_neg (show ¬ False from id)]
      exact ih dflt _ v _ ⟨rfl,h,q,ok⟩

/- HOL4: !pats pats2. MAP FST pats = MAP FST pats2 ==>
  case pmatch_rows pats s v of
    | Match_type_error => pmatch_rows pats2 s v = Match_type_error
    | No_match => pmatch_rows pats2 s v = No_match
    | Match (env,p,e) => ?i. i < LENGTH pats2 /\ EL i pats = (p, e) /\
        pmatch_rows pats2 s v = Match (env, EL i pats2) -/
theorem pmatch_rows_same_FST {κ φ α β : Type} [Nonempty α] [Nonempty β] (s : state κ φ) (v : v) :
    ∀ (pats : List (pat × α)) (pats2 : List (pat × β)),
      MAP Prod.fst pats = MAP Prod.fst pats2 →
      match pmatch_rows pats s v with
      | Match_type_error => pmatch_rows pats2 s v = Match_type_error
      | No_match => pmatch_rows pats2 s v = No_match
      | Match (env, p, e) =>
        ∃ i, i < LENGTH pats2 ∧ EL i pats = (p, e) ∧
          pmatch_rows pats2 s v = Match (env, EL i pats2) := by
  intro pats
  induction pats with
  | nil => intro ps; cases ps <;> simp [MAP,pmatch_rows]
  | cons q ps ih =>
    obtain ⟨p,x⟩ := q
    intro pats2
    cases pats2 with
    | nil => simp [MAP]
    | cons q qs =>
      obtain ⟨p',y⟩ := q
      simp only [MAP,List.map_cons,List.cons.injEq]
      rintro ⟨rfl,e⟩
      have g := ih qs e
      rw [pmatch_rows, pmatch_rows]
      cases k : pmatch s p v [] with
      | Match_type_error => rfl
      | No_match =>
        cases f : pmatch_rows ps s v <;> rw [f] at g <;> simp only at g ⊢
        · assumption
        · assumption
        · obtain ⟨i,l,a,b⟩ := g
          exact ⟨i+1,Nat.succ_lt_succ l,a,b⟩
      | Match env =>
        cases f : pmatch_rows ps s v <;> rw [f] at g <;> simp only at g ⊢
        all_goals first
          | (rw [g]; done)
          | (rw [g]; exact ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩)
          | (obtain ⟨i,l,a,b⟩ := g; rw [b]; exact ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩)

/- HOL4: ∀x. match refs rows v = SOME x ⇒ dt_eval refs v (comp rows) = SOME x

This local theorem is not in the export and the source does not spell its statement out. It is
`pattern_comp$comp_thm` with the premise `match refs rows v ≠ NONE` written as an equation with `SOME x`. -/
theorem comp_thm (refs : fmap Nat pattern_semantics.term) (rows : List (pattern_semantics.pat × Nat))
    (v : pattern_semantics.term) :
    ∀ x, pattern_semantics.«match» refs rows v = some x →
      pattern_semantics.dt_eval refs v (pattern_comp.comp rows) = some x := by
  intro x h
  exact (pattern_comp.comp_thm (by rw [h]; simp)).trans h

/- HOL4: pmatch_rows pats s v <> Match_type_error /\
  pure_eval_to s env exp v
  ==>
  evaluate env s [compile_pats cfg naive t N exp default_x pats] =
  evaluate env s [case pmatch_rows pats s v of
    | Match (env', p', e') => compile_pat_rhs t N exp (p', e')
    | _ => default_x] -/
theorem evaluate_compile_pats {κ φ : Type} (pats : List (pat × exp)) (s : state κ φ) (v : v)
    (env : environment flatSem.v) (e : exp) (cfg : config) (naive : Prop) (t : backend_common.tra)
    (N : Nat) (default_x : exp) :
    pmatch_rows pats s v ≠ Match_type_error ∧ pure_eval_to s env e v →
    evaluate env s [compile_pats cfg naive t N e default_x pats] =
    evaluate env s
      [match pmatch_rows pats s v with
        | Match (_, p', e') => compile_pat_rhs t N e (p', e')
        | _ => default_x] := by
  rintro ⟨ok,h⟩
  unfold compile_pats
  split
  · let f := compile_pat_rhs t N e
    have z (ps : List (pat × exp)) :
        ZIP (MAP Prod.fst ps,MAP f ps) = MAP (fun q => (q.1,f q)) ps := by
      induction ps <;> simp [ZIP,MAP, *]
    have g (ps : List (pat × exp)) :
        pmatch_rows (MAP (fun q => (q.1,f q)) ps) s v =
        match pmatch_rows ps s v with
        | Match (b,q) => Match (b,q.1,f q)
        | No_match => No_match
        | Match_type_error => Match_type_error := by
      induction ps with
      | nil => rfl
      | cons q ps ih =>
        obtain ⟨p,y⟩ := q
        simp only [MAP,List.map_cons,pmatch_rows] at *
        rw [ih]
        cases pmatch s p v [] <;> cases pmatch_rows ps s v <;> rfl
    dsimp only
    rw [z]
    have k := g pats
    rw [naive_pattern_matches_correct s env t e _ default_x _ v _ ⟨rfl,h,k,?_⟩]
    all_goals cases hp : pmatch_rows pats s v <;> simp [hp] at ok ⊢
    all_goals rfl
  · have g := pmatch_rows_encode s v pats 0 ok
    simp only [Nat.add_zero] at g
    generalize hr : pattern_semantics.«match» (encode_refs s)
      (MAPi (fun j q => (encode_pat q.1,j)) pats) (encode_val v) = result at g
    cases result with
    | none => exact False.elim g
    | some r =>
      rw [decode_dtree_simulation s v _ r env e default_x _ t ⟨comp_thm _ _ _ r hr,h⟩]
      cases r with
      | MatchFailure => rw [show pmatch_rows pats s v = No_match from g]
      | MatchSuccess n =>
        obtain ⟨i,bs,rfl,l,_,a⟩ := g
        rw [a]
        simp only [Aux.lookup_fromList, MAP, List.getElem?_map,List.getElem?_eq_getElem l,
          Option.map_some,Aux.EL_eq _ _ l]

/- HOL4: !pats k sg pats2 res.
  compile_match cfg pats = (k, sg, pats2) /\
  state_rel s_cfg s t /\
  v_rel v v' /\
  k <= N /\
  pmatch_rows pats s v = res ==>
  case res of
    | Match_type_error => T
    | No_match => pmatch_rows pats2 t v' = No_match
    | Match (env, p, e) => ?i env'. i < LENGTH pats /\ i < LENGTH pats2 /\
        (p, e) = EL i pats /\ nv_rel N env env' /\
        pmatch_rows pats2 t v' = Match (env', EL i pats2) -/
theorem compile_match_pmatch_rows {κ φ : Type} (cfg s_cfg : config) (s t : state κ φ)
    (v v' : flatSem.v) (N : Nat) :
    ∀ pats k sg pats2 res,
      compile_match cfg pats = (k, sg, pats2) ∧ state_rel s_cfg s t ∧ v_rel v v' ∧ k ≤ N ∧
      pmatch_rows pats s v = res →
      match res with
      | Match_type_error => True
      | No_match => pmatch_rows pats2 t v' = No_match
      | Match (env, p, e) =>
        ∃ i env', i < LENGTH pats ∧ i < LENGTH pats2 ∧ (p, e) = EL i pats ∧ nv_rel N env env' ∧
          pmatch_rows pats2 t v' = Match (env', EL i pats2) := by
  intro pats
  induction pats with
  | nil =>
    intro k sg pats2 res
    rw [compile_match,pmatch_rows]
    rintro ⟨e,_,_,_,rfl⟩
    cases e; rfl
  | cons a ps ih =>
    obtain ⟨p,e⟩ := a
    intro k sg pats2 res
    rw [compile_match]
    simp only [Prod.mk.injEq]
    rintro ⟨⟨rfl,rfl,rfl⟩,st,r,le,rfl⟩
    have l : (compile_match cfg ps).1 ≤ N := by unfold MAX at le; (repeat' split at le) <;> omega
    have g := ih _ _ _ _ ⟨rfl,st,r,l,rfl⟩
    rw [pmatch_rows,pmatch_rows]
    cases hp : pmatch s p v [] with
    | Match_type_error => trivial
    | No_match =>
      obtain ⟨b,hb,hr⟩ := (pmatch_thm s_cfg N).1 s p v [] No_match t v' []
        ⟨hp,by simp,st,r,ALOOKUP_rel_empty _ _⟩
      rw [(match_rel_thms _ _).2.2.1.mp hr] at hb
      rw [hb]
      cases h : pmatch_rows ps s v <;> rw [h] at g <;> simp only at g ⊢
      all_goals first
        | trivial
        | exact g
        | (obtain ⟨i,b,h1,h2,h3⟩ := g; exact ⟨i+1,b,Nat.succ_lt_succ h1,Nat.succ_lt_succ h2,h3⟩)
    | Match bs =>
      obtain ⟨b,hb,hr⟩ := (pmatch_thm s_cfg N).1 s p v [] (Match bs) t v' []
        ⟨hp,by simp,st,r,ALOOKUP_rel_empty _ _⟩
      cases b <;> simp [match_rel] at hr
      rw [hb]
      cases h : pmatch_rows ps s v <;> rw [h] at g <;> simp only at g ⊢
      all_goals first
        | trivial
        | (rw [g]; exact ⟨0,_,Nat.zero_lt_succ _,Nat.zero_lt_succ _,rfl,hr,rfl⟩)
        | (obtain ⟨_,_,_,_,_,_,q⟩ := g; rw [q]; exact ⟨0,_,Nat.zero_lt_succ _,Nat.zero_lt_succ _,rfl,hr,rfl⟩)

/- HOL4: !pats pats2 k sg i.
  compile_match cfg pats = (k, sg, pats2) /\
  i < LENGTH pats /\
  EL i pats = (pat, exp) ==>
  ?exp_i sg exp'.
  compile_exp cfg exp = (exp_i, sg, exp') /\
  EL i pats2 = (pat, exp') /\
  exp_i <= k /\ max_dec_name (pat_bindings pat) <= k -/
theorem compile_match_EL (cfg : config) (p : pat) (e : exp) :
    ∀ pats pats2 k sg i,
      compile_match cfg pats = (k, sg, pats2) ∧ i < LENGTH pats ∧ EL i pats = (p, e) →
      ∃ exp_i sg exp', compile_exp cfg e = (exp_i, sg, exp') ∧ EL i pats2 = (p, exp') ∧
        exp_i ≤ k ∧ max_dec_name (pat_bindings p) ≤ k := by
  intro pats
  induction pats with
  | nil => simp [LENGTH]
  | cons q pats ih =>
    obtain ⟨a,b⟩ := q
    intro pats2 k sg i
    rw [compile_match]
    simp only [Prod.mk.injEq]
    rintro ⟨⟨rfl,rfl,rfl⟩,h,he⟩
    cases i with
    | zero =>
      change (a,b) = (p,e) at he
      cases he
      refine ⟨_,_,_,rfl,rfl,?_⟩
      unfold MAX
      (repeat' split) <;> omega
    | succ i =>
      obtain ⟨n,s,y,eq,g,le1,le2⟩ :=
        ih _ _ _ i ⟨rfl,Nat.lt_of_succ_lt_succ h,he⟩
      refine ⟨n,s,y,eq,g,?_⟩
      unfold MAX
      (repeat' split) <;> omega

/- HOL4: evaluate (env3 with v updated_by f) s
    [compile_pat_rhs tr N (Var_local tr (enc_num_to_name N))
    (p, exp)] = (t, res) /\
  pmatch s p v [] = Match bindings /\
  env_rel M env1 env2 /\
  nv_rel M l_bindings bindings /\
  f env3.v = (enc_num_to_name N, v) :: env2.v /\
  N <= M /\
  max_dec_name (pat_bindings p) < N - 1
  ==>
  ?ext_env.
  evaluate ext_env s [exp] = (t, res) /\
  env_rel (N - 1) (env1 with <| v := l_bindings ++ env1.v |>) ext_env -/
theorem evaluate_compile_pat_rhs {κ φ γ : Type} (env3 : environment γ)
    (f : List (varN × γ) → List (varN × v)) (s t : state κ φ) (tr : backend_common.tra) (N M : Nat)
    (p : pat) (e : exp) (res : semanticPrimitives.result (List v) v) (v : v)
    (l_bindings bindings : List (varN × flatSem.v)) (env1 env2 : environment flatSem.v) :
    evaluate ({ env3 with v := f env3.v } : environment flatSem.v) s
      [compile_pat_rhs tr N (.Var_local tr (enc_num_to_name N)) (p, e)] = (t, res) ∧
    pmatch s p v [] = Match bindings ∧
    env_rel M env1 env2 ∧
    nv_rel M l_bindings bindings ∧
    f env3.v = (enc_num_to_name N, v) :: env2.v ∧
    N ≤ M ∧
    max_dec_name (pat_bindings p) < N - 1 →
    ∃ ext_env, evaluate ext_env s [e] = (t, res) ∧
      env_rel (N - 1) { env1 with v := l_bindings ++ env1.v } ext_env := by
  have fromNv (i : Nat) (a b : environment flatSem.v) (h : nv_rel i a.v b.v) : env_rel i a b := by
    constructor
    · intro n l
      have g := h n l
      revert g
      cases ALOOKUP a.v n <;> cases ALOOKUP b.v n <;> simp [OPTREL]
    · intro n x y l e f
      have g := h n l
      rw [e,f] at g
      exact g
  rintro ⟨ev,m,r,l,eq,le,k⟩
  have pos : 0 < N - 1 := by omega
  have ls := (max_dec_name_LESS_EVERY _ _).mp k
  let u : environment flatSem.v := ⟨f env3.v⟩
  generalize h : compile_pat_bindings tr (N+1)
    [(p,N,exp.Var_local tr (enc_num_to_name N))] e = z
  obtain ⟨tree,body⟩ := z
  unfold compile_pat_rhs at ev
  simp only [h] at ev
  have pure : ∀ env2 : environment flatSem.v,
      IN N (sptree.domain tree) ∧
      ALOOKUP_rel ((fun k => k > N-1 ∧ k < N+1) ∘ dec_name_to_num) Eq env2.v u.v →
      pure_eval_to s env2 (.Var_local tr (enc_num_to_name N)) v := by
    rintro env2 ⟨_,g⟩
    have look := ALOOKUP_rel_EQ_ALOOKUP _ _ _ (enc_num_to_name N)
      ⟨g,by simp [dec_enc]; omega⟩
    simp [pure_eval_to,evaluate,look,u,eq,ALOOKUP]
  have old : ALOOKUP_rel ((fun k => k < N-1) ∘ dec_name_to_num) Eq u.v ([] ++ env2.v) := by
    simp only [u,eq,List.nil_append]
    rw [(ALOOKUP_rel_cons_false _ _ _ _ _ _).1 (by simp [dec_enc])]
    exact ALOOKUP_rel_refl _ _ _ fun _ _ _ => rfl
  obtain ⟨ext,g,a⟩ := compile_pat_bindings_simulation (γ := Unit) (N-1) env2.v tr (N+1)
    [(p,N,exp.Var_local tr (enc_num_to_name N))] e body tree s [v] [] bindings u t res ()
    ⟨h,by simp [MAP,pmatch_list,m],ev,⟨pure,True.intro⟩,True.intro,by omega,old,
      ⟨ls.2,show N-1 < N by omega,Nat.lt_succ_self N⟩,True.intro⟩
  refine ⟨ext,g,fromNv _ _ _ ?_⟩
  have nv : nv_rel M (l_bindings ++ env1.v) (bindings ++ env2.v) :=
    ALOOKUP_rel_append_suff _ _ _ _ _ _ ⟨l,fun n j => env_rel_ALOOKUP _ _ _ _ ⟨r,j⟩⟩
  intro n j
  rw [ALOOKUP_rel_EQ_ALOOKUP _ _ _ _ ⟨a,j⟩]
  exact nv n (by omega)

/- HOL4: state_rel cfg s1 s2 ==> state_rel cfg (dec_clock s1) (dec_clock s2) -/
theorem state_rel_dec_clock {κ φ : Type} (cfg : config) (s1 s2 : state κ φ) :
    state_rel cfg s1 s2 → state_rel cfg (dec_clock s1) (dec_clock s2) := by
  exact fun h => ⟨congrArg (· - 1) h.1,h.2⟩

/- HOL4: OPTION_ALL P x = (!y. x = SOME y ==> P y) -/
theorem OPTION_ALL_FORALL {α : Type} (P : α → Prop) (x : Option α) :
    OPTION_ALL P x ↔ ∀ y, x = some y → P y := by
  cases x <;> simp [OPTION_ALL]

/- HOL4: do_eval xs s.eval_config = SOME (decs, eval_config, rv) /\
  state_rel cfg s t /\
  LIST_REL v_rel xs ys ==>
  ?rv' decs' eval_config'.
  do_eval ys t.eval_config = SOME (decs', eval_config', rv') /\
  state_rel cfg
    (s with <| eval_config := eval_config
             ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
    (t with <| eval_config := eval_config'
             ; ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle |>) /\
  v_rel rv rv' /\
  decs' = MAP (compile_dec cfg) decs -/
theorem do_eval_thm {κ φ : Type} (cfg : config) (s t : state κ φ) (xs ys : List v) (decs : List exp)
    (eval_config : install_config κ) (rv : v) :
    do_eval xs s.eval_config = some (decs, eval_config, rv) ∧ state_rel cfg s t ∧
    LIST_REL v_rel xs ys →
    ∃ rv' decs' eval_config',
      do_eval ys t.eval_config = some (decs', eval_config', rv') ∧
      state_rel cfg
        { s with eval_config := eval_config, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle }
        { t with eval_config := eval_config', ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle } ∧
      v_rel rv rv' ∧
      decs' = MAP (compile_dec cfg) decs := by
  rintro ⟨ev,st,r⟩
  obtain ⟨clock,refs,io,gl,⟨co,cc⟩,pe⟩ := st
  unfold do_eval at ev
  split at ev <;> try contradiction
  rename_i x y
  split at ev <;> try contradiction
  rename_i bytes data hx hy
  dsimp only at ev
  split at ev <;> try contradiction
  rename_i bytes' data' st' he
  split at ev <;> try contradiction
  rename_i ok
  try split at ev <;> try contradiction
  simp only [Option.some.injEq,Prod.mk.injEq] at ev
  obtain ⟨rfl,rfl,rfl⟩ := ev
  rcases ys with _|⟨u,_|⟨w,_|⟨z,zs⟩⟩⟩ <;> simp [LIST_REL] at r
  have hu := simple_val_rel_v_to_mlstring _ simple_val_rel _ _ _ ⟨r.1,hx⟩
  have hw := simple_val_rel_v_to_words _ simple_val_rel _ _ _ ⟨r.2,hy⟩
  refine ⟨Unitv,_,{t.eval_config with compile_oracle := shift_seq 1 t.eval_config.compile_oracle},
    ?_,⟨clock,refs,io,gl,⟨?_,cc⟩,congrArg (shift_seq 1) pe⟩,?_,rfl⟩
  · rw [cc] at he
    simp only [do_eval,hu,hw,co,Function.comp_apply,FST_pure_co,SND_pure_co,shift_seq]
    simp only [pure_cc] at he
    simp [he,ok.1,ok.2.1,ok.2.2.1,show (s.eval_config.compile_oracle 1).1 = st' from ok.2.2.2,MAP]
  · rw [co]; rfl
  · exact .basic ⟨[],rfl⟩ rfl (by simp [Unitv,v_container_xs,LENGTH])

/- HOL4: evaluate_decs s [d] = evaluate_dec s d -/
theorem evaluate_decs_sing {κ φ : Type} (s : state κ φ) (d : exp) :
    evaluate_decs s [d] = evaluate_dec s d := by
  rw [evaluate_decs]
  generalize h : evaluate_dec s d = q
  obtain ⟨t,r⟩ := q
  have le := flatSem.evaluate_clock.2.1 s d r t h
  cases r <;> simp [fix_clock,Nat.min_eq_right le,evaluate_decs]

end flat_patternProof

namespace Aux.M9PartD
open HOL misc flatLang flat_pattern flatSem flatProps backendProps flat_patternProof
open ast (varN Opapp Eval ThunkOp ForceThunk NotEvaluated Evaluated)
open semanticPrimitives (match_result Match No_match Match_type_error Rval Rerr Rraise Rabort Rtype_error Rtimeout_error store_v result error_result store_lookup store_assign)
open mlstring (mlit)
open backend_common (bind_tag tra)
open semanticPrimitivesProps (sv_rel result_rel exc_rel)
variable {κ φ : Type}

def flatPair (c : config) (a b : state κ φ × result (List v) v) : Prop :=
  a.2 ≠ Rerr (Rabort Rtype_error) →
  ∃ t r, result_rel (LIST_REL v_rel) v_rel a.2 r ∧ state_rel c a.1 t ∧ b = (t,r)

def decPair (c : config) (a b : state κ φ × Option (error_result v)) : Prop :=
  a.2 ≠ some (Rabort Rtype_error) →
  ∃ t r, b = (t,r) ∧ OPTREL (exc_rel v_rel) a.2 r ∧ state_rel c a.1 t

def flatSim (c : config) (m : environment v) (s : state κ φ) (xs : List exp) : Prop :=
  ∀ (cfg : config) {N m' t}, env_rel N m m' → state_rel c s t → (compile_exps cfg xs).1 < N →
    flatPair c (evaluate m s xs) (evaluate m' t (compile_exps cfg xs).2.2)

def flatDSim (c : config) (s : state κ φ) (d : exp) : Prop :=
  ∀ (cfg : config) {t}, state_rel c s t →
    decPair c (evaluate_dec s d) (evaluate_dec t (compile_dec cfg d))

def flatDsSim (c : config) (s : state κ φ) (ds : List exp) : Prop :=
  ∀ (cfg : config) {t}, state_rel c s t →
    decPair c (evaluate_decs s ds) (evaluate_decs t (MAP (compile_dec cfg) ds))

variable {c cfg : config} {m m' : environment v} {s t u : state κ φ} {N : Nat}
  {x : exp} {xs : List exp} {b : state κ φ × result (List v) v}

theorem mxLT {i j n : Nat} : MAX i j < n ↔ i < n ∧ j < n := MAX_ADD_LESS i j 0 n

theorem simOne : flatSim c m s [x] ↔
    ∀ (cfg : config) {N m' t}, env_rel N m m' → state_rel c s t → (compile_exp cfg x).1 < N →
      flatPair c (evaluate m s [x]) (evaluate m' t [(compile_exp cfg x).2.2]) := by
  simp only [flatSim,compile_exps,mxLT]
  constructor
  · intro h cfg N a t e st l
    exact h cfg e st ⟨l,by omega⟩
  · intro h cfg N a t e st l
    exact h cfg e st l.1

theorem simVal {vs : List v} (h : flatSim c m s xs) (g : env_rel N m m')
    (st : state_rel c s t) (l : (compile_exps cfg xs).1 < N) (ev : evaluate m s xs = (u,Rval vs)) :
    ∃ w ys, LIST_REL v_rel vs ys ∧ state_rel c u w ∧
      evaluate m' t (compile_exps cfg xs).2.2 = (w,Rval ys) := by
  have a := h cfg g st l
  rw [ev] at a
  obtain ⟨w,r,hr,sw,a⟩ := a (by simp)
  cases r <;> simp only [result_rel] at hr <;> try contradiction
  exact ⟨_,_,hr,sw,a⟩

theorem simHead {vs : List v} (h : flatSim c m s [x]) (g : env_rel N m m')
    (st : state_rel c s t) (l : (compile_exp cfg x).1 < N) (ev : evaluate m s [x] = (u,Rval vs)) :
    ∃ w ys, v_rel (HD vs) (HD ys) ∧ state_rel c u w ∧
      evaluate m' t [(compile_exp cfg x).2.2] = (w,Rval ys) := by
  obtain ⟨w,ys,r,sw,a⟩ := simVal (cfg := cfg) h g st
    (by simp only [compile_exps,mxLT]; exact ⟨l,by omega⟩) ev
  obtain ⟨z,rfl⟩ := evaluate_sing _ _ _ _ _ ev
  cases ys <;> simp [LIST_REL] at r
  rename_i y ys
  simp only [compile_exps] at a
  exact ⟨w,y::ys,r.1,sw,a⟩

theorem pairVal {xs ys : List v} (st : state_rel c s t) (h : LIST_REL v_rel xs ys) :
    flatPair c (s,Rval xs) (t,Rval ys) := fun _ => ⟨t,Rval ys,h,st,rfl⟩

theorem pairOne {a b : v} (st : state_rel c s t) (h : v_rel a b) :
    flatPair c (s,Rval [a]) (t,Rval [b]) := pairVal st ⟨h,True.intro⟩

theorem pairBad : flatPair c (s,Rerr (Rabort Rtype_error)) b := fun h => False.elim (h rfl)

theorem pairTimeout (st : state_rel c s t) :
    flatPair c (s,Rerr (Rabort Rtimeout_error)) (t,Rerr (Rabort Rtimeout_error)) :=
  fun _ => ⟨t,Rerr (Rabort Rtimeout_error),rfl,st,rfl⟩

theorem simErr {e : error_result v} (h : flatPair c (s,Rerr e) b)
    (ne : e ≠ Rabort Rtype_error) :
    ∃ w e', exc_rel v_rel e e' ∧ state_rel c s w ∧ b = (w,Rerr e') := by
  obtain ⟨w,r,hr,sw,a⟩ := h (by simp [ne])
  cases r <;> simp only [result_rel] at hr <;> try contradiction
  exact ⟨_,_,hr,sw,a⟩

theorem pairExc {e e' : error_result v} (st : state_rel c s t) (h : exc_rel v_rel e e') :
    flatPair c (s,Rerr e) (t,Rerr e') := fun _ => ⟨t,Rerr e',h,st,rfl⟩

theorem flatEnv (h : nv_rel N m.v m'.v) : env_rel N m m' := by
  constructor
  · intro n l
    have g := h n l
    revert g
    cases ALOOKUP m.v n <;> cases ALOOKUP m'.v n <;> simp [OPTREL]
  · intro n x y l e f
    have g := h n l
    rw [e,f] at g
    exact g

theorem flatEmpty : env_rel N ⟨[]⟩ ⟨[]⟩ := flatEnv (ALOOKUP_rel_empty _ _)

set_option maxHeartbeats 1000000 in
theorem flatRows (cfg : config) (tr : tra) (ps : List (pat × exp)) (k : Nat)
    (d : exp) (v₀ a a' : v)
    (g : env_rel N m m') (st : state_rel c s t) (r : v_rel a a')
    (l : k < N) (j : (compile_match cfg ps).1 + 2 ≤ k)
    (fallback : flatPair c (s,Rerr (Rraise v₀))
      (evaluate ⟨(enc_num_to_name k,a')::m'.v⟩ t [d]))
    (ih : ∀ bs p e, pmatch_rows ps s a = Match (bs,p,e) →
      ALL_DISTINCT (pat_bindings p) → flatSim c ⟨bs ++ m.v⟩ s [e]) :
    flatPair c
      (match pmatch_rows ps s a with
      | No_match => (s,Rerr (Rraise v₀))
      | Match_type_error => (s,Rerr (Rabort Rtype_error))
      | Match (bs,p,e) =>
        if ALL_DISTINCT (pat_bindings p) then evaluate ⟨bs ++ m.v⟩ s [e]
        else (s,Rerr (Rabort Rtype_error)))
      (evaluate ⟨(enc_num_to_name k,a')::m'.v⟩ t
        [compile_pats cfg (compile_match cfg ps).2.1 tr k (.Var_local tr (enc_num_to_name k)) d
          (compile_match cfg ps).2.2]) := by
  let n := enc_num_to_name k
  let env : environment v := ⟨(n,a')::m'.v⟩
  have pure : pure_eval_to t env (.Var_local tr n) a' := by
    simp [env,pure_eval_to,evaluate,ALOOKUP]
  have pm := compile_match_pmatch_rows cfg c s t a a' N ps
    (compile_match cfg ps).1 (compile_match cfg ps).2.1 (compile_match cfg ps).2.2 _
    ⟨rfl,st,r,by omega,rfl⟩
  have cp := evaluate_compile_pats (compile_match cfg ps).2.2 t a' env (.Var_local tr n) cfg
    (compile_match cfg ps).2.1 tr k d
  cases h : pmatch_rows ps s a with
  | Match_type_error => exact pairBad
  | No_match =>
    rw [h] at pm
    simp only at pm
    rw [cp ⟨by simp [pm],pure⟩,pm]
    exact fallback
  | Match q =>
    obtain ⟨bs,p,e⟩ := q
    rw [h] at pm
    simp only at pm ⊢
    split
    · rename_i distinct
      obtain ⟨i,bs',il,_,ep,nb,hp⟩ := pm
      obtain ⟨idx,sg,y,cy,el,le,lk⟩ := compile_match_EL cfg p e ps
        (compile_match cfg ps).2.2 (compile_match cfg ps).1 _ i ⟨rfl,il,ep.symm⟩
      rw [el] at hp
      have hp' := (pmatch_rows_IMP_pmatch _ _ _ _ _ _ hp).1
      rw [cp ⟨by simp [hp],pure⟩,hp]
      simp only
      generalize eq : evaluate env t [compile_pat_rhs tr k (.Var_local tr n) (p,y)] = z
      obtain ⟨u,res⟩ := z
      obtain ⟨ext,ev,re⟩ := evaluate_compile_pat_rhs m' (fun xs => (n,a')::xs)
        t u tr k N p y res a' bs bs' m m' ⟨eq,hp',g,nb,rfl,by omega,by omega⟩
      have b := simOne.mp (ih bs p e h distinct) cfg re st (by rw [cy]; simp; omega)
      rw [cy] at b
      simp only [ev] at b
      exact b
    · exact pairBad

theorem flatDest {vs ys : List v} {mode : ast.thunk_mode} {x : v}
    (st : state_rel c s t) (r : LIST_REL v_rel vs ys)
    (d : dest_thunk vs s.refs = IsThunk mode x) :
    ∃ y, v_rel x y ∧ dest_thunk ys t.refs = IsThunk mode y := by
  rcases vs with _|⟨z,_|⟨_,_⟩⟩ <;> try (simp [dest_thunk] at d; done)
  rcases ys with _|⟨z',_|⟨_,_⟩⟩ <;> simp [LIST_REL] at r
  cases z <;> simp only [dest_thunk] at d <;> try contradiction
  rename_i b n
  rw [Aux.M4PartA.loc_eq flat_patternProof.simple_val_rel r,dest_thunk]
  have rel := semanticPrimitivesProps.LIST_REL_OPTREL_store_lookup _ _ _ n st.2.1
  cases a : store_lookup n s.refs <;> cases e : store_lookup n t.refs <;>
    simp only [a,e,OPTREL] at rel d <;> try contradiction
  rename_i z z'
  cases z <;> cases z' <;> simp only [sv_rel] at rel <;> try contradiction
  rename_i m x' m' y
  obtain ⟨rfl,rxy⟩ := rel
  cases m <;> simp only at d ⊢ <;> split at d <;> try contradiction
  all_goals cases d; exact ⟨y,rxy,by rw [if_neg ‹_›]⟩

theorem flatUpdate {vs ys zs ws : List v} {refs : List (store_v v)}
    (st : state_rel c s t) (r : LIST_REL v_rel vs ys) (r' : LIST_REL v_rel zs ws)
    (d : update_thunk vs s.refs zs = some refs) :
    ∃ refs', update_thunk ys t.refs ws = some refs' ∧
      state_rel c {s with refs := refs} {t with refs := refs'} := by
  rcases vs with _|⟨z,_|⟨_,_⟩⟩ <;> try (simp [update_thunk] at d; done)
  rcases ys with _|⟨z',_|⟨_,_⟩⟩ <;> simp [LIST_REL] at r
  cases z <;> try (simp [update_thunk] at d; done)
  rename_i b n
  rcases zs with _|⟨x,_|⟨_,_⟩⟩ <;> try (simp [update_thunk] at d; done)
  rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp [LIST_REL] at r'
  rw [Aux.M4PartA.loc_eq flat_patternProof.simple_val_rel r,update_thunk]
  rw [update_thunk] at d
  split at d <;> try contradiction
  rename_i nb
  rw [if_neg nb]
  split at d <;> try contradiction
  rename_i hx
  have hy : dest_thunk [y] t.refs = NotThunk := by
    apply Classical.byContradiction
    intro hn
    exact Aux.M4PartA.good_thunk flat_patternProof.simple_val_rel
      (flat_patternProof.simple_state_rel c) st r' Evaluated
      (fun bad => bad.2 hx) ⟨rfl,hn⟩
  rw [hy]
  exact simple_state_rel_store_assign v_rel (state_rel c) n (.Thunk Evaluated x) _ _ _ (.Thunk Evaluated y)
    ⟨flat_patternProof.simple_state_rel c,d,st,⟨rfl,r'⟩⟩

theorem flatReturn {x y : v} {a b : state κ φ × Option (error_result v)}
    (r : v_rel x y) : decPair c a b →
    flatPair c (match a with
      | (s,none) => (s,Rval [x])
      | (s,some e) => (s,Rerr e))
      (match b with
      | (t,none) => (t,Rval [y])
      | (t,some e) => (t,Rerr e)) := by
  intro q
  obtain ⟨u,z⟩ := a
  cases z with
  | none =>
    obtain ⟨w,e,rfl,hr,st⟩ := q (by simp)
    cases e <;> simp only [OPTREL] at hr <;> try contradiction
    exact pairOne st r
  | some e =>
    by_cases bad : e = Rabort Rtype_error
    · subst e; exact pairBad
    obtain ⟨w,e',rfl,hr,st⟩ := q (by simp [bad])
    cases e' <;> simp only [OPTREL] at hr <;> try contradiction
    exact pairExc st hr

theorem flatForce {vs ys : List v} {x y : v} (r : LIST_REL v_rel vs ys)
    (xy : v_rel x y) (st : state_rel c s t)
    (ih : flatSim c ⟨[(mlit "f",x)]⟩ s [AppUnit (Var_local .None (mlit "f"))]) :
    flatPair c
      (match evaluate ⟨[(mlit "f",x)]⟩ s [AppUnit (Var_local .None (mlit "f"))] with
      | (u,Rval zs) =>
        match update_thunk vs u.refs zs with
        | none => (u,Rerr (Rabort Rtype_error))
        | some refs => ({u with refs := refs},Rval zs)
      | (u,Rerr err) => (u,Rerr err))
      (match evaluate ⟨[(mlit "f",y)]⟩ t [AppUnit (Var_local .None (mlit "f"))] with
      | (w,Rval ws) =>
        match update_thunk ys w.refs ws with
        | none => (w,Rerr (Rabort Rtype_error))
        | some refs => ({w with refs := refs},Rval ws)
      | (w,Rerr err) => (w,Rerr err)) := by
  let f := AppUnit (Var_local .None (mlit "f"))
  have g : env_rel ((compile_exp c f).1+1) ⟨[(mlit "f",x)]⟩ ⟨[(mlit "f",y)]⟩ :=
    flatEnv (ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => xy,ALOOKUP_rel_empty _ _⟩)
  have q := simOne.mp ih c g st (Nat.lt_succ_self _)
  have same : (compile_exp c (AppUnit (Var_local .None (mlit "f")))).2.2 = f := by
    simp [f,AppUnit,compile_exp,compile_exps,REVERSE]
  rw [same] at q
  unfold f at q
  generalize h : evaluate ⟨[(mlit "f",x)]⟩ s [AppUnit (Var_local .None (mlit "f"))] = z at q ⊢
  obtain ⟨u,z⟩ := z
  cases z with
  | Rerr e =>
    by_cases bad : e = Rabort Rtype_error
    · subst e; exact pairBad
    obtain ⟨w,e',hr,sw,a⟩ := simErr q bad
    rw [a]
    exact pairExc sw hr
  | Rval zs =>
    obtain ⟨w,r',hr,sw,a⟩ := q (by simp)
    cases r' <;> simp only [result_rel] at hr <;> try contradiction
    simp only [a]
    cases d : update_thunk vs u.refs zs with
    | none => exact pairBad
    | some refs =>
      obtain ⟨refs',d',st'⟩ := flatUpdate sw r hr d
      rw [d']
      exact pairVal st' hr

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem flatInd (c : config) :
    (∀ m (s : state κ φ) xs, flatSim c m s xs) ∧ (∀ s : state κ φ, ∀ d, flatDSim c s d) ∧
    ∀ s : state κ φ, ∀ ds, flatDsSim c s ds := by
  apply flatSem.evaluate_ind
  obtain ⟨en,el,eli,er,eh,ecn,ecs,evr,ef,ea,ei,em,elet,erec,et,ed,edn,edc⟩ :=
    flatSem.evaluate_def (κ := κ) (φ := φ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro m s cfg N m' t g st l
    simp only [compile_exps,en]
    exact pairVal st True.intro
  · intro m s x y xs ih cfg N m' t g st l
    rw [compile_exps] at l ⊢
    simp only [mxLT] at l
    have eq : (compile_exps cfg (y::xs)).2.2 =
        (compile_exp cfg y).2.2 :: (compile_exps cfg xs).2.2 := by rw [compile_exps]
    simp only [eq,el]
    generalize h : evaluate m s [x] = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih.2 cfg g st l.1
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simHead (cfg := cfg) ih.2 g st l.1 h
      simp only [a,← eq]
      have i := ih.1 u _ vs ⟨h,rfl⟩
      generalize k : evaluate m u (y::xs) = z
      obtain ⟨p,z⟩ := z
      cases z with
      | Rval zs =>
        obtain ⟨w',ys',r',sw',a'⟩ := simVal (cfg := cfg) i g sw l.2 k
        rw [a']
        exact pairVal sw' ⟨r,r'⟩
      | Rerr e =>
        by_cases bad : e = Rabort Rtype_error
        · subst e; exact pairBad
        have q := i cfg g sw l.2
        rw [k] at q
        obtain ⟨w',e',r',sw',a'⟩ := simErr q bad
        rw [a']
        exact pairExc sw' r'
  · intro m s tr lit
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,eli]
    exact pairOne st (.basic rfl rfl (by simp [v_container_xs,LENGTH]))
  · intro m s tr x ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,er] at l ⊢
    cases h : evaluate m s [x] with
    | mk u z =>
      cases z with
      | Rval vs =>
        obtain ⟨w,ys,r,sw,a⟩ := simHead (cfg := cfg) ih g st l h
        rw [a]
        exact pairExc sw r
      | Rerr e =>
        by_cases bad : e = Rabort Rtype_error
        · subst e; exact pairBad
        have q := simOne.mp ih cfg g st l
        rw [h] at q
        obtain ⟨w,e',r,sw,a⟩ := simErr q bad
        rw [a]
        exact pairExc sw r
  · intro m s tr x ps ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,MAX_ADD_LESS,eh] at l ⊢
    let k := MAX (compile_exp cfg x).1 (compile_match cfg ps).1 + 2
    have lk : k < N := MAX_ADD_LESS _ _ _ _ |>.mpr l
    have j : (compile_match cfg ps).1 + 2 ≤ k := by
      unfold k MAX
      split <;> omega
    have lx : (compile_exp cfg x).1 < N := by omega
    generalize h : evaluate m s [x] = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      have q := simOne.mp ih.2 cfg g st lx
      rw [h] at q
      obtain ⟨w,z,r,sw,a⟩ := q (by simp)
      cases z <;> simp only [result_rel] at r <;> try contradiction
      rw [a]
      exact pairVal sw r
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih.2 cfg g st lx
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      cases e <;> cases e' <;> simp only [exc_rel] at r <;> try contradiction
      · rename_i b b'
        simp only [pmatch_rows,pmatch,pat_bindings,ALL_DISTINCT,List.cons_append,List.nil_append]
        refine flatRows cfg tr ps k (.Raise tr (.Var_local tr (enc_num_to_name k)))
          b _ _ g sw r lk j ?_ ?_
        · simp only [er,evr,ALOOKUP,if_true,HD]
          exact pairExc sw r
        · intro bs p e pm ad
          exact ih.1 u _ _ b _ bs _ p e ⟨h,rfl,rfl,pm,rfl,rfl,ad⟩
      · exact pairExc sw r
  · intro m s tr xs ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,ecn,REVERSE,List.reverse_reverse] at l ⊢
    generalize h : evaluate m s xs.reverse = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simVal (cfg := cfg) ih g st l h
      rw [a]
      obtain ⟨len,each⟩ := (relIdx _ _ _).mp (relRev r)
      exact pairOne sw (.basic ⟨_,rfl⟩ len each)
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := ih cfg g st l
      simp only [REVERSE,h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
  · intro m s tr cn xs ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,ecs,REVERSE,List.reverse_reverse] at l ⊢
    generalize h : evaluate m s xs.reverse = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simVal (cfg := cfg) ih g st l h
      rw [a]
      obtain ⟨len,each⟩ := (relIdx _ _ _).mp (relRev r)
      exact pairOne sw (.basic ⟨_,rfl⟩ len each)
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := ih cfg g st l
      simp only [REVERSE,h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
  · intro m s tr n
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,evr] at l ⊢
    have v := env_rel_ALOOKUP _ _ _ n ⟨g,l⟩
    cases h : ALOOKUP m.v n
    · exact pairBad
    cases k : ALOOKUP m'.v n <;> simp [h,k,OPTREL] at v
    exact pairOne st v
  · intro m s tr n x
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,ef] at l ⊢
    exact pairOne st (.closure g l)
  · intro m s tr op xs ih
    obtain ⟨iop,iev,ith,ih⟩ := ih
    rw [simOne]
    intro cfg N m' t g st l
    rw [compile_exp.eq_def] at l ⊢
    simp only [ea,REVERSE,List.reverse_reverse] at l ⊢
    generalize h : evaluate m s xs.reverse = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := ih cfg g st l
      simp only [REVERSE,h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simVal (cfg := cfg) ih g st l h
      simp only [a]
      by_cases ho : op = Src Opapp
      · rw [if_pos ho,if_pos ho]
        cases d : do_opapp vs.reverse with
        | none => exact pairBad
        | some z =>
          obtain ⟨env,e⟩ := z
          obtain ⟨i,sg,y,env',cfg',ce,ge,de⟩ := do_opapp_thm_REVERSE _ _ _ _ ⟨d,r⟩
          simp only [REVERSE] at de
          simp only [de,sw.1]
          split
          · exact pairTimeout sw
          · rename_i clk
            have q := simOne.mp (iop u _ vs _ env e ⟨h,rfl,ho,d,rfl,clk⟩) cfg' ge
              (state_rel_dec_clock _ _ _ sw) (by rw [ce]; exact Nat.lt_succ_self i)
            rw [ce] at q
            exact q
      rw [if_neg ho,if_neg ho]
      by_cases he : op = Src Eval
      · rw [if_pos he,if_pos he]
        cases d : do_eval vs.reverse u.eval_config with
        | none => exact pairBad
        | some z =>
          obtain ⟨ds,ec,rv⟩ := z
          obtain ⟨rv',ds',ec',d',st',rr,rfl⟩ := do_eval_thm _ _ _ _ _ _ _ _
            ⟨d,sw,relRev r⟩
          simp only [REVERSE] at d'
          simp only [d',show w.clock = 0 ↔ u.clock = 0 by rw [sw.1]]
          split
          · exact pairTimeout st'
          · rename_i clk
            have q := iev u _ vs _ ds _ ec rv _ ⟨h,rfl,ho,he,d,rfl,rfl,rfl,clk⟩
            exact flatReturn rr (q c (state_rel_dec_clock _ _ _ st'))
      rw [if_neg he,if_neg he]
      by_cases hf : op = Src (ThunkOp ForceThunk)
      · rw [if_pos hf,if_pos hf]
        cases d : dest_thunk vs u.refs with
        | BadRef | NotThunk => exact pairBad
        | IsThunk mode x =>
          obtain ⟨y,xy,d'⟩ := flatDest sw r d
          rw [d']
          cases mode with
          | Evaluated => exact pairOne sw xy
          | NotEvaluated =>
            exact flatForce r xy sw (ith u _ vs _ x ⟨h,rfl,ho,he,hf,d,rfl⟩)
      rw [if_neg hf,if_neg hf]
      cases d : do_app u op vs.reverse with
      | none => exact pairBad
      | some z =>
        obtain ⟨p,r₀⟩ := z
        obtain ⟨p',r₁,rr,sp,d'⟩ := do_app_thm_REVERSE _ _ _ _ _ _ _ _ ⟨d,sw,r⟩
        simp only [REVERSE] at d'
        rw [d']
        cases r₀ <;> cases r₁ <;> simp only [result_rel] at rr <;> try contradiction
        · exact pairOne sp rr
        · exact pairExc sp rr
  · intro m s tr x y z ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,evaluate_SmartIf,ei,mxLT] at l ⊢
    generalize h : evaluate m s [x] = q
    obtain ⟨u,q⟩ := q
    cases q with
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih.2 cfg g st l.1
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simHead (cfg := cfg) ih.2 g st l.1 h
      simp only [a]
      cases d : do_if (HD vs) y z with
      | none => exact pairBad
      | some e =>
        have i := ih.1 u _ vs e ⟨h,rfl,d⟩
        obtain ⟨b,f⟩ := do_if_helper _ _ _ _ _ ⟨d,r⟩
        simp only [do_if,b,f] at d ⊢
        split at d
        · rename_i ty
          cases d
          rw [if_pos ty]
          exact simOne.mp i cfg g sw l.2.1
        · rename_i ty
          split at d <;> try contradiction
          rename_i tz
          cases d
          rw [if_neg ty,if_pos tz]
          exact simOne.mp i cfg g sw l.2.2
  · intro m s tr x ps ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,MAX_ADD_LESS,em,elet] at l ⊢
    let k := MAX (compile_exp cfg x).1 (compile_match cfg ps).1 + 2
    have lk : k < N := MAX_ADD_LESS _ _ _ _ |>.mpr l
    have j : (compile_match cfg ps).1 + 2 ≤ k := by
      unfold k MAX
      split <;> omega
    have lx : (compile_exp cfg x).1 < N := by omega
    generalize h : evaluate m s [x] = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih.2 cfg g st lx
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simHead (cfg := cfg) ih.2 g st lx h
      simp only [a,opt_bind]
      refine flatRows cfg tr ps k (.Raise tr (.Con tr (some (bind_tag,none)) []))
        bind_exn_v _ _ g sw r lk j ?_ ?_
      · simp only [er,ecs,REVERSE,List.reverse_nil,en,HD]
        exact pairExc sw (show v_rel bind_exn_v bind_exn_v from
          .basic ⟨[],rfl⟩ rfl (by simp [bind_exn_v,v_container_xs,LENGTH]))
      · intro bs p e pm ad
        exact ih.1 u _ vs _ bs _ p e ⟨h,rfl,pm,rfl,rfl,ad⟩
  · intro m s tr n x y ih
    rw [simOne]
    intro cfg N m' t g st l
    rw [compile_exp.eq_def] at l ⊢
    simp only [elet,mxLT] at l ⊢
    generalize h : evaluate m s [x] = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simHead (cfg := cfg) ih.2 g st l.1 h
      rw [a]
      refine simOne.mp (ih.1 u _ vs ⟨h,rfl⟩) cfg ?_ sw l.2.1
      cases n
      · exact g
      · exact flatEnv (ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => r,
          fun _ j => env_rel_ALOOKUP _ _ _ _ ⟨g,j⟩⟩)
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih.2 cfg g st l.1
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
  · intro a s tr fs x ih
    rw [simOne]
    intro cfg N b t h st lim
    simp only [compile_exp,erec,MAP,List.map_map,Function.comp_def,mxLT] at lim ⊢
    split
    · rename_i d
      have l : EVERY (fun q => (compile_exp cfg q.2.2).1 < N) fs := by
        apply allMem.mpr
        intro q hq
        exact allMem.mp ((MAX_LIST_LESS_EVERY _ _).mp lim.2).2 _ (List.mem_map_of_mem hq)
      refine simOne.mp (ih d) cfg (flatEnv ?_) st lim.1
      let F := fun q : varN × varN × exp => (q.1,q.2.1,(compile_exp cfg q.2.2).2.2)
      have aux (gs : List (varN × varN × exp)) : nv_rel N
          (FOLDR (fun q zs => (q.1,Recclosure a fs q.1)::zs) a.v gs)
          (FOLDR (fun q zs => (q.1,Recclosure b (MAP F fs) q.1)::zs) b.v (MAP F gs)) := by
        induction gs with
        | nil => exact fun _ j => env_rel_ALOOKUP _ _ _ _ ⟨h,j⟩
        | cons q gs ih =>
          exact ALOOKUP_rel_cons _ _ _ _ _ _ _ ⟨fun _ => .recclosure h l,ih⟩
      exact aux fs
    · exact pairBad
  · intro m s tr x ih
    rw [simOne]
    intro cfg N m' t g st l
    simp only [compile_exp,et] at l ⊢
    generalize h : evaluate m s [x] = z
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      obtain ⟨w,ys,r,sw,a⟩ := simVal (cfg := cfg) ih g st
        (by simp only [compile_exps,mxLT]; exact ⟨l,by omega⟩) h
      simp only [compile_exps] at a
      simp only [a,sw.1]
      split
      · exact pairTimeout sw
      · exact pairVal (state_rel_dec_clock _ _ _ sw) r
    | Rerr e =>
      by_cases bad : e = Rabort Rtype_error
      · subst e; exact pairBad
      have q := simOne.mp ih cfg g st l
      rw [h] at q
      obtain ⟨w,e',r,sw,a⟩ := simErr q bad
      rw [a]
      exact pairExc sw r
  · intro s d ih cfg t st
    rw [ed,ed]
    have q := simOne.mp ih cfg (flatEmpty (N := (compile_exp cfg d).1+1)) st (Nat.lt_succ_self _)
    generalize h : evaluate ⟨[]⟩ s [d] = z at q ⊢
    obtain ⟨u,z⟩ := z
    cases z with
    | Rval vs =>
      obtain ⟨w,r,rr,sw,a⟩ := q (by simp)
      cases r <;> simp only [result_rel] at rr <;> try contradiction
      simp only [compile_dec,a]
      split
      · rename_i e
        subst vs
        rename_i ys
        rcases ys with _|⟨y,_|⟨z,zs⟩⟩ <;> simp [LIST_REL] at rr
        obtain ⟨ys,rfl,l⟩ := Aux.M4PartA.con_eq flat_patternProof.simple_val_rel rr
        cases ys <;> simp [LIST_REL] at l
        rw [if_pos (show [Conv none []] = [Unitv] from rfl)]
        exact fun _ => ⟨w,none,rfl,True.intro,sw⟩
      · exact fun ne => False.elim (ne rfl)
    | Rerr e =>
      intro ne
      obtain ⟨w,e',r,sw,a⟩ := simErr q (by intro eq; apply ne; simp [eq])
      exact ⟨w,some e',by simp only [compile_dec,a],r,sw⟩
  · intro s cfg t st
    simp only [MAP,List.map_nil,edn]
    exact fun _ => ⟨t,none,rfl,True.intro,st⟩
  · intro s d ds ih cfg t st
    simp only [MAP,List.map_cons,edc]
    have q := ih.2 cfg st
    generalize h : evaluate_dec s d = z at q ⊢
    obtain ⟨u,z⟩ := z
    cases z with
    | none =>
      obtain ⟨w,r,a,rr,sw⟩ := q (by simp)
      cases r <;> simp only [OPTREL] at rr <;> try contradiction
      rw [a]
      exact ih.1 u _ ⟨h,rfl⟩ cfg sw
    | some e =>
      intro ne
      obtain ⟨w,r,a,rr,sw⟩ := q ne
      cases r <;> simp only [OPTREL] at rr <;> try contradiction
      exact ⟨w,some _,by rw [a],rr,sw⟩

end Aux.M9PartD

namespace flat_patternProof
open _root_.Aux.M9PartD
open HOL misc flatLang flat_pattern flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error Rval store_v)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (!env1 ^s1 xs t1 r1 i sg ys N env2 s2 cfg.
    evaluate env1 s1 xs = (t1, r1) /\
    compile_exps cfg xs = (i, sg, ys) /\
    env_rel N env1 env2 /\ state_rel s_cfg s1 s2 /\ i < N /\
    r1 <> Rerr (Rabort Rtype_error)
    ==>
    ?t2 r2.
      result_rel (LIST_REL v_rel) v_rel r1 r2 /\
      state_rel s_cfg t1 t2 /\
      evaluate env2 s2 ys = (t2, r2)
  ) /\
  (!^s1 decs s2 t1 cfg decs' res.
    evaluate_decs s1 decs = (t1, res) /\
    decs' = MAP (compile_dec cfg) decs /\
    state_rel s_cfg s1 s2 /\
    res <> SOME (Rabort Rtype_error)
    ==>
    ?t2 res'.
      evaluate_decs s2 decs' = (t2, res') /\
      OPTREL (exc_rel v_rel) res res' /\
      state_rel s_cfg t1 t2
  ) -/
theorem compile_exps_evaluate {κ φ : Type} (s_cfg : config) :
    (∀ env1 (s1 : state κ φ) xs t1 r1 i sg ys N env2 s2 cfg,
      evaluate env1 s1 xs = (t1, r1) ∧
      compile_exps cfg xs = (i, sg, ys) ∧
      env_rel N env1 env2 ∧ state_rel s_cfg s1 s2 ∧ i < N ∧
      r1 ≠ .Rerr (.Rabort .Rtype_error) →
      ∃ t2 r2,
        semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel r1 r2 ∧
        state_rel s_cfg t1 t2 ∧
        evaluate env2 s2 ys = (t2, r2)) ∧
    (∀ (s1 : state κ φ) decs s2 t1 cfg decs' res,
      evaluate_decs s1 decs = (t1, res) ∧
      decs' = MAP (compile_dec cfg) decs ∧
      state_rel s_cfg s1 s2 ∧
      res ≠ some (.Rabort .Rtype_error) →
      ∃ t2 res',
        evaluate_decs s2 decs' = (t2, res') ∧
        OPTREL (semanticPrimitivesProps.exc_rel v_rel) res res' ∧
        state_rel s_cfg t1 t2) := by
  obtain ⟨ex,_,ds⟩ := flatInd (κ := κ) (φ := φ) s_cfg
  constructor
  · rintro m s xs u r i sg ys N m' t cfg ⟨ev,ce,g,st,l,ne⟩
    have q := ex m s xs cfg g st (by rw [ce]; exact l)
    rw [ev,ce] at q
    exact q ne
  · rintro s xs t u cfg ys r ⟨ev,rfl,st,ne⟩
    have q := ds s xs cfg st
    rw [ev] at q
    exact q ne

/- HOL4: install_conf_rel cfg ic1 ic2 ==>
  eval_sim ffi pe prog prog' ic1 ic2
    (\decs decs'. MAP (compile_dec cfg2) decs = decs') F -/
theorem compile_decs_eval_sim {κ φ : Type} (cfg cfg2 : config) (ic1 ic2 : install_config κ)
    (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (prog prog' : List exp) :
    install_conf_rel cfg ic1 ic2 →
    eval_sim ffi pe prog prog' ic1 ic2
      (fun decs decs' => MAP (compile_dec cfg2) decs = decs') False := by
  intro h k r u
  rintro ⟨ev,err,eq⟩
  obtain ⟨w,b,g,u',s⟩ := (compile_exps_evaluate (κ := κ) (φ := φ) cfg).2
    _ _ _ _ cfg2 prog' r ⟨ev,eq.symm,state_rel_initial_state _ _ _ _ _ _ h,err.resolve_left id⟩
  refine ⟨0,b,w,g,s.2.2.1.symm,?_⟩
  rcases r with _|(_|_) <;> rcases b with _|(_|_) <;>
    simp_all [OPTREL,semanticPrimitivesProps.exc_rel]

/- HOL4: install_conf_rel cfg ic1 ic2 /\
  semantics ic1 ffi pe prog <> Fail ==>
  semantics ic1 ffi pe prog =
  semantics ic2 ffi pe (MAP (compile_dec cfg1) prog) -/
theorem compile_decs_semantics {κ φ : Type} (cfg cfg1 : config) (ic1 ic2 : install_config κ)
    (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (prog : List exp) :
    install_conf_rel cfg ic1 ic2 ∧ flatSem.semantics ic1 ffi pe prog ≠ .Fail →
    flatSem.semantics ic1 ffi pe prog =
    flatSem.semantics ic2 ffi pe (MAP (compile_dec cfg1) prog) := by
  intro h
  exact IMP_semantics_eq ffi pe _ _ _ _ _ ⟨compile_decs_eval_sim cfg cfg1 ic1 ic2 ffi pe prog _ h.1,h.2⟩ rfl

/- HOL4: !p exp. set_globals exp = {||} ==>
  set_globals (decode_pos t exp p) = {||} -/
theorem set_globals_decode_pos (t : backend_common.tra) :
    ∀ p e, set_globals e = EMPTY_BAG → set_globals (decode_pos t e p) = EMPTY_BAG := by
  intro pos
  induction pos with
  | EmptyPos => exact fun _ h => h
  | Pos i pos ih =>
    intro e h
    rw [decode_pos]
    apply ih
    simp [set_globals,elist_globals,op_gbag,emptyUnion,h]

/- HOL4: set_globals exp = {||} ==>
  set_globals (decode_test t d exp) = {||} -/
theorem set_globals_decode_test (t : backend_common.tra) (d : pattern_semantics.dTest) (e : exp) :
    set_globals e = EMPTY_BAG → set_globals (decode_test t d e) = EMPTY_BAG := by
  intro h
  cases d <;> simp [decode_test,set_globals,elist_globals,op_gbag,emptyUnion,h]

/- HOL4: set_globals exp = {||} ==>
  set_globals (decode_guard t exp gd) = {||} -/
theorem set_globals_decode_guard (t : backend_common.tra) (e : exp) (gd : pattern_semantics.dGuard) :
    set_globals e = EMPTY_BAG → set_globals (decode_guard t e gd) = EMPTY_BAG := by
  intro h
  induction gd with
  | PosTest pos test => exact set_globals_decode_test t _ _ (set_globals_decode_pos t pos e h)
  | _ =>
    simp only [decode_guard]
    try rw [SmartIf_thm]
    (try (repeat' split)) <;> simp [flatLang.Bool,set_globals,elist_globals,op_gbag,emptyUnion, *]

/- HOL4: set_globals x = {||} /\ set_globals dflt = {||} /\
  EVERY (\y. set_globals y = {||}) (toList br_spt) ==>
  set_globals (decode_dtree t br_spt x dflt dtree) = {||} -/
theorem set_globals_decode_dtree_empty (t : backend_common.tra) (br_spt : spt exp) (x dflt : exp)
    (dtree : pattern_semantics.dTree) :
    set_globals x = EMPTY_BAG ∧ set_globals dflt = EMPTY_BAG ∧
    EVERY (fun y => set_globals y = EMPTY_BAG) (sptree.toList br_spt) →
    set_globals (decode_dtree t br_spt x dflt dtree) = EMPTY_BAG := by
  rintro ⟨h,k,f⟩
  induction dtree with
  | Leaf n =>
    rw [decode_dtree]
    split
    · rename_i br e
      exact allMem.mp f br ((Aux.mem_toList _ _).mpr ⟨n,e⟩)
    · exact k
  | Fail => exact k
  | TypeFail => simp [decode_dtree,set_globals]
  | If guard _ _ ih1 ih2 =>
    have j := set_globals_decode_guard t x (simp_guard guard) h
    simp only [decode_dtree]
    split
    · exact ih1
    split
    · exact ih2
    rw [SmartIf_thm]
    (repeat' split) <;> simp [set_globals,elist_globals,op_gbag,emptyUnion,j,ih1,ih2]

/- HOL4: !f. (!x v. MEM x xs ==> f (g x v) = f v) ==>
  f (FOLDR g v xs) = f v -/
theorem inv_on_FOLDR {α β γ : Type} (xs : List α) (g : α → β → β) (v : β) :
    ∀ f : β → γ, (∀ x v, MEM x xs → f (g x v) = f v) → f (FOLDR g v xs) = f v := by
  intro f h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [FOLDR,List.foldr_cons,h _ _ List.mem_cons_self]
    exact ih fun y b m => h y b (List.mem_cons_of_mem _ m)

/- HOL4: !t i n_bindings exp.
  EVERY (\(_, _, v_exp). set_globals v_exp = {||}) n_bindings ==>
  set_globals (SND (compile_pat_bindings t i n_bindings exp)) =
  set_globals exp -/
theorem set_globals_compile_pat_bindings :
    ∀ t i n_bindings e,
      EVERY (fun q => set_globals q.2.2 = EMPTY_BAG) n_bindings →
      set_globals (compile_pat_bindings t i n_bindings e).2 = set_globals e := by
  exact noEffectsBindings

/- HOL4: !t xs. EVERY (\v. set_globals (SND v) = {||}) xs ==>
  set_globals (naive_pattern_match t xs) = {||} -/
theorem set_globals_naive_pattern_match :
    ∀ t xs, EVERY (fun v => set_globals v.2 = EMPTY_BAG) xs →
      set_globals (naive_pattern_match t xs) = EMPTY_BAG := by
  intro t xs h
  apply preserveNaive (fun x => set_globals x = EMPTY_BAG)
  · intro b; simp [flatLang.Bool,set_globals,elist_globals]
  · intro j x k; simp [set_globals,elist_globals,op_gbag,emptyLeft,k]
  · intro l x k; simp [set_globals,elist_globals,op_gbag,emptyLeft,k]
  · intro i n x k; simp [set_globals,elist_globals,op_gbag,emptyLeft,k]
  · intro a b c ha hb hc
    rw [SmartIf_thm]
    (repeat' split) <;> simp [set_globals,elist_globals,op_gbag,emptyLeft,ha,hb,hc]
  · exact h

/- HOL4: set_globals x = {||} ==>
  (set_globals (naive_pattern_matches t x ps dflt)) ≤
  (elist_globals (dflt :: MAP SND ps)) -/
theorem set_globals_naive_pattern_matches (t : backend_common.tra) (x : exp) (ps : List (pat × exp))
    (dflt : exp) :
    set_globals x = EMPTY_BAG →
    SUB_BAG (set_globals (naive_pattern_matches t x ps dflt))
      (elist_globals (dflt :: MAP Prod.snd ps)) := by
  intro hx
  induction ps with
  | nil =>
    rw [naive_pattern_matches,MAP,List.map_nil,elist_globals,elist_globals]
    exact fun _ _ h => h
  | cons q ps ih =>
    obtain ⟨p,y⟩ := q
    have test := set_globals_naive_pattern_match t [(p,x)] ⟨hx,True.intro⟩
    intro a n
    have le := ih a _ (Nat.le_refl _)
    simp only [MAP,List.map_cons,elist_globals,BAG_INN,BAG_UNION,ge_iff_le] at le ⊢
    rw [naive_pattern_matches,SmartIf_thm]
    (repeat' split) <;> (try simp only [set_globals,test,BAG_UNION,EMPTY_BAG]) <;> omega

/- HOL4: set (toList (fromList xs)) = set xs -/
theorem set_toList_fromList {α : Type} (xs : List α) :
    LIST_TO_SET (sptree.toList (sptree.fromList xs)) = LIST_TO_SET xs := by
  funext x
  apply propext
  simp only [LIST_TO_SET, Aux.mem_toList, Aux.lookup_fromList]
  exact List.mem_iff_getElem?.symm

/- HOL4: (~ naive ==> elist_globals (dflt :: MAP SND ps) = {||}) /\
  set_globals x = {||} ==>
  set_globals (compile_pats cfg naive t N x dflt ps) ≤
  elist_globals (dflt :: MAP SND ps) -/
theorem set_globals_compile_pats (cfg : config) (naive : Prop) (t : backend_common.tra) (N : Nat)
    (x dflt : exp) (ps : List (pat × exp)) :
    (¬ naive → elist_globals (dflt :: MAP Prod.snd ps) = EMPTY_BAG) ∧ set_globals x = EMPTY_BAG →
    SUB_BAG (set_globals (compile_pats cfg naive t N x dflt ps))
      (elist_globals (dflt :: MAP Prod.snd ps)) := by
  rintro ⟨h,hx⟩
  have branch (q : pat × exp) : set_globals (compile_pat_rhs t N x q) = set_globals q.2 :=
    set_globals_compile_pat_bindings _ _ _ _ ⟨hx,True.intro⟩
  unfold compile_pats
  dsimp only
  split
  · have g := set_globals_naive_pattern_matches t x (ZIP (MAP Prod.fst ps, MAP (compile_pat_rhs t N x) ps)) dflt hx
    rw [zipRhs] at g
    have e : elist_globals (MAP (compile_pat_rhs t N x) ps) = elist_globals (MAP Prod.snd ps) := by
      clear g h
      induction ps with
      | nil => rfl
      | cons q ps ih => simp only [MAP,List.map_cons,elist_globals,branch] at *; rw [ih]
    rw [elist_globals,e] at g
    rw [elist_globals]
    exact g
  · rename_i hn
    have g := (elist_globals_eq_empty _).mp (h hn)
    have e : EVERY (fun y => set_globals y = EMPTY_BAG) (sptree.toList (sptree.fromList
        (MAP (compile_pat_rhs t N x) ps))) := by
      apply allMem.mpr
      intro y m
      change LIST_TO_SET _ y at m
      rw [set_toList_fromList] at m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      rw [branch]
      exact g q.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,mq,rfl⟩))
    rw [set_globals_decode_dtree_empty _ _ _ _ _ ⟨hx,g _ List.mem_cons_self,e⟩,h hn]
    exact fun _ _ => id

/- HOL4: x ≤ y ∧ x' ≤ y' ⇒
  x ⊎ x' ≤ y ⊎ y' -/
theorem SUB_BAG_2 {α : Type} (x y x' y' : bag α) :
    SUB_BAG x y ∧ SUB_BAG x' y' → SUB_BAG (BAG_UNION x x') (BAG_UNION y y') := by
  rintro ⟨h,k⟩ a n g
  have i := h a (x a) (by exact Nat.le_refl _)
  have j := k a (x' a) (by exact Nat.le_refl _)
  exact Nat.le_trans g (Nat.add_le_add i j)

/- HOL4: (!cfg exp N sg exp'. compile_exp cfg exp = (N, sg, exp')
  ==>
  set_globals exp' ≤ set_globals exp)
  /\
  (!cfg exps N sg exps'. compile_exps cfg exps = (N, sg, exps')
  ==>
  elist_globals exps' ≤ elist_globals exps)
  /\
  (!cfg m N sg m'. compile_match cfg m = (N, sg, m')
  ==>
  elist_globals (MAP SND m') ≤ elist_globals (MAP SND m)) -/
theorem compile_exp_set_globals :
    (∀ cfg e N sg exp', compile_exp cfg e = (N, sg, exp') →
      SUB_BAG (set_globals exp') (set_globals e)) ∧
    (∀ cfg exps N sg exps', compile_exps cfg exps = (N, sg, exps') →
      SUB_BAG (elist_globals exps') (elist_globals exps)) ∧
    (∀ cfg m N sg m', compile_match cfg m = (N, sg, m') →
      SUB_BAG (elist_globals (MAP Prod.snd m')) (elist_globals (MAP Prod.snd m))) := by
  have go (cfg : config) : ∀ e, SUB_BAG (set_globals (compile_dec cfg e)) (set_globals e) := by
    apply byExpSize
    intro x ih
    have seq (xs : List exp) (k : sizeOf xs < sizeOf x) :
        SUB_BAG (elist_globals (REVERSE (compile_exps cfg (REVERSE xs)).2.2)) (elist_globals xs) := by
      rw [mapExps]
      have g := subMapGlobals (compile_dec cfg) id xs (fun a m => ih a (by hol_decr))
      simpa [MAP,REVERSE,List.map_reverse] using g
    have pats (t : backend_common.tra) (ps : List (pat × exp)) (k : sizeOf ps < sizeOf x)
        (N : Nat) (v d : exp) (hv : set_globals v = EMPTY_BAG) (hd : set_globals d = EMPTY_BAG) :
        SUB_BAG (set_globals (compile_pats cfg (compile_match cfg ps).2.1 t N v d
          (compile_match cfg ps).2.2)) (elist_globals (MAP Prod.snd ps)) := by
      have le : SUB_BAG (elist_globals (MAP Prod.snd (compile_match cfg ps).2.2))
          (elist_globals (MAP Prod.snd ps)) := by
        rw [mapMatch]
        simp only [MAP,List.map_map]
        apply subMapGlobals
        intro a m
        exact ih _ (by hol_decr)
      rw [subPoint] at le
      have eq : elist_globals (d :: MAP Prod.snd (compile_match cfg ps).2.2) =
          elist_globals (MAP Prod.snd (compile_match cfg ps).2.2) := by rw [elist_globals,hd,emptyLeft]
      have h := set_globals_compile_pats cfg (compile_match cfg ps).2.1 t N v d
        (compile_match cfg ps).2.2 ⟨by
          intro nf
          have e := Classical.byContradiction fun g =>
            nf ((compile_exp_set_globals_FST_SND.2.2 cfg ps).mpr g)
          rw [eq]
          funext i
          exact Nat.eq_zero_of_le_zero (by simpa [e,EMPTY_BAG] using le i),hv⟩
      rw [eq,subPoint] at h
      exact (subPoint _ _).mpr fun i => Nat.le_trans (h i) (le i)
    unfold compile_dec
    cases x with
    | Lit | Var_local => rw [compile_exp]; exact fun _ _ => id
    | Raise _ a | Tick _ a | Fun _ _ a =>
      simp only [compile_exp,set_globals]
      exact ih a (by hol_decr)
    | Con t id xs =>
      simp only [compile_exp,set_globals]
      exact seq xs (by hol_decr)
    | App t op xs =>
      simp only [compile_exp,set_globals]
      exact SUB_BAG_2 _ _ _ _ ⟨seq xs (by hol_decr),fun _ _ => id⟩
    | Let t n a b =>
      cases n <;> simp only [compile_exp,set_globals]
      all_goals exact SUB_BAG_2 _ _ _ _ ⟨ih a (by hol_decr),ih b (by hol_decr)⟩
    | Letrec t fs a =>
      simp only [compile_exp,set_globals,MAP,List.map_map,Function.comp_def]
      refine SUB_BAG_2 _ _ _ _ ⟨ih a (by hol_decr),?_⟩
      apply subMapGlobals
      intro q m
      exact ih _ (by hol_decr)
    | Handle t a ps | Mat t a ps =>
      simp only [compile_exp,set_globals,MAP,List.map_cons,List.map_nil,elist_globals,emptyRight]
      refine SUB_BAG_2 _ _ _ _ ⟨ih a (by hol_decr),?_⟩
      apply pats t ps (by hol_decr) <;> simp [set_globals,elist_globals]
    | If t a b c =>
      have ha := (subPoint _ _).mp (ih a (by hol_decr))
      have hb := (subPoint _ _).mp (ih b (by hol_decr))
      have hc := (subPoint _ _).mp (ih c (by hol_decr))
      rw [subPoint]
      intro i
      specialize ha i; specialize hb i; specialize hc i
      unfold compile_dec at ha hb hc
      simp only [compile_exp,SmartIf_thm,set_globals,BAG_UNION]
      (repeat' split)
      · exact Nat.le_trans hb (by omega)
      · exact Nat.le_trans hc (by omega)
      · simp only [set_globals,BAG_UNION]
        exact Nat.add_le_add (Nat.add_le_add ha hb) hc
  refine ⟨?_,?_,?_⟩
  · intro cfg x i sg y h
    simpa only [compile_dec,h] using go cfg x
  · intro cfg xs i sg ys h
    have g := subMapGlobals (compile_dec cfg) id xs (fun a _ => go cfg a)
    have e := mapExps cfg xs
    rw [h] at e
    simpa [← e,MAP] using g
  · intro cfg xs i sg ys h
    have g := subMapGlobals (compile_dec cfg) id (MAP Prod.snd xs) (fun a _ => go cfg a)
    have e := mapMatch cfg xs
    rw [h] at e
    rw [← e] at g
    simpa [MAP] using g

/- HOL4: FST = (\(a, b). a) /\ SND = (\(a, b). b) -/
theorem FST_SND_EQ_CASE {α β γ δ : Type} :
    (Prod.fst : α × β → α) = (fun (a, _b) => a) ∧
    (Prod.snd : γ × δ → δ) = (fun (_a, b) => b) := by
  exact ⟨rfl,rfl⟩

/- HOL4: !decs.
  elist_globals (MAP (compile_dec cfg) decs) ≤
  elist_globals decs -/
theorem compile_decs_elist_globals (cfg : config) :
    ∀ decs, SUB_BAG (elist_globals (MAP (compile_dec cfg) decs)) (elist_globals decs) := by
  intro decs
  induction decs with
  | nil => exact fun _ _ => id
  | cons x xs ih =>
    simp only [MAP,List.map_cons,elist_globals]
    exact SUB_BAG_2 _ _ _ _ ⟨compile_exp_set_globals.1 cfg x _ _ _ rfl,ih⟩

/- HOL4: !p exp. esgc_free exp ==>
  esgc_free (decode_pos t exp p) -/
theorem esgc_free_decode_pos (t : backend_common.tra) :
    ∀ p e, esgc_free e → esgc_free (decode_pos t e p) := by
  intro pos
  induction pos with
  | EmptyPos => exact fun _ h => h
  | Pos i pos ih =>
    intro e h
    rw [decode_pos]
    apply ih
    simp [esgc_free,h]

/- HOL4: esgc_free exp ==> esgc_free (decode_test t d exp) -/
theorem esgc_free_decode_test (t : backend_common.tra) (d : pattern_semantics.dTest) (e : exp) :
    esgc_free e → esgc_free (decode_test t d e) := by
  intro h
  cases d <;> simp [decode_test,esgc_free,h]

/- HOL4: esgc_free exp ==> esgc_free (decode_guard t exp gd) -/
theorem esgc_free_decode_guard (t : backend_common.tra) (e : exp) (gd : pattern_semantics.dGuard) :
    esgc_free e → esgc_free (decode_guard t e gd) := by
  intro h
  induction gd with
  | PosTest pos test => exact esgc_free_decode_test t _ _ (esgc_free_decode_pos t pos e h)
  | _ =>
    simp only [decode_guard]
    try rw [SmartIf_thm]
    (try (repeat' split)) <;> simp [flatLang.Bool,esgc_free, *]

/- HOL4: esgc_free v_exp /\ esgc_free dflt /\
  EVERY esgc_free (toList br_spt) ==>
  esgc_free (decode_dtree t br_spt v_exp dflt dtree) -/
theorem esgc_free_decode_dtree (t : backend_common.tra) (br_spt : spt exp) (v_exp dflt : exp)
    (dtree : pattern_semantics.dTree) :
    esgc_free v_exp ∧ esgc_free dflt ∧ EVERY esgc_free (sptree.toList br_spt) →
    esgc_free (decode_dtree t br_spt v_exp dflt dtree) := by
  rintro ⟨h,k,f⟩
  induction dtree with
  | Leaf n =>
    rw [decode_dtree]
    split
    · rename_i br e
      exact allMem.mp f br ((Aux.mem_toList _ _).mpr ⟨n,e⟩)
    · exact k
  | Fail => exact k
  | TypeFail => simp [decode_dtree,esgc_free]
  | If guard _ _ ih1 ih2 =>
    have j := esgc_free_decode_guard t v_exp (simp_guard guard) h
    simp only [decode_dtree]
    split
    · exact ih1
    split
    · exact ih2
    rw [SmartIf_thm]
    (repeat' split) <;> simp [esgc_free,j,ih1,ih2]

/- HOL4: !t i n_bindings exp.
  esgc_free exp /\
  EVERY (\(_, _, v_exp). esgc_free v_exp) n_bindings ==>
  esgc_free (SND (compile_pat_bindings t i n_bindings exp)) -/
theorem esgc_free_compile_pat_bindings :
    ∀ t i n_bindings e,
      esgc_free e ∧ EVERY (fun q => esgc_free q.2.2) n_bindings →
      esgc_free (compile_pat_bindings t i n_bindings e).2 := by
  rintro t i bs e ⟨he,h⟩
  refine preserveBindings esgc_free t ?_ ?_ ?_ i bs e he h
  · intro x; simp [esgc_free]
  · intro j x k; simp [esgc_free,k]
  · intro nm x e g k; rw [esgc_free]; exact ⟨g,k⟩

/- HOL4: !t xs. EVERY esgc_free (MAP SND xs) ==>
  esgc_free (naive_pattern_match t xs) -/
theorem esgc_free_naive_pattern_match :
    ∀ t xs, EVERY esgc_free (MAP Prod.snd xs) → esgc_free (naive_pattern_match t xs) := by
  intro t xs h
  apply preserveNaive esgc_free
  · intro b; simp [flatLang.Bool,esgc_free]
  · intro j x k; simp [esgc_free,k]
  · intro l x k; simp [esgc_free,k]
  · intro i n x k; simp [esgc_free,k]
  · intro a b c ha hb hc
    rw [SmartIf_thm]
    (repeat' split) <;> simp [esgc_free,ha,hb,hc]
  · simpa only [allMem,MAP,List.forall_mem_map] using h

/- HOL4: !t x xs dflt. EVERY esgc_free (x :: dflt :: MAP SND xs) ==>
  esgc_free (naive_pattern_matches t x xs dflt) -/
theorem esgc_free_naive_pattern_matches :
    ∀ t x xs dflt, EVERY esgc_free (x :: dflt :: MAP Prod.snd xs) →
      esgc_free (naive_pattern_matches t x xs dflt) := by
  intro t x xs dflt
  induction xs with
  | nil => exact fun h => h.2.1
  | cons a xs ih =>
    obtain ⟨pat,y⟩ := a
    intro h
    have k := esgc_free_naive_pattern_match t [(pat,x)] ⟨h.1,True.intro⟩
    have r := ih ⟨h.1,h.2.1,h.2.2.2⟩
    rw [naive_pattern_matches,SmartIf_thm]
    (repeat' split)
    · exact h.2.2.1
    · exact r
    · rw [esgc_free]; exact ⟨k,h.2.2.1,r⟩

/- HOL4: esgc_free dflt /\ EVERY esgc_free (MAP SND ps) ==>
  esgc_free (compile_pats cfg naive t N (Var_local t' nm) dflt ps) -/
theorem esgc_free_compile_pats (cfg : config) (naive : Prop) (t t' : backend_common.tra) (N : Nat)
    (nm : varN) (dflt : exp) (ps : List (pat × exp)) :
    esgc_free dflt ∧ EVERY esgc_free (MAP Prod.snd ps) →
    esgc_free (compile_pats cfg naive t N (.Var_local t' nm) dflt ps) := by
  rintro ⟨hd,hp⟩
  have hx : esgc_free (exp.Var_local t' nm) := by simp [esgc_free]
  have hb : EVERY esgc_free (MAP (compile_pat_rhs t N (exp.Var_local t' nm)) ps) := by
    simp only [allMem, MAP, List.forall_mem_map] at hp ⊢
    intro q m
    exact esgc_free_compile_pat_bindings _ _ _ _ ⟨hp q m,hx,True.intro⟩
  unfold compile_pats
  dsimp only
  split
  · apply esgc_free_naive_pattern_matches
    rw [zipRhs]
    exact ⟨hx,hd,hb⟩
  · apply esgc_free_decode_dtree
    refine ⟨hx,hd,allMem.mpr ?_⟩
    intro y m
    apply allMem.mp hb
    change LIST_TO_SET _ y at m ⊢
    rw [set_toList_fromList] at m
    exact m

/- HOL4: (!cfg exp N sg exp'. compile_exp cfg exp = (N, sg, exp') /\
  esgc_free exp
  ==>
  esgc_free exp')
  /\
  (!cfg exps N sg exps'. compile_exps cfg exps = (N, sg, exps') /\
  EVERY esgc_free exps
  ==>
  EVERY esgc_free exps')
  /\
  (!cfg m N sg m'. compile_match cfg m = (N, sg, m') /\
  EVERY (esgc_free o SND) m
  ==>
  EVERY (esgc_free o SND) m') -/
theorem compile_exp_esgc_free :
    (∀ cfg e N sg exp', compile_exp cfg e = (N, sg, exp') ∧ esgc_free e → esgc_free exp') ∧
    (∀ cfg exps N sg exps', compile_exps cfg exps = (N, sg, exps') ∧ EVERY esgc_free exps →
      EVERY esgc_free exps') ∧
    (∀ cfg m N sg m', compile_match cfg m = (N, sg, m') ∧ EVERY (esgc_free ∘ Prod.snd) m →
      EVERY (esgc_free ∘ Prod.snd) m') := by
  have empty (x : exp) (cfg : config) (h : set_globals x = EMPTY_BAG) :
      set_globals (compile_dec cfg x) = EMPTY_BAG := by
    have g := compile_exp_set_globals.1 cfg x _ _ _ rfl
    rw [subPoint,h] at g
    funext n
    exact Nat.eq_zero_of_le_zero (g n)
  have go (cfg : config) : ∀ e, esgc_free e → esgc_free (compile_dec cfg e) := by
    apply byExpSize
    intro x ih
    have rows (ps : List (pat × exp)) (k : sizeOf ps < sizeOf x)
        (h : ∀ q ∈ ps, esgc_free q.2) :
        EVERY esgc_free (MAP Prod.snd (compile_match cfg ps).2.2) := by
      rw [mapMatch,allMem]
      simp only [MAP,List.forall_mem_map]
      intro q m
      exact ih _ (by hol_decr) (h q m)
    intro h
    unfold compile_dec
    cases x with
    | Var_local | Lit => simp [compile_exp,esgc_free]
    | Raise _ a | Tick _ a =>
      simp only [compile_exp,esgc_free] at h ⊢
      exact ih a (by hol_decr) h
    | Fun _ _ a =>
      simp only [compile_exp,esgc_free] at h ⊢
      exact empty a cfg h
    | Con _ _ xs | App _ _ xs =>
      simp only [compile_exp,esgc_free,mapExps,MAP,REVERSE,List.mem_reverse,List.forall_mem_map] at h ⊢
      intro a m
      exact ih a (by hol_decr) (h a m)
    | Let t n a b =>
      cases n <;> simp only [compile_exp,esgc_free] at h ⊢
      all_goals exact ⟨ih a (by hol_decr) h.1,ih b (by hol_decr) h.2⟩
    | Handle t a ps | Mat t a ps =>
      simp only [compile_exp,esgc_free,List.mem_singleton,forall_eq] at h ⊢
      exact ⟨ih a (by hol_decr) h.1,esgc_free_compile_pats _ _ _ _ _ _ _ _
        ⟨by simp [esgc_free],rows ps (by hol_decr) h.2⟩⟩
    | Letrec t fs a =>
      simp only [compile_exp,esgc_free,elist_globals_eq_empty,MEM,MAP,
        List.forall_mem_map,Function.comp_apply] at h ⊢
      exact ⟨ih a (by hol_decr) h.1,fun q m => empty _ cfg (h.2 q m)⟩
    | If t a b c =>
      rw [esgc_free] at h
      have ha := ih a (by hol_decr) h.1
      have hb := ih b (by hol_decr) h.2.1
      have hc := ih c (by hol_decr) h.2.2
      simp only [compile_exp,SmartIf_thm]
      (repeat' split)
      · exact hb
      · exact hc
      · rw [esgc_free]; exact ⟨ha,hb,hc⟩
  refine ⟨?_,?_,?_⟩
  · rintro cfg e i sg y ⟨h,k⟩
    simpa only [compile_dec,h] using go cfg e k
  · rintro cfg xs i sg ys ⟨h,k⟩
    have e := mapExps cfg xs
    rw [h] at e
    change ys = _ at e
    rw [e,allMem]
    simp only [MAP,List.forall_mem_map]
    exact fun a m => go cfg a (allMem.mp k a m)
  · rintro cfg xs i sg ys ⟨h,k⟩
    have e := mapMatch cfg xs
    rw [h] at e
    change MAP Prod.snd ys = _ at e
    have g : EVERY esgc_free (MAP Prod.snd ys) := by
      rw [e,allMem]
      simp only [MAP,List.forall_mem_map]
      exact fun q m => go cfg _ (allMem.mp k q m)
    simpa only [allMem,MAP,List.forall_mem_map,Function.comp_apply] using g

/- HOL4: !decs. EVERY esgc_free decs
  ==>
  EVERY esgc_free (MAP (compile_dec cfg) decs) -/
theorem compile_decs_esgc_free (cfg : config) :
    ∀ decs, EVERY esgc_free decs → EVERY esgc_free (MAP (compile_dec cfg) decs) := by
  intro decs
  induction decs with
  | nil => intro; trivial
  | cons x xs ih =>
    intro h
    exact ⟨compile_exp_esgc_free.1 cfg x _ _ _ ⟨rfl,h.1⟩,ih h.2⟩

/- HOL4: !t xs. EVERY (no_Mat o SND) xs ==>
  no_Mat (naive_pattern_match t xs) -/
theorem naive_pattern_match_no_Mat :
    ∀ t xs, EVERY (no_Mat ∘ Prod.snd) xs → no_Mat (naive_pattern_match t xs) := by
  intro t xs h
  apply preserveNaive no_Mat
  · intro b; simp [flatLang.Bool,no_Mat]
  · intro j x k; simp [no_Mat,k]
  · intro l x k; simp [no_Mat,k]
  · intro i n x k; simp [no_Mat,k]
  · intro a b c ha hb hc
    rw [SmartIf_thm]
    (repeat' split) <;> simp [no_Mat,ha,hb,hc]
  · exact h

/- HOL4: !t x xs dflt. EVERY no_Mat (x :: dflt :: MAP SND xs) ==>
  no_Mat (naive_pattern_matches t x xs dflt) -/
theorem naive_pattern_matches_no_Mat :
    ∀ t x xs dflt, EVERY no_Mat (x :: dflt :: MAP Prod.snd xs) →
      no_Mat (naive_pattern_matches t x xs dflt) := by
  intro t x xs dflt
  induction xs with
  | nil => exact fun h => h.2.1
  | cons a xs ih =>
    obtain ⟨pat,y⟩ := a
    intro h
    have k := naive_pattern_match_no_Mat t [(pat,x)] ⟨h.1,True.intro⟩
    have r := ih ⟨h.1,h.2.1,h.2.2.2⟩
    rw [naive_pattern_matches,SmartIf_thm]
    (repeat' split)
    · exact h.2.2.1
    · exact r
    · rw [no_Mat]; exact ⟨k,h.2.2.1,r⟩

/- HOL4: !t i n_bindings exp.
  no_Mat exp /\
  EVERY (\(_, _, v_exp). no_Mat v_exp) n_bindings ==>
  no_Mat (SND (compile_pat_bindings t i n_bindings exp)) -/
theorem compile_pat_bindings_no_Mat :
    ∀ t i n_bindings e,
      no_Mat e ∧ EVERY (fun q => no_Mat q.2.2) n_bindings →
      no_Mat (compile_pat_bindings t i n_bindings e).2 := by
  rintro t i bs e ⟨he,h⟩
  refine preserveBindings no_Mat t ?_ ?_ ?_ i bs e he h
  · intro x; simp [no_Mat]
  · intro j x k; simp [no_Mat,k]
  · intro nm x e g k; rw [no_Mat]; exact ⟨g,k⟩

/- HOL4: !p exp. no_Mat exp ==>
  no_Mat (decode_pos t exp p) -/
theorem decode_pos_no_Mat (t : backend_common.tra) :
    ∀ p e, no_Mat e → no_Mat (decode_pos t e p) := by
  intro pos
  induction pos with
  | EmptyPos => exact fun _ h => h
  | Pos i pos ih =>
    intro e h
    rw [decode_pos]
    apply ih
    simp [no_Mat,h]

/- HOL4: no_Mat exp ==> no_Mat (decode_test t d exp) -/
theorem decode_test_no_Mat (t : backend_common.tra) (d : pattern_semantics.dTest) (e : exp) :
    no_Mat e → no_Mat (decode_test t d e) := by
  intro h
  cases d <;> simp [decode_test,no_Mat,h]

/- HOL4: no_Mat exp ==> no_Mat (decode_guard t exp gd) -/
theorem decode_guard_no_Mat (t : backend_common.tra) (e : exp) (gd : pattern_semantics.dGuard) :
    no_Mat e → no_Mat (decode_guard t e gd) := by
  intro h
  induction gd with
  | PosTest pos test => exact decode_test_no_Mat t _ _ (decode_pos_no_Mat t pos e h)
  | _ =>
    simp only [decode_guard]
    try rw [SmartIf_thm]
    (try (repeat' split)) <;> simp [flatLang.Bool,no_Mat, *]

/- HOL4: no_Mat v_exp /\ no_Mat dflt /\
  EVERY no_Mat (toList br_spt) ==>
  no_Mat (decode_dtree t br_spt v_exp dflt dtree) -/
theorem decode_dtree_no_Mat (t : backend_common.tra) (br_spt : spt exp) (v_exp dflt : exp)
    (dtree : pattern_semantics.dTree) :
    no_Mat v_exp ∧ no_Mat dflt ∧ EVERY no_Mat (sptree.toList br_spt) →
    no_Mat (decode_dtree t br_spt v_exp dflt dtree) := by
  rintro ⟨h,k,f⟩
  induction dtree with
  | Leaf n =>
    rw [decode_dtree]
    split
    · rename_i br e
      exact allMem.mp f br ((Aux.mem_toList _ _).mpr ⟨n,e⟩)
    · exact k
  | Fail => exact k
  | TypeFail => simp [decode_dtree,no_Mat]
  | If guard _ _ ih1 ih2 =>
    have j := decode_guard_no_Mat t v_exp (simp_guard guard) h
    simp only [decode_dtree]
    split
    · exact ih1
    split
    · exact ih2
    rw [SmartIf_thm]
    (repeat' split) <;> simp [no_Mat,j,ih1,ih2]

/- HOL4: no_Mat dflt /\ no_Mat x /\ EVERY no_Mat (MAP SND ps) ==>
  no_Mat (compile_pats cfg naive t N x dflt ps) -/
theorem compile_pats_no_Mat (cfg : config) (naive : Prop) (t : backend_common.tra) (N : Nat)
    (x dflt : exp) (ps : List (pat × exp)) :
    no_Mat dflt ∧ no_Mat x ∧ EVERY no_Mat (MAP Prod.snd ps) →
    no_Mat (compile_pats cfg naive t N x dflt ps) := by
  rintro ⟨hd,hx,hp⟩
  have hb : EVERY no_Mat (MAP (compile_pat_rhs t N x) ps) := by
    simp only [allMem, MAP, List.forall_mem_map] at hp ⊢
    intro q m
    exact compile_pat_bindings_no_Mat _ _ _ _ ⟨hp q m,hx,True.intro⟩
  unfold compile_pats
  dsimp only
  split
  · apply naive_pattern_matches_no_Mat
    rw [zipRhs]
    exact ⟨hx,hd,hb⟩
  · apply decode_dtree_no_Mat
    refine ⟨hx,hd,allMem.mpr ?_⟩
    intro y m
    apply allMem.mp hb
    change LIST_TO_SET _ y at m ⊢
    rw [set_toList_fromList] at m
    exact m

/- HOL4: (!cfg exp N sg exp'.
  compile_exp cfg exp = (N, sg, exp') ==>
  no_Mat exp') /\
  (!cfg exps N sg exps'.
  compile_exps cfg exps = (N, sg, exps') ==>
  EVERY no_Mat exps') /\
  (!cfg pats N sg pats'.
  compile_match cfg pats = (N, sg, pats') ==>
  EVERY no_Mat (MAP SND pats')) -/
theorem compile_exp_no_Mat :
    (∀ cfg e N sg exp', compile_exp cfg e = (N, sg, exp') → no_Mat exp') ∧
    (∀ cfg exps N sg exps', compile_exps cfg exps = (N, sg, exps') → EVERY no_Mat exps') ∧
    (∀ cfg pats N sg pats', compile_match cfg pats = (N, sg, pats') →
      EVERY no_Mat (MAP Prod.snd pats')) := by
  have go (cfg : config) : ∀ e, no_Mat (compile_dec cfg e) := by
    apply byExpSize
    intro x ih
    have rows (ps : List (pat × exp)) (k : sizeOf ps < sizeOf x) :
        EVERY no_Mat (MAP Prod.snd (compile_match cfg ps).2.2) := by
      rw [mapMatch,allMem]
      simp only [MAP,List.forall_mem_map]
      intro q m
      exact ih _ (by hol_decr)
    unfold compile_dec
    cases x with
    | Var_local | Lit => simp [compile_exp,no_Mat]
    | Raise _ a | Tick _ a | Fun _ _ a =>
      simp only [compile_exp,no_Mat]
      exact ih a (by hol_decr)
    | Con _ _ xs | App _ _ xs =>
      simp only [compile_exp,no_Mat,mapExps,MAP,REVERSE,List.mem_reverse,List.forall_mem_map]
      intro a m
      exact ih _ (by hol_decr)
    | Let t n a b =>
      cases n <;> simp only [compile_exp,no_Mat]
      all_goals exact ⟨ih a (by hol_decr),ih b (by hol_decr)⟩
    | Handle t a ps | Mat t a ps =>
      simp only [compile_exp,no_Mat,List.mem_singleton,forall_eq,and_true]
      refine ⟨ih a (by hol_decr),?_⟩
      exact compile_pats_no_Mat _ _ _ _ _ _ _ ⟨by simp [no_Mat],by simp [no_Mat],rows ps (by hol_decr)⟩
    | Letrec t fs a =>
      simp only [compile_exp,no_Mat,MAP,List.forall_mem_map]
      refine ⟨?_,ih a (by hol_decr)⟩
      intro q m
      exact ih _ (by hol_decr)
    | If t a b c =>
      have ha := ih a (by hol_decr)
      have hb := ih b (by hol_decr)
      have hc := ih c (by hol_decr)
      simp only [compile_exp,SmartIf_thm]
      (repeat' split)
      · exact hb
      · exact hc
      · rw [no_Mat]; exact ⟨ha,hb,hc⟩
  refine ⟨?_,?_,?_⟩
  · intro cfg e i sg y h
    simpa only [compile_dec,h] using go cfg e
  · intro cfg xs i sg ys h
    have e := mapExps cfg xs
    rw [h] at e
    change ys = _ at e
    rw [e,allMem]
    simp only [MAP,List.forall_mem_map]
    intros; apply go
  · intro cfg xs i sg ys h
    have e := mapMatch cfg xs
    rw [h] at e
    change MAP Prod.snd ys = _ at e
    rw [e,allMem]
    simp only [MAP,List.forall_mem_map]
    intros; apply go

/- HOL4: !decs. no_Mat_decs (MAP (compile_dec cfg) decs) -/
theorem compile_decs_no_Mat (cfg : config) :
    ∀ decs, no_Mat_decs (MAP (compile_dec cfg) decs) := by
  intro decs
  induction decs with
  | nil => trivial
  | cons x xs ih => exact ⟨compile_exp_no_Mat.1 cfg x _ _ _ rfl,ih⟩

end flat_patternProof
