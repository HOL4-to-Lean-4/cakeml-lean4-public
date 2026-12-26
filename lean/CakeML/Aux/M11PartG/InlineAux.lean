import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Aux.M11PartG.Labels

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem bvl_inline backend_common misc bvlProps

/-! ## list versions of the mutual functions -/

theorem tick_inline_list_eq {α : Type} (cs : HOL.num_map (α × bvl.exp)) (xs : List bvl.exp) :
    tick_inline_list cs xs = xs.map (tick_inline_sing cs) := by
  induction xs with
  | nil => rw [tick_inline_list]; rfl
  | cons x xs ih => rw [tick_inline_list, ih]; rfl

theorem remove_ticks_list_eq (xs : List bvl.exp) :
    remove_ticks_list xs = xs.map remove_ticks_sing := by
  induction xs with
  | nil => rw [remove_ticks_list]; rfl
  | cons x xs ih => rw [remove_ticks_list, ih]; rfl

theorem let_op_list_eq (xs : List bvl.exp) : let_op_list xs = xs.map let_op_one := by
  induction xs with
  | nil => rw [let_op_list]; rfl
  | cons x xs ih => rw [let_op_list, ih]; rfl

theorem let_op_eq (xs : List bvl.exp) : let_op xs = xs.map let_op_one := by
  induction xs with
  | nil => rw [let_op]; rfl
  | cons x xs ih => rw [let_op, ih]; rfl

/-! ## sptree -/

theorem subspt_of_lookup {α : Type} (t1 t2 : spt α)
    (h : ∀ k v, sptree.lookup k t1 = some v → sptree.lookup k t2 = some v) :
    sptree.subspt t1 t2 := by
  have center (t : spt α) : sptree.spt_center t = sptree.lookup 0 t := by
    cases t <;> simp [sptree.spt_center, sptree.lookup]
  have left (t : spt α) (j : Nat) :
      sptree.lookup j (sptree.spt_left t) = sptree.lookup (2*j+2) t := by
    cases t <;> simp [sptree.spt_left, _root_.Aux.lookup_LN, _root_.Aux.lookup_LS_even,
      _root_.Aux.lookup_BN_even, _root_.Aux.lookup_BS_even]
  have right (t : spt α) (j : Nat) :
      sptree.lookup j (sptree.spt_right t) = sptree.lookup (2*j+1) t := by
    cases t <;> simp [sptree.spt_right, _root_.Aux.lookup_LN, _root_.Aux.lookup_LS_odd,
      _root_.Aux.lookup_BN_odd, _root_.Aux.lookup_BS_odd]
  induction t1 generalizing t2 with
  | LN => simp [sptree.subspt]
  | LS a =>
    simp only [sptree.subspt, center]
    exact h 0 a (_root_.Aux.lookup_LS_zero a)
  | BN a b iha ihb =>
    refine ⟨iha _ fun k v hk => ?_, ihb _ fun k v hk => ?_⟩
    · rw [left]; exact h _ _ (by rw [_root_.Aux.lookup_BN_even]; exact hk)
    · rw [right]; exact h _ _ (by rw [_root_.Aux.lookup_BN_odd]; exact hk)
  | BS a x b iha ihb =>
    refine ⟨?_, iha _ fun k v hk => ?_, ihb _ fun k v hk => ?_⟩
    · rw [center]; exact h 0 x (_root_.Aux.lookup_BS_zero a x b)
    · rw [left]; exact h _ _ (by rw [_root_.Aux.lookup_BS_even]; exact hk)
    · rw [right]; exact h _ _ (by rw [_root_.Aux.lookup_BS_odd]; exact hk)

theorem map_insert {α β : Type} (f : α → β) (a : α) (k : Nat) (t : spt α) :
    sptree.map f (sptree.insert k a t) = sptree.insert k (f a) (sptree.map f t) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases _root_.Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [_root_.Aux.insert_zero, _root_.Aux.insert_zero]; cases t <;> rfl
    · rw [_root_.Aux.insert_odd, _root_.Aux.insert_odd]
      cases t <;> simp [sptree.map, ih m (by omega)]
    · rw [_root_.Aux.insert_even, _root_.Aux.insert_even]
      cases t <;> simp [sptree.map, ih m (by omega)]

theorem map_fromAList {α β : Type} (xs : List (Nat × α)) (f : α → β) :
    sptree.map f (sptree.fromAList xs) = sptree.fromAList (xs.map (HOL.PAIR_MAP id f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, a⟩ := x
    simp only [List.map_cons, sptree.fromAList, HOL.PAIR_MAP, id, map_insert, ih]

theorem map_union {α β : Type} (f : α → β) (a b : spt α) :
    sptree.map f (sptree.union a b) = sptree.union (sptree.map f a) (sptree.map f b) := by
  induction a generalizing b with
  | LN => simp [sptree.union, sptree.map]
  | LS a => cases b <;> simp [sptree.union, sptree.map]
  | BN a1 a2 h1 h2 => cases b <;> simp [sptree.union, sptree.map, h1, h2]
  | BS a1 x a2 h1 h2 => cases b <;> simp [sptree.union, sptree.map, h1, h2]

theorem domain_map {α β : Type} (f : α → β) (t : spt α) :
    sptree.domain (sptree.map f t) = sptree.domain t := by
  funext k
  apply propext
  rw [_root_.Aux.domain_iff, _root_.Aux.domain_iff, _root_.Aux.lookup_map]
  cases sptree.lookup k t <;> simp

theorem map_fst_pair {α β γ : Type} (f : β → γ) (xs : List (α × β)) :
    (xs.map (HOL.PAIR_MAP id f)).map Prod.fst = xs.map Prod.fst := by
  simp [List.map_map, Function.comp_def, HOL.PAIR_MAP]

/-! ## tick_inline_all -/

section
variable {α : Type}

theorem tick_all_acc (limit : Nat) (t : List (Nat × Nat × bvl.exp × α)) :
    ∀ (cs : HOL.num_map (Nat × bvl.exp)) (aux : List (Nat × Nat × bvl.exp × α)),
    tick_inline_all limit cs t aux =
      ((tick_inline_all limit cs t []).1, aux.reverse ++ (tick_inline_all limit cs t []).2) := by
  induction t with
  | nil => intro cs aux; simp [tick_inline_all]
  | cons p t ih =>
    obtain ⟨n, ar, e, md⟩ := p
    intro cs aux
    simp only [tick_inline_all]
    rw [ih _ (_ :: aux), ih _ [_]]
    simp

/-- The inlining environment after one definition. -/
def nextCs (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) (n ar : Nat) (e : bvl.exp) :
    HOL.num_map (Nat × bvl.exp) :=
  if must_inline n limit (tick_inline_sing cs e) then
    sptree.insert n (ar, tick_inline_sing cs e) cs else cs

theorem tick_all_cons (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) (n ar : Nat) (e : bvl.exp)
    (md : α) (t : List (Nat × Nat × bvl.exp × α)) :
    tick_inline_all limit cs ((n,ar,e,md)::t) [] =
      ((tick_inline_all limit (nextCs limit cs n ar e) t []).1,
        (n,ar,tick_inline_sing cs e,md) :: (tick_inline_all limit (nextCs limit cs n ar e) t []).2) := by
  rw [tick_inline_all, tick_all_acc]
  simp only [tick_inline, List.map_cons, List.map_nil, List.headD_cons, nextCs, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append]

theorem tick_all_nil (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) :
    tick_inline_all limit cs ([] : List (Nat × Nat × bvl.exp × α)) [] = (cs, []) := by
  simp [tick_inline_all]

theorem tick_all_names (limit : Nat) (t : List (Nat × Nat × bvl.exp × α)) :
    ∀ cs, (tick_inline_all limit cs t []).2.map Prod.fst = t.map Prod.fst := by
  induction t with
  | nil => intro cs; simp [tick_all_nil]
  | cons p t ih =>
    obtain ⟨n, ar, e, md⟩ := p
    intro cs
    rw [tick_all_cons]; simp [ih]

theorem lookup_nextCs (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) (n ar : Nat) (e : bvl.exp)
    (k : Nat) (v : Nat × bvl.exp) (h : sptree.lookup k (nextCs limit cs n ar e) = some v) :
    sptree.lookup k cs = some v ∨ (k = n ∧ v = (ar, tick_inline_sing cs e)) := by
  unfold nextCs at h
  split at h
  · rw [_root_.Aux.lookup_insert] at h
    split at h
    · exact Or.inr ⟨by assumption, (Option.some.inj h).symm⟩
    · exact Or.inl h
  · exact Or.inl h

theorem tick_all_res (limit : Nat) (t : List (Nat × Nat × bvl.exp × α)) :
    ∀ cs, (t.map Prod.fst).Nodup → ∀ k v,
      sptree.lookup k (tick_inline_all limit cs t []).1 = some v →
      sptree.lookup k cs = some v ∨
        ∃ md, HOL.ALOOKUP (tick_inline_all limit cs t []).2 k = some (v.1,v.2,md) := by
  induction t with
  | nil => intro cs _ k v h; rw [tick_all_nil] at h; exact Or.inl h
  | cons p t ih =>
    obtain ⟨n, ar, e, md⟩ := p
    intro cs hn k v h
    rw [tick_all_cons] at h ⊢
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [_root_.Aux.ALOOKUP_cons]
    rcases ih _ hn.2 k v h with h | ⟨md', h⟩
    · rcases lookup_nextCs _ _ _ _ _ _ _ h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨md, by simp⟩
    · right
      have hk : k ∈ t.map Prod.fst := by
        rw [← tick_all_names limit t (nextCs limit cs n ar e)]
        exact List.mem_map.mpr ⟨_, _root_.Aux.ALOOKUP_some_mem _ _ _ h, rfl⟩
      have ne : n ≠ k := fun e => hn.1 (e ▸ hk)
      exact ⟨md', by rw [if_neg ne]; exact h⟩

end

/-! ## do_app and states whose code is rewritten by a function -/

theorem install_iff {κ φ : Type} (vs : List v) (s : bvlSem.state κ φ) (r : v) (s2 : bvlSem.state κ φ) :
    bvlSem.do_app .Install vs s = .Rval (r,s2) ↔
      ∃ x y bytes data k ar p, vs = [x,y] ∧ v_to_mlstring s.refs x = some bytes ∧
        v_to_words y = some data ∧ (s.compile_oracle 0).2 = (k,ar)::p ∧
        HOL.DISJOINT (sptree.domain s.code) (HOL.LIST_TO_SET ((s.compile_oracle 0).2.map Prod.fst)) ∧
        HOL.ALL_DISTINCT ((s.compile_oracle 0).2.map Prod.fst) ∧
        s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
          some (bytes,data,(s.compile_oracle 1).1) ∧
        r = .CodePtr k ∧
        s2 = { s with
          code := sptree.union s.code (sptree.fromAList (s.compile_oracle 0).2)
          compile_oracle := misc.shift_seq 1 s.compile_oracle
          ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle } := by
  simp only [bvlSem.do_app, do_install]
  constructor
  · intro h
    repeat' split at h
    all_goals try cases h
    rename_i x y _ _ bytes data h1 h2 hd _ _ bs ds c k ar p h3 h4 he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨x, y, _, _, k, ar, p, rfl, h1, h2, h4, hd.1, hd.2, ?_, rfl, rfl⟩
    rw [h3]; simp [misc.shift_seq]
  · rintro ⟨x, y, bytes, data, k, ar, p, rfl, h1, h2, h4, hd1, hd2, h3, rfl, rfl⟩
    simp only [h1, h2]
    rw [if_pos ⟨hd1, hd2⟩]
    split
    · rename_i h5 h6
      rw [h3] at h5
      rw [h4] at h6
      cases h5; cases h6
      rw [if_pos ⟨rfl, rfl, by simp [misc.shift_seq]⟩]
    · rename_i h5
      exact absurd h4 (h5 _ _ _ _ _ _ h3)

/-- `t` is `s` with every code definition rewritten by `g`. -/
def MapRel {κ φ : Type} (g : Nat × bvl.exp × metadata → Nat × bvl.exp × metadata)
    (s t : bvlSem.state κ φ) : Prop :=
  t.globals = s.globals ∧ t.refs = s.refs ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.code = sptree.map g s.code ∧
  t.compile_oracle = (fun n => ((s.compile_oracle n).1,
    (s.compile_oracle n).2.map (HOL.PAIR_MAP id g))) ∧
  s.compile = fun cfg p => t.compile cfg (p.map (HOL.PAIR_MAP id g))

theorem MapRel.clock {κ φ : Type} {g} {s t : bvlSem.state κ φ} (h : MapRel g s t) (n : Nat) :
    MapRel g { s with clock := n } { t with clock := n } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, rfl, h4, h5, h6, h7, h8⟩

theorem mapRel_app {κ φ : Type} {g} {s t : bvlSem.state κ φ} (h : MapRel g s t)
    (op : closLang.op) (a : List v) (r : v) (s2 : bvlSem.state κ φ)
    (he : bvlSem.do_app op a s = .Rval (r,s2)) :
    ∃ t2, MapRel g s2 t2 ∧ bvlSem.do_app op a t = .Rval (r,t2) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  by_cases ho : op = .Install
  · subst ho
    obtain ⟨x, y, bytes, data, k, ar, p, rfl, e1, e2, e4, d1, d2, e3, rfl, rfl⟩ :=
      (install_iff _ _ _ _).mp he
    refine ⟨_, ?_, (install_iff _ _ _ _).mpr
      ⟨x, y, bytes, data, k, g ar, p.map (HOL.PAIR_MAP id g), rfl, ?_, e2, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
    · refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8⟩
      · simp only [h5]
      · simp only [h6, h7, map_union, map_fromAList]
      · simp only [h7]; rfl
    · rw [h2]; exact e1
    · rw [h7]; simp only [e4]; rfl
    · rw [h7, h6, domain_map]; simp only [map_fst_pair]; exact d1
    · rw [h7]; simp only [map_fst_pair]; exact d2
    · rw [h7]; rw [h8] at e3; exact e3
  · have sw := do_app_Rval_swap op a s r s2 t ⟨he, ho, by
      rw [h6, domain_map]; exact fun _ hx => hx⟩
    rw [← h1, ← h2, ← h3, ← h4, ← h5] at sw
    obtain ⟨c2, c3, c4⟩ := (do_app_const op a s r s2 he).2 ho
    refine ⟨_, ?_, sw⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [h6, c2]
    · simp only [h7, c4]
    · simp only [c3, h8]

theorem mapRel_app_back {κ φ : Type} {g} {s t : bvlSem.state κ φ} (h : MapRel g s t)
    (op : closLang.op) (a : List v) (r : v) (t2 : bvlSem.state κ φ)
    (he : bvlSem.do_app op a t = .Rval (r,t2)) :
    ∃ s2, bvlSem.do_app op a s = .Rval (r,s2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  by_cases ho : op = .Install
  · subst ho
    obtain ⟨x, y, bytes, data, k, ar, p, rfl, e1, e2, e4, d1, d2, e3, rfl, rfl⟩ :=
      (install_iff _ _ _ _).mp he
    rw [h7] at e4 d1 d2 e3
    simp only [map_fst_pair] at d1 d2
    rw [h6, domain_map] at d1
    obtain ⟨q, qs, hq, hq1, hq2⟩ := List.map_eq_cons_iff.mp e4
    refine ⟨_, (install_iff _ _ _ _).mpr
      ⟨x, y, bytes, data, q.1, q.2, qs, rfl, ?_, e2, hq, d1, d2, ?_, ?_, rfl⟩⟩
    · rw [← h2]; exact e1
    · rw [h8]; exact e3
    · have := congrArg Prod.fst hq1; simp only [HOL.PAIR_MAP, id] at this; rw [this]
  · have sw := do_app_Rval_swap op a t r t2 s ⟨he, ho, by
      rw [h6, domain_map]; exact fun _ hx => hx⟩
    rw [h1, h2, h3, h4, h5] at sw
    exact ⟨_, sw⟩

theorem install_err {κ φ : Type} (a : List v) (s : bvlSem.state κ φ) (e)
    (h : bvlSem.do_app .Install a s = .Rerr e) : e = .Rabort .Rtype_error := by
  rcases do_app_err _ _ _ _ h with h | ⟨_, _, h, _⟩
  · exact h
  · cases h

theorem mapRel_app_err {κ φ : Type} {g} {s t : bvlSem.state κ φ} (h : MapRel g s t)
    (op : closLang.op) (a : List v) (e)
    (he : bvlSem.do_app op a s = .Rerr e) : bvlSem.do_app op a t = .Rerr e := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  by_cases ho : op = .Install
  · subst ho
    cases ht : bvlSem.do_app .Install a t with
    | Rval x =>
      obtain ⟨s2, hs⟩ := mapRel_app_back h0 .Install a x.1 x.2 ht
      rw [hs] at he; cases he
    | Rerr e' => rw [install_err _ _ _ ht, install_err _ _ _ he]
  · have sw := do_app_Rerr_swap op a s e t ⟨he, ho, by
      rw [h6, domain_map]; exact fun _ hx => hx⟩
    rw [← h1, ← h2, ← h3, ← h4] at sw
    exact sw

/-! ## semantics as a function of the results at every clock -/

/-- The observable part of `semantics`. -/
def sem {β : Type} (f : Nat → semanticPrimitives.result (List v) v × List β)
    (term : ffi.outcome → List β → ffi.behaviour)
    (div : (llist β → Prop) → ffi.behaviour) : ffi.behaviour :=
  if ∃ k, (f k).1 = .Rerr (.Rabort .Rtype_error) then .Fail
  else
    match HOL.option_some (fun res => ∃ (k : Nat) (oc : ffi.outcome),
      (match (f k).1 with
       | .Rerr (.Rabort .Rtimeout_error) => False
       | .Rerr (.Rabort (.Rffi_error e)) => oc = .FFI_outcome e
       | _ => oc = .Success) ∧ res = term oc (f k).2) with
    | some res => res
    | none => div (HOL.IMAGE (fun k => llist.fromList (f k).2) HOL.UNIV)

theorem semantics_sem {κ φ : Type} (io : ffi.ffi_state φ) (code : bvlSem.Code) (co : bvlSem.CO κ)
    (cc : bvlSem.CC κ) (pe) (start : Nat) :
    bvlSem.semantics io code co cc pe start =
      sem (fun k => ((evaluate ([.Call 0 (some start) []], [], initial_state io code co cc pe k)).1,
        (evaluate ([.Call 0 (some start) []], [], initial_state io code co cc pe k)).2.ffi.io_events))
        .Terminate (fun s => .Diverge (HOL.build_lprefix_lub s)) := by
  unfold bvlSem.semantics sem
  simp only
  congr 1
  have e : ∀ p q : ffi.behaviour → Prop, p = q → ∀ d,
      (match HOL.option_some p with | some r => r | none => d) =
      (match HOL.option_some q with | some r => r | none => d) := by
    rintro p _ rfl d; rfl
  apply e
  funext res
  apply propext
  constructor
  · rintro ⟨k, r, s, oc, h, h1, h2⟩
    refine ⟨k, oc, ?_, ?_⟩
    · rw [h]; exact h1
    · rw [h]; exact h2
  · rintro ⟨k, oc, h1, h2⟩
    exact ⟨k, _, _, oc, rfl, h1, h2⟩

theorem lprefix_trans {β : Type} {a b c : llist β} (h1 : LPREFIX a b) (h2 : LPREFIX b c) :
    LPREFIX a c := by
  rw [_root_.Aux.M5PartC.belowIff] at *
  exact fun n x h => h2 n x (h1 n x h)

theorem lprefix_list {β : Type} {a b : List β} (h : isPREFIX a b) :
    LPREFIX (llist.fromList a) (llist.fromList b) := by
  rw [_root_.Aux.M5PartC.belowIff, _root_.Aux.M5PartC.belowList]; exact h

theorem build_lub_congr {β : Type} (a b : llist β → Prop)
    (h1 : ∀ x, a x → ∃ y, b y ∧ LPREFIX x y) (h2 : ∀ x, b x → ∃ y, a y ∧ LPREFIX x y) :
    HOL.build_lprefix_lub a = HOL.build_lprefix_lub b := by
  have e : HOL.lprefix_lub a = HOL.lprefix_lub b := by
    have up (u : llist β) : (∀ x, a x → LPREFIX x u) ↔ (∀ x, b x → LPREFIX x u) := by
      constructor
      · intro h x hx
        obtain ⟨y, hy, hp⟩ := h2 x hx
        exact lprefix_trans hp (h y hy)
      · intro h x hx
        obtain ⟨y, hy, hp⟩ := h1 x hx
        exact lprefix_trans hp (h y hy)
    funext l
    apply propext
    unfold HOL.lprefix_lub
    simp only [up]
  unfold HOL.build_lprefix_lub
  rw [e]

/-- `f` runs the same program as `g`, only with a clock that may run out earlier. -/
theorem sem_eq (f g : Nat → semanticPrimitives.result (List v) v × List ffi.io_event) (term)
    (same : ∀ k, ∃ ck, f (k+ck) = g k)
    (stop : ∀ k, (f k).1 ≠ .Rerr (.Rabort .Rtimeout_error) → ∀ ck, f (k+ck) = f k)
    (mono : ∀ k ck, isPREFIX (f k).2 (f (k+ck)).2) :
    sem f term (fun s => .Diverge (HOL.build_lprefix_lub s)) =
    sem g term (fun s => .Diverge (HOL.build_lprefix_lub s)) := by
  have fg (k) (h : (f k).1 ≠ .Rerr (.Rabort .Rtimeout_error)) : g k = f k := by
    obtain ⟨ck, h1⟩ := same k
    rw [← h1, stop k h]
  unfold sem
  have hf : (∃ k, (f k).1 = .Rerr (.Rabort .Rtype_error)) ↔
      (∃ k, (g k).1 = .Rerr (.Rabort .Rtype_error)) := by
    constructor
    · rintro ⟨k, h⟩; exact ⟨k, by rw [fg k (by rw [h]; simp)]; exact h⟩
    · rintro ⟨k, h⟩; obtain ⟨ck, h1⟩ := same k; exact ⟨k+ck, by rw [h1]; exact h⟩
  simp only [hf]
  congr 1
  have e : ∀ p q : ffi.behaviour → Prop, p = q → ∀ d d', d = d' →
      (match HOL.option_some p with | some r => r | none => d) =
      (match HOL.option_some q with | some r => r | none => d') := by
    rintro p _ rfl d _ rfl; rfl
  apply e
  · funext res
    apply propext
    constructor
    · rintro ⟨k, oc, h1, h2⟩
      have : (f k).1 ≠ .Rerr (.Rabort .Rtimeout_error) := by
        intro h; rw [h] at h1; exact h1
      refine ⟨k, oc, ?_, ?_⟩
      · rw [fg k this]; exact h1
      · rw [fg k this]; exact h2
    · rintro ⟨k, oc, h1, h2⟩
      obtain ⟨ck, h3⟩ := same k
      refine ⟨k+ck, oc, ?_, ?_⟩
      · rw [h3]; exact h1
      · rw [h3]; exact h2
  · congr 1
    apply build_lub_congr
    · rintro _ ⟨k, rfl, _⟩
      obtain ⟨ck, h3⟩ := same k
      refine ⟨_, ⟨k, rfl, trivial⟩, lprefix_list ?_⟩
      rw [← h3]; exact mono k ck
    · rintro _ ⟨k, rfl, _⟩
      obtain ⟨ck, h3⟩ := same k
      refine ⟨_, ⟨k+ck, rfl, trivial⟩, ?_⟩
      simp only [h3]
      rw [_root_.Aux.M5PartC.belowIff]; exact fun _ _ h => h

/-- Pointwise equal runs have the same semantics. -/
theorem semantics_congr {κ κ' φ : Type} (io : ffi.ffi_state φ) (c1 c2 : bvlSem.Code)
    (o1 : bvlSem.CO κ) (o2 : bvlSem.CO κ') (cc1 : bvlSem.CC κ) (cc2 : bvlSem.CC κ') (pe) (start : Nat)
    (h : ∀ k r s, evaluate ([.Call 0 (some start) []], [], initial_state io c1 o1 cc1 pe k) = (r,s) →
      r ≠ .Rerr (.Rabort .Rtype_error) →
      ∃ s2, evaluate ([.Call 0 (some start) []], [], initial_state io c2 o2 cc2 pe k) = (r,s2) ∧
        s2.ffi = s.ffi)
    (nf : bvlSem.semantics io c1 o1 cc1 pe start ≠ .Fail) :
    bvlSem.semantics io c2 o2 cc2 pe start = bvlSem.semantics io c1 o1 cc1 pe start := by
  have ne : ∀ k, (evaluate ([.Call 0 (some start) []], [], initial_state io c1 o1 cc1 pe k)).1 ≠
      .Rerr (.Rabort .Rtype_error) := by
    intro k hk
    exact nf (by unfold bvlSem.semantics; simp only; rw [if_pos ⟨k, hk⟩])
  rw [semantics_sem, semantics_sem]
  congr 1
  funext k
  obtain ⟨s2, h1, h2⟩ := h k _ _ rfl (ne k)
  rw [h1, h2]

/-! ## label lemmas for the passes -/

theorem labels_map_iff {g : bvl.exp → bvl.exp} (xs : List bvl.exp) (k : Nat)
    (h : ∀ x ∈ xs, get_code_labels (g x) k ↔ get_code_labels x k) :
    bvlProps.Aux.labels (xs.map g) k ↔ bvlProps.Aux.labels xs k := by
  rw [labels_iff, labels_iff]
  constructor
  · rintro ⟨_, hy, hk⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, (h x hx).mp hk⟩
  · rintro ⟨x, hx, hk⟩
    exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, (h x hx).mpr hk⟩

end Aux.M11PartG
