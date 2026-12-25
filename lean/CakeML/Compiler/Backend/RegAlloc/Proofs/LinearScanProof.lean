import CakeML.Compiler.Backend.RegAlloc.Proofs.RegAllocProof
import CakeML.Compiler.Backend.RegAlloc.LinearScan
import CakeML.Aux.M12PartB.Sets
import CakeML.Aux.M12PartB.Alists
import CakeML.Aux.M12PartB.Lists
import CakeML.Aux.M12PartB.Exchange
import CakeML.Aux.M12PartI.Folds
import CakeML.Aux.M12PartI.Lists
import CakeML.Aux.M12PartI.Bijection
import CakeML.Aux.M12PartI.Sets
import CakeML.Aux.M12PartI.Intervals

open Classical
noncomputable section
namespace linear_scanProof
open HOL reg_alloc reg_allocProof linear_scan ml_monadBase

end linear_scanProof

namespace Aux.M12PartB
open HOL ml_monadBase

theorem msub_eqn {α ε : Type} [Nonempty α] (e : ε) : ∀ n (l : List α),
    Msub e n l = if n < LENGTH l then M_success (EL n l) else M_failure e := by
  intro n
  induction n with
  | zero => intro l; cases l <;> simp [Msub, EL, HD, LENGTH]
  | succ n ih =>
    intro l
    cases l with
    | nil => simp [Msub, LENGTH]
    | cons x xs =>
      simp only [Msub, EL, TL]
      simp [ih, LENGTH]

theorem mupdate_eqn {α ε : Type} (e : ε) (x : α) : ∀ n (l : List α),
    Mupdate e x n l = if n < LENGTH l then M_success (LUPDATE x n l) else M_failure e := by
  intro n
  induction n with
  | zero => intro l; cases l <;> simp [Mupdate, LUPDATE, LENGTH]
  | succ n ih =>
    intro l
    cases l with
    | nil => simp [Mupdate, LENGTH]
    | cons y ys =>
      by_cases h : n < LENGTH ys <;> simp [Mupdate, LUPDATE, ih, LENGTH, h]

end Aux.M12PartB

namespace linear_scanProof
open HOL reg_alloc reg_allocProof linear_scan ml_monadBase

/- HOL4: lookup_default_id s x = option_CASE (lookup x s) x (λx. x) -/
def lookup_default_id (s : spt Nat) (x : Nat) : Nat := (sptree.lookup x s).getD x

/- HOL4: find_reg_exchange_step colors r (exch,invexch) =
    let col1 = EL r colors; fcol1 = r DIV 2; col2 = lookup_default_id invexch fcol1;
    fcol2 = lookup_default_id exch col1 in
    (insert col1 fcol1 (insert col2 fcol2 exch),
     insert fcol1 col1 (insert fcol2 col2 invexch)) -/
def find_reg_exchange_step (colors : List Nat) (r : Nat) (p : spt Nat × spt Nat) : spt Nat × spt Nat :=
  let col1 := EL r colors
  let fcol1 := r / 2
  let col2 := lookup_default_id p.2 fcol1
  let fcol2 := lookup_default_id p.1 col1
  (sptree.insert col1 fcol1 (sptree.insert col2 fcol2 p.1),
   sptree.insert fcol1 col1 (sptree.insert fcol2 col2 p.2))

/- HOL4: id x = x -/
def id {α : Type} (x : α) : α := x

/- HOL4: less_FST (x:int#num) y = (FST x <= FST y) -/
def less_FST {α : Type} (x : Int × Nat) (y : Int × α) : Prop := x.1 ≤ y.1

/- HOL4: good_linear_scan_state st sth l pos forced mincol = the full state invariant -/
def good_linear_scan_state (st : linear_scan_state) (sth : linear_scan_hidden_state)
    (l : List Nat) (pos : Int) (forced : List (Nat × Nat)) (mincol : Nat) : Prop :=
  LENGTH sth.int_beg = LENGTH sth.colors ∧
  LENGTH sth.int_end = LENGTH sth.colors ∧
  ALL_DISTINCT (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) st.active) ∧
  EVERY (fun r => r < LENGTH sth.colors) l ∧
  EVERY (fun r => EL r sth.colors < st.stacknum) l ∧
  sptree.domain st.phyregs = (fun c => ∃ r, MEM r l ∧ reg_alloc.is_phy_var r ∧
      EL r sth.colors < st.colormax ∧ c = EL r sth.colors) ∧
  ALL_DISTINCT (MAP (fun r => EL r sth.colors) (FILTER reg_alloc.is_phy_var l)) ∧
  EVERY (fun c => c < st.colornum) st.colorpool ∧
  EVERY (fun p => EL p.2 sth.colors < st.colornum) st.active ∧
  st.colornum ≤ st.colormax ∧ st.colormax ≤ st.stacknum ∧
  EVERY (fun r => EL r sth.colors < st.colormax → EL r sth.colors < st.colornum) l ∧
  EVERY (fun r => EL r sth.int_beg ≤ pos) l ∧
  EVERY (fun r => (pos ≤ EL r sth.int_end ∧ EL r sth.colors < st.colormax →
      MEM (EL r sth.int_end, r) st.active)) l ∧
  EVERY (fun r => MEM (EL r sth.int_end, r) st.active → pos ≤ 1 + EL r sth.int_end) l ∧
  (∀ r1 r2, MEM r1 l ∧ MEM r2 l ∧
      interval_intersect (EL r1 sth.int_beg, EL r1 sth.int_end)
        (EL r2 sth.int_beg, EL r2 sth.int_end) ∧ EL r1 sth.colors = EL r2 sth.colors → r1 = r2) ∧
  SORTED less_FST st.active ∧
  EVERY (fun p => p.1 = EL p.2 sth.int_end) st.active ∧
  EVERY (fun p => MEM p.2 l) st.active ∧
  EVERY (fun p => MEM p.1 l ∧ MEM p.2 l ∧
      EL p.1 sth.colors = EL p.2 sth.colors → p.1 = p.2) forced ∧
  mincol ≤ st.colornum ∧ EVERY (fun c => mincol ≤ c)
    (st.colorpool ++ MAP (fun r => EL r sth.colors) l)

/- HOL4: IS_SPARSE_SUBLIST [] l2 = T /\
    IS_SPARSE_SUBLIST (x::xs) [] = F /\
    IS_SPARSE_SUBLIST (x::xs) (y::ys) =
      ((x=y /\ IS_SPARSE_SUBLIST xs ys) \/ IS_SPARSE_SUBLIST (x::xs) ys) -/
def IS_SPARSE_SUBLIST {α : Type} : List α → List α → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => (x = y ∧ IS_SPARSE_SUBLIST xs ys) ∨ IS_SPARSE_SUBLIST (x :: xs) ys

/- HOL4: edges_to_adjlist_step sth (a,b) acc = insert the earlier interval's edge list -/
def edges_to_adjlist_step (sth : linear_scan_hidden_state) (e : Nat × Nat)
    (acc : spt (List Nat)) : spt (List Nat) :=
  let a := e.1
  let b := e.2
  if a = b then acc else
    if (EL a sth.int_beg < EL b sth.int_beg) ∨
        (EL a sth.int_beg = EL b sth.int_beg ∧ a ≤ b) then
      sptree.insert b (a :: (sptree.lookup b acc).getD []) acc
    else sptree.insert a (b :: (sptree.lookup a acc).getD []) acc

/- HOL4: intbeg_less int_beg r1 r2 = ($< LEX $<=) (EL r1 int_beg,r1) (EL r2 int_beg,r2) -/
def intbeg_less (int_beg : List Int) (r1 r2 : Nat) : Prop :=
  EL r1 int_beg < EL r2 int_beg ∨ (EL r1 int_beg = EL r2 int_beg ∧ r1 ≤ r2)

/- HOL4: forbidden_is_from_forced forced int_beg reg forbidden -/
def forbidden_is_from_forced (forced : List (Nat × Nat)) (int_beg : List Int)
    (reg : Nat) (forbidden : List Nat) : Prop :=
  ∀ reg2, (reg ≠ reg2 ∧ (MEM (reg2, reg) forced ∨ MEM (reg, reg2) forced) ∧
      intbeg_less int_beg reg2 reg) ↔ MEM reg2 forbidden

/- HOL4: forbidden_is_from_forced_sublist l forced int_beg reg forbidden -/
def forbidden_is_from_forced_sublist (l : List Nat) (forced : List (Nat × Nat)) (int_beg : List Int)
    (reg : Nat) (forbidden : List Nat) : Prop :=
  ∀ reg2, (reg ≠ reg2 ∧ (MEM (reg2, reg) forced ∨ MEM (reg, reg2) forced) ∧
      intbeg_less int_beg reg2 reg) ↔ (MEM reg2 forbidden ∧ MEM reg l)

/- HOL4: forbidden_is_from_forced_list forced l reg forbidden -/
def forbidden_is_from_forced_list {α : Type} (forced : List (α × α)) (l : List α)
    (reg : α) (forbidden : List α) : Prop :=
  ∀ reg2, MEM reg2 l ∧ (MEM (reg2, reg) forced ∨ MEM (reg, reg2) forced) → MEM reg2 forbidden

/- HOL4: forbidden_is_from_map_color_forced forced l colors reg forbidden -/
def forbidden_is_from_map_color_forced (forced : List (Nat × Nat)) (l : List Nat)
    (colors : List Nat) (reg : Nat) (forbidden : num_set) : Prop :=
  ∀ reg2, MEM reg2 l ∧ (MEM (reg2, reg) forced ∨ MEM (reg, reg2) forced) →
    EL reg2 colors ∈ sptree.domain forbidden

/- HOL4: phystack_on_stack l st sth = ∀r. MEM r l ∧ is_phy_var r ∧ 2*st.colormax <= r ⇒ ... -/
def phystack_on_stack (l : List Nat) (st : linear_scan_state)
    (sth : linear_scan_hidden_state) : Prop :=
  ∀ r, MEM r l ∧ reg_alloc.is_phy_var r ∧ 2 * st.colormax ≤ r → st.colormax ≤ EL r sth.colors

/- HOL4: good_bijection_state st regset = the bijection-state invariant -/
def good_bijection_state (st : bijection_state) (regset : HOL.set Nat) : Prop :=
  regset = sptree.domain st.bij ∧ sp_inverts st.bij st.invbij ∧ sp_inverts st.invbij st.bij ∧
  (∀ r, r ∈ regset →
    (reg_alloc.is_stack_var r ↔ reg_alloc.is_stack_var ((sptree.lookup r st.bij).getD 0)) ∧
    (reg_alloc.is_alloc_var r ↔ reg_alloc.is_alloc_var ((sptree.lookup r st.bij).getD 0)) ∧
    (reg_alloc.is_phy_var r → r = (sptree.lookup r st.bij).getD 0)) ∧
  (∀ r, r ∈ sptree.domain st.invbij ∧ reg_alloc.is_stack_var r → r < st.nstack) ∧
  (∀ r, r ∈ sptree.domain st.invbij ∧ reg_alloc.is_alloc_var r → r < st.nalloc) ∧
  reg_alloc.is_stack_var st.nstack ∧ reg_alloc.is_alloc_var st.nalloc ∧
  (∀ r, (sptree.lookup r st.bij).getD 0 ≤ st.nmax)

/- HOL4: sptree_eq_list s l = ∀i. i < LENGTH l ⇒
    (0 < EL i l ⇔ lookup i s = NONE) /\ (EL i l ≤ 0 ⇔ lookup i s = SOME (EL i l)) -/
def sptree_eq_list (s : spt Int) (l : List Int) : Prop :=
  ∀ i, i < LENGTH l →
    (0 < EL i l ↔ sptree.lookup i s = none) ∧
    (EL i l ≤ 0 ↔ sptree.lookup i s = some (EL i l))

/- HOL4: !s. set (MAP FST (toAList s)) = domain s -/
theorem set_MAP_FST_toAList_eq_domain {α : Type} : ∀ (s : spt α),
    LIST_TO_SET (MAP Prod.fst (sptree.toAList s)) = sptree.domain s := by
  intro s
  simpa only [MAP, Aux.M12PartB.entry_keys, Aux.M12PartB.toAList_entries] using
    Aux.M12PartB.entry_keys_domain s

/- HOL4: !l live. numset_list_insert l live = FOLDL (\live x. insert x () live) live l -/
theorem numset_list_insert_FOLDL : ∀ l live,
    numset_list_insert l live = FOLDL (fun live x => sptree.insert x () live) live l := by
  intro l
  induction l with
  | nil => intro live; rfl
  | cons x xs ih =>
    intro live
    simp [numset_list_insert, HOL.FOLDL, ih]

/- HOL4: !l live. numset_list_insert_nottailrec l live = FOLDR (\x live. insert x () live) live l -/
theorem numset_list_insert_nottailrec_FOLDR : ∀ l live,
    numset_list_insert_nottailrec l live = FOLDR (fun x live => sptree.insert x () live) live l := by
  intro l
  induction l with
  | nil => intro live; rfl
  | cons x xs ih =>
    intro live
    simp [numset_list_insert_nottailrec, HOL.FOLDR, ih]

/- HOL4: !l live. numset_list_insert l live = numset_list_insert_nottailrec (REVERSE l) live -/
theorem both_numset_list_insert_equal : ∀ l live,
    numset_list_insert l live = numset_list_insert_nottailrec (REVERSE l) live := by
  intro l
  have happend : ∀ (ys : List Nat) (a : Nat) (live : num_set),
      numset_list_insert_nottailrec (ys ++ [a]) live =
        numset_list_insert_nottailrec ys (sptree.insert a () live) := by
    intro ys
    induction ys with
    | nil => intro a live; rfl
    | cons y ys ih =>
      intro a live
      simp [numset_list_insert_nottailrec, ih]
  induction l with
  | nil => intro live; rfl
  | cons x xs ih =>
    intro live
    simp only [numset_list_insert, REVERSE, List.reverse_cons, List.nil_append,
      List.cons_append]
    rw [ih, happend]

/- HOL4: !l s. domain (numset_list_insert l s) = set l UNION domain s -/
theorem domain_numset_list_insert : ∀ l s,
    sptree.domain (numset_list_insert l s) = UNION (LIST_TO_SET l) (sptree.domain s) := by
  intro l s
  funext x
  apply propext
  simp only [Aux.domain_iff, Aux.M12PartB.lookup_list_insert, UNION, LIST_TO_SET, MEM]
  by_cases h : x ∈ l <;> simp [h]

/- HOL4: !x (y:unit) s. lookup x s = SOME () ==> s = insert x () s -/
theorem lookup_insert_id : ∀ x (_y : Unit) s,
    sptree.lookup x s = some () → s = sptree.insert x () s := by
  intro x y s h
  induction s generalizing x with
  | LN =>
    simp [Aux.lookup_LN] at h
  | LS a =>
    rcases Aux.key_cases x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      simp [Aux.insert_zero, Aux.insert_odd, Aux.insert_even, Aux.lookup_LS_zero,
        Aux.lookup_LS_odd, Aux.lookup_LS_even] at h ⊢
  | BN t1 t2 ih1 ih2 =>
    rcases Aux.key_cases x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Aux.lookup_BN_zero] at h
    · simp only [Aux.lookup_BN_odd, Aux.insert_odd] at h ⊢
      exact congrArg (fun z => BN t1 z) (ih2 m h)
    · simp only [Aux.lookup_BN_even, Aux.insert_even] at h ⊢
      exact congrArg (fun z => BN z t2) (ih1 m h)
  | BS t1 a t2 ih1 ih2 =>
    rcases Aux.key_cases x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [Aux.lookup_BS_zero, Aux.insert_zero] at h ⊢
    · simp only [Aux.lookup_BS_odd, Aux.insert_odd] at h ⊢
      exact congrArg (fun z => BS t1 a z) (ih2 m h)
    · simp only [Aux.lookup_BS_even, Aux.insert_even] at h ⊢
      exact congrArg (fun z => BS z a t2) (ih1 m h)

/- HOL4: !l live. numset_list_insert (FILTER (λx. lookup x live = NONE) l) live = numset_list_insert l live -/
theorem numset_list_insert_FILTER : ∀ l live,
    numset_list_insert (FILTER (fun x => sptree.lookup x live = none) l) live = numset_list_insert l live := by
  intro l live
  apply Aux.M12PartB.insert_filter
  intro a ha
  cases h : sptree.lookup a live with
  | none => exact False.elim (ha h)
  | some u => rfl

/- HOL4: !l s. domain (numset_list_delete l s) = (domain s) DIFF (set l) -/
theorem domain_numset_list_delete {α : Type} : ∀ l (s : spt α),
    sptree.domain (numset_list_delete l s) = DIFF (sptree.domain s) (LIST_TO_SET l) := by
  intro l
  induction l with
  | nil => intro s; funext x; simp [numset_list_delete, DIFF, LIST_TO_SET]
  | cons a l ih =>
    intro s
    rw [numset_list_delete, ih, Aux.M12PartB.domain_delete]
    funext x
    apply propext
    simp only [DIFF, LIST_TO_SET, List.mem_cons]
    simp [not_or, and_assoc, and_left_comm, and_comm]

/- HOL4: !l live flive f. domain flive = IMAGE f (domain live) /\ INJ f (domain live) UNIV /\
    check_partial_col f l live flive = SOME (live',flive') ==> INJ f (set l UNION domain live) UNIV -/
theorem check_partial_col_success_INJ_lemma (live' flive' : num_set) : ∀ l live flive f,
    sptree.domain flive = IMAGE f (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV ∧
    check_partial_col f l live flive = some (live', flive') →
    INJ f (UNION (LIST_TO_SET l) (sptree.domain live)) UNIV := by
  intro l live flive f ⟨he, hi, hc⟩
  have h := Aux.M12PartB.partial_inj f l live flive live' flive' he hi hc
  rw [Aux.M12PartB.partial_eq f l live flive live' flive' hc, domain_numset_list_insert] at h
  exact h

/- HOL4: !l live flive f. domain flive = IMAGE f (domain live) /\ INJ f (domain live) UNIV /\
    check_partial_col f l live flive = SOME (live',flive') ==>
    INJ f (set l UNION domain live) UNIV /\ INJ f (domain live') UNIV -/
theorem check_partial_col_success_INJ (live' flive' : num_set) : ∀ l live flive f,
    sptree.domain flive = IMAGE f (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV ∧
    check_partial_col f l live flive = some (live', flive') →
    INJ f (UNION (LIST_TO_SET l) (sptree.domain live)) UNIV ∧ INJ f (sptree.domain live') UNIV := by
  intro l live flive f h
  exact ⟨check_partial_col_success_INJ_lemma live' flive' l live flive f h,
    Aux.M12PartB.partial_inj f l live flive live' flive' h.1 h.2.1 h.2.2⟩

/- HOL4: !f live1 flive1 live2 flive2 l v.
    IMAGE f (domain live1) = domain flive1 /\ IMAGE f (domain live2) = domain flive2 ==>
    domain live1 SUBSET domain live2 ==> INJ f (domain live2) UNIV ==>
    check_partial_col f l live2 flive2 = SOME v ==>
    ?livein1 flivein1. check_partial_col f l live1 flive1 = SOME (livein1, flivein1) -/
theorem check_partial_col_input_monotone : ∀ f live1 flive1 live2 flive2 l v,
    IMAGE f (sptree.domain live1) = sptree.domain flive1 ∧ IMAGE f (sptree.domain live2) = sptree.domain flive2 →
    SUBSET (sptree.domain live1) (sptree.domain live2) → INJ f (sptree.domain live2) UNIV →
    check_partial_col f l live2 flive2 = some v →
    ∃ livein1 flivein1, check_partial_col f l live1 flive1 = some (livein1, flivein1) := by
  intro f live1 flive1 live2 flive2 l v ⟨he1, he2⟩ hs hi hc
  obtain ⟨a, b⟩ := v
  have hu := check_partial_col_success_INJ_lemma a b l live2 flive2 f ⟨he2.symm, hi, hc⟩
  apply Aux.M12PartB.partial_succeeds f l live1 flive1 he1.symm
  exact Aux.M12PartB.inj_subset hu (by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hs x hx))

/- HOL4: !f l live flive v. domain flive = IMAGE f (domain live) ==>
    INJ f (domain live) UNIV ==> check_partial_col f l live flive = SOME v ==>
    domain (numset_list_delete (MAP f l) flive) = IMAGE f (domain (numset_list_delete l live)) -/
theorem numset_list_delete_IMAGE : ∀ f l live flive v,
    sptree.domain flive = IMAGE f (sptree.domain live) → INJ f (sptree.domain live) UNIV →
    check_partial_col f l live flive = some v →
    sptree.domain (numset_list_delete (MAP f l) flive) = IMAGE f (sptree.domain (numset_list_delete l live)) := by
  intro f l live flive v he hi hc
  obtain ⟨a, b⟩ := v
  have hu := check_partial_col_success_INJ_lemma a b l live flive f ⟨he, hi, hc⟩
  rw [domain_numset_list_delete, domain_numset_list_delete, he]
  funext x
  apply propext
  simp only [DIFF, IMAGE, LIST_TO_SET, MAP, List.mem_map]
  constructor
  · rintro ⟨⟨y, hxy, hy⟩, hn⟩
    refine ⟨y, hxy, hy, ?_⟩
    intro hm
    exact hn ⟨y, hm, hxy.symm⟩
  · rintro ⟨y, hxy, hy, hn⟩
    refine ⟨⟨y, hxy, hy⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    have hyz := hu.2 y z (Or.inr hy) (Or.inl hz) (hxy.symm.trans hzx.symm)
    exact hn (hyz ▸ hz)

/- HOL4: !f l live flive live' flive'. (domain flive) = IMAGE f (domain live) ==>
    check_partial_col f l live flive = SOME (live', flive') ==> (domain flive') = IMAGE f (domain live') -/
theorem check_partial_col_IMAGE : ∀ f l live flive live' flive',
    sptree.domain flive = IMAGE f (sptree.domain live) →
    check_partial_col f l live flive = some (live', flive') →
    sptree.domain flive' = IMAGE f (sptree.domain live') := by
  intro f l live flive live' flive' he hc
  exact Aux.M12PartB.partial_image f l live flive live' flive' he hc

/- HOL4: !(live1 : num_set) (live2 : num_set).
    set (MAP FST (toAList (difference live2 live1))) UNION domain live1 = domain live1 UNION domain live2 -/
theorem branch_domain : ∀ (live1 live2 : num_set),
    UNION (LIST_TO_SET (MAP Prod.fst (sptree.toAList (sptree.difference live2 live1)))) (sptree.domain live1) =
    UNION (sptree.domain live1) (sptree.domain live2) := by
  intro live1 live2
  rw [set_MAP_FST_toAList_eq_domain, Aux.M12PartB.domain_difference]
  funext x
  apply propext
  simp only [UNION, DIFF]
  by_cases h : sptree.domain live1 x <;> simp [h]

/- HOL4: !(live1 : num_set) (live2 : num_set) flive1 liveout fliveout.
    check_partial_col f (MAP FST (toAList (difference live2 live1))) live1 flive1 = SOME (liveout, fliveout) ==>
    domain liveout = domain live1 UNION domain live2 -/
theorem check_partial_col_branch_domain (f : Nat → Nat) : ∀ (live1 live2 : num_set) flive1 liveout fliveout,
    check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference live2 live1))) live1 flive1 = some (liveout, fliveout) →
    sptree.domain liveout = UNION (sptree.domain live1) (sptree.domain live2) := by
  intro live1 live2 flive1 liveout fliveout hc
  rw [Aux.M12PartB.partial_eq _ _ _ _ _ _ hc, domain_numset_list_insert, branch_domain]

/- HOL4: !f live1 flive1 live2 flive2 a b. INJ f (domain live1) UNIV ==>
    domain flive1 = IMAGE f (domain live1) /\ domain flive2 = IMAGE f (domain live2) ==>
    check_partial_col f (MAP FST (toAList (difference live2 live1))) live1 flive1 = SOME (a, b) ==>
    ?c d. check_partial_col f (MAP FST (toAList (difference live1 live2))) live2 flive2 = SOME (c, d) -/
theorem check_partial_col_branch_comm : ∀ f live1 flive1 live2 flive2 a b,
    INJ f (sptree.domain live1) UNIV →
    sptree.domain flive1 = IMAGE f (sptree.domain live1) ∧ sptree.domain flive2 = IMAGE f (sptree.domain live2) →
    check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference live2 live1))) live1 flive1 = some (a, b) →
    ∃ c d, check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference live1 live2))) live2 flive2 = some (c, d) := by
  intro f live1 flive1 live2 flive2 a b hi ⟨he1, he2⟩ hc
  have hu := check_partial_col_success_INJ_lemma a b _ _ _ f ⟨he1, hi, hc⟩
  rw [branch_domain] at hu
  apply Aux.M12PartB.partial_succeeds _ _ _ _ he2
  rw [branch_domain]
  exact Aux.M12PartB.inj_subset hu (by intro x hx; exact hx.elim Or.inr Or.inl)

/- HOL4: !f live flive (s1 : num_set) (s2 : num_set) a b.
    domain flive = IMAGE f (domain live) ==> INJ f (domain live) UNIV ==> domain s1 SUBSET domain s2 ==>
    check_partial_col f (MAP FST (toAList s2)) live flive= SOME (a, b) ==>
    ?c d. check_partial_col f (MAP FST (toAList s1)) live flive = SOME (c, d) -/
theorem check_partial_col_list_monotone : ∀ f live flive (s1 s2 : num_set) a b,
    sptree.domain flive = IMAGE f (sptree.domain live) → INJ f (sptree.domain live) UNIV →
    SUBSET (sptree.domain s1) (sptree.domain s2) →
    check_partial_col f (MAP Prod.fst (sptree.toAList s2)) live flive = some (a, b) →
    ∃ c d, check_partial_col f (MAP Prod.fst (sptree.toAList s1)) live flive = some (c, d) := by
  intro f live flive s1 s2 a b he hi hs hc
  have hu := check_partial_col_success_INJ_lemma a b _ _ _ f ⟨he, hi, hc⟩
  rw [set_MAP_FST_toAList_eq_domain] at hu
  apply Aux.M12PartB.partial_succeeds _ _ _ _ he
  rw [set_MAP_FST_toAList_eq_domain]
  exact Aux.M12PartB.inj_subset hu (by
    intro x hx; rcases hx with hx | hx
    · exact Or.inl (hs x hx)
    · exact Or.inr hx)

/- HOL4: !lt live flive live' flive' f. domain flive = IMAGE f (domain live) /\
    INJ f (domain live) UNIV /\ check_live_tree f lt live flive = SOME (live',flive') ==>
    domain flive' = IMAGE f (domain live') /\ INJ f (domain live') UNIV -/
theorem check_live_tree_success : ∀ lt live flive live' flive' f,
    sptree.domain flive = IMAGE f (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV ∧
    check_live_tree f lt live flive = some (live', flive') →
    sptree.domain flive' = IMAGE f (sptree.domain live') ∧ INJ f (sptree.domain live') UNIV := by
  intro lt
  induction lt with
  | Writes l =>
    intro live flive live' flive' f ⟨he, hi, hc⟩
    cases hp : check_partial_col f l live flive with
    | none => simp [check_live_tree, hp] at hc
    | some p =>
      simp only [check_live_tree, hp, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      refine ⟨numset_list_delete_IMAGE f l live flive p he hi hp, ?_⟩
      apply Aux.M12PartB.inj_subset hi
      rw [domain_numset_list_delete]
      exact fun _ h => h.1
  | Reads l =>
    intro live flive live' flive' f ⟨he, hi, hc⟩
    exact ⟨check_partial_col_IMAGE f l live flive live' flive' he hc,
      Aux.M12PartB.partial_inj f l live flive live' flive' he hi hc⟩
  | Branch t1 t2 ih1 ih2 =>
    intro live flive live' flive' f ⟨he, hi, hc⟩
    cases h1 : check_live_tree f t1 live flive with
    | none => simp [check_live_tree, h1] at hc
    | some p1 =>
      obtain ⟨l1, f1⟩ := p1
      cases h2 : check_live_tree f t2 live flive with
      | none => simp [check_live_tree, h1, h2] at hc
      | some p2 =>
        obtain ⟨l2, f2⟩ := p2
        simp only [check_live_tree, h1, h2] at hc
        have h := ih1 _ _ _ _ f ⟨he, hi, h1⟩
        exact ⟨check_partial_col_IMAGE _ _ _ _ _ _ h.1 hc,
          Aux.M12PartB.partial_inj _ _ _ _ _ _ h.1 h.2 hc⟩
  | Seq t1 t2 ih1 ih2 =>
    intro live flive live' flive' f ⟨he, hi, hc⟩
    cases h2 : check_live_tree f t2 live flive with
    | none => simp [check_live_tree, h2] at hc
    | some p2 =>
      obtain ⟨l2, f2⟩ := p2
      simp only [check_live_tree, h2] at hc
      have h := ih2 _ _ _ _ f ⟨he, hi, h2⟩
      exact ih1 _ _ _ _ f ⟨h.1, h.2, hc⟩

/- HOL4: !f l. ALL_DISTINCT (MAP f l) ==> INJ f (set l) UNIV -/
theorem ALL_DISTINCT_INJ_MAP {α β : Type} : ∀ (f : α → β) l,
    ALL_DISTINCT (MAP f l) → INJ f (LIST_TO_SET l) UNIV := by
  intro f l hd
  have uniq : ∀ xs : List α, ALL_DISTINCT (MAP f xs) → ∀ a b, MEM a xs → MEM b xs →
      f a = f b → a = b := by
    intro xs
    induction xs with
    | nil => simp [HOL.MEM]
    | cons z zs ih =>
      intro h a b ha hb heq
      simp only [ALL_DISTINCT, MAP] at h
      simp only [HOL.MEM, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exfalso; apply h.1; apply (List.mem_map).2; exact ⟨b, hb, heq.symm⟩
      · exfalso; apply h.1; apply (List.mem_map).2; exact ⟨a, ha, heq⟩
      · exact ih h.2 _ _ ha hb heq
  constructor
  · intro x hx; trivial
  · intro a b ha hb heq
    apply uniq l hd a b
    · simpa [HOL.LIST_TO_SET, HOL.MEM] using ha
    · simpa [HOL.LIST_TO_SET, HOL.MEM] using hb
    · exact heq

/- HOL4: !f live live' flive'. check_col f live = SOME (live', flive') ==>
    domain flive' = IMAGE f (domain live') /\ INJ f (domain live') UNIV -/
theorem check_col_output {α : Type} : ∀ f (live live' : spt α) flive',
    check_col f live = some (live', flive') →
    sptree.domain flive' = IMAGE f (sptree.domain live') ∧ INJ f (sptree.domain live') UNIV := by
  intro f live live' flive' hc
  simp only [check_col] at hc
  split at hc
  · rename_i hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    constructor
    · rw [Aux.M12PartB.domain_unit_fromAList, ← set_MAP_FST_toAList_eq_domain]
      funext x
      apply propext
      simp only [LIST_TO_SET, MAP, IMAGE, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, rfl, p, hp, rfl⟩
      · rintro ⟨y, rfl, p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rw [← set_MAP_FST_toAList_eq_domain]
      apply ALL_DISTINCT_INJ_MAP
      simpa only [MAP, List.map_map, Function.comp_def] using hd
  · simp at hc

/- HOL4: !f live. INJ f (domain live) UNIV ==> ?flive. check_col f live = SOME (live, flive) -/
theorem check_col_success {α : Type} : ∀ f (live : spt α),
    INJ f (sptree.domain live) UNIV → ∃ flive, check_col f live = some (live, flive) := by
  intro f live hi
  have hd := Aux.M12PartB.entry_keys_distinct live
  simp only [Aux.M12PartB.entry_keys, ← Aux.M12PartB.toAList_entries] at hd
  have hn : ALL_DISTINCT (MAP (fun p => f p.1) (sptree.toAList live)) := by
    apply (Aux.M12PartB.all_distinct_iff_nodup _).2
    have hm := Aux.M12PartB.nodup_map_on f _ hd (by
      intro a ha b hb he
      apply hi.2 a b _ _ he
      · rw [← set_MAP_FST_toAList_eq_domain]; exact ha
      · rw [← set_MAP_FST_toAList_eq_domain]; exact hb)
    simpa only [Aux.M12PartB.entry_keys, MAP, List.map_map, Function.comp_def] using hm
  simp only [check_col, hn, if_pos]
  exact ⟨_, rfl⟩

/- HOL4: !f ct live flive livein flivein. domain flive = IMAGE f (domain live) /\
    INJ f (domain live) UNIV /\ check_clash_tree f ct live flive = SOME (livein, flivein) ==>
    domain flivein = IMAGE f (domain livein) /\ INJ f (domain livein) UNIV -/
theorem check_clash_tree_output : ∀ f ct live flive livein flivein,
    sptree.domain flive = IMAGE f (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV ∧
    check_clash_tree f ct live flive = some (livein, flivein) →
    sptree.domain flivein = IMAGE f (sptree.domain livein) ∧ INJ f (sptree.domain livein) UNIV := by
  intro f ct
  induction ct with
  | Delta w r =>
    intro live flive livein flivein ⟨he, hi, hc⟩
    cases hp : check_partial_col f w live flive with
    | none => simp [check_clash_tree, hp] at hc
    | some p =>
      simp only [check_clash_tree, hp] at hc
      have hed := numset_list_delete_IMAGE f w live flive p he hi hp
      have hid : INJ f (sptree.domain (numset_list_delete w live)) UNIV := by
        apply Aux.M12PartB.inj_subset hi
        rw [domain_numset_list_delete]
        exact fun _ h => h.1
      exact ⟨check_partial_col_IMAGE _ _ _ _ _ _ hed hc,
        Aux.M12PartB.partial_inj _ _ _ _ _ _ hed hid hc⟩
  | Set s =>
    intro live flive livein flivein ⟨he, hi, hc⟩
    exact check_col_output _ _ _ _ hc
  | Branch opt t1 t2 ih1 ih2 =>
    intro live flive livein flivein ⟨he, hi, hc⟩
    cases h1 : check_clash_tree f t1 live flive with
    | none => simp [check_clash_tree, h1] at hc
    | some p1 =>
      obtain ⟨l1, f1⟩ := p1
      cases h2 : check_clash_tree f t2 live flive with
      | none => simp [check_clash_tree, h1, h2] at hc
      | some p2 =>
        obtain ⟨l2, f2⟩ := p2
        cases opt with
        | none =>
          simp only [check_clash_tree, h1, h2] at hc
          have h := ih1 _ _ _ _ ⟨he, hi, h1⟩
          exact ⟨check_partial_col_IMAGE _ _ _ _ _ _ h.1 hc,
            Aux.M12PartB.partial_inj _ _ _ _ _ _ h.1 h.2 hc⟩
        | some s =>
          simp only [check_clash_tree, h1, h2] at hc
          exact check_col_output _ _ _ _ hc
  | Seq t1 t2 ih1 ih2 =>
    intro live flive livein flivein ⟨he, hi, hc⟩
    cases h2 : check_clash_tree f t2 live flive with
    | none => simp [check_clash_tree, h2] at hc
    | some p2 =>
      obtain ⟨l2, f2⟩ := p2
      simp only [check_clash_tree, h2] at hc
      have h := ih2 _ _ _ _ ⟨he, hi, h2⟩
      exact ih1 _ _ _ _ ⟨h.1, h.2, hc⟩

/- HOL4: !f live flive live' flive' ct livein' flivein'.
    IMAGE f (domain live) = domain flive /\ IMAGE f (domain live') = domain flive' ==>
    INJ f (domain live') UNIV ==> domain live SUBSET domain live' ==>
    check_live_tree f (get_live_tree ct) live' flive' = SOME (livein', flivein') ==>
    ?livein flivein. check_clash_tree f ct live flive = SOME (livein, flivein) /\ domain livein SUBSET domain livein' -/
theorem get_live_tree_correct_lemma : ∀ f live flive live' flive' ct livein' flivein',
    IMAGE f (sptree.domain live) = sptree.domain flive ∧ IMAGE f (sptree.domain live') = sptree.domain flive' →
    INJ f (sptree.domain live') UNIV → SUBSET (sptree.domain live) (sptree.domain live') →
    check_live_tree f (get_live_tree ct) live' flive' = some (livein', flivein') →
    ∃ livein flivein, check_clash_tree f ct live flive = some (livein, flivein) ∧ SUBSET (sptree.domain livein) (sptree.domain livein') := by
  intro f live flive live' flive' ct
  induction ct generalizing live flive live' flive' with
  | Delta w r =>
    intro li fi he hi hs hc
    cases hp : check_partial_col f w live' flive' with
    | none => simp [get_live_tree, check_live_tree, hp] at hc
    | some p =>
      simp only [get_live_tree, check_live_tree, hp] at hc
      obtain ⟨a, fa, ha⟩ := check_partial_col_input_monotone f live flive live' flive' w p he hs hi hp
      have hd1 := numset_list_delete_IMAGE f w live flive (a, fa) he.1.symm
        (Aux.M12PartB.inj_subset hi hs) ha
      have hd2 := numset_list_delete_IMAGE f w live' flive' p he.2.symm hi hp
      have hds : SUBSET (sptree.domain (numset_list_delete w live))
          (sptree.domain (numset_list_delete w live')) := by
        rw [domain_numset_list_delete, domain_numset_list_delete]
        exact fun x hx => ⟨hs x hx.1, hx.2⟩
      have hdi : INJ f (sptree.domain (numset_list_delete w live')) UNIV := by
        apply Aux.M12PartB.inj_subset hi
        rw [domain_numset_list_delete]
        exact fun _ h => h.1
      obtain ⟨b, fb, hb⟩ := check_partial_col_input_monotone f _ _ _ _ r (li, fi)
        ⟨hd1.symm, hd2.symm⟩ hds hdi hc
      refine ⟨b, fb, by simp only [check_clash_tree, ha]; exact hb, ?_⟩
      rw [Aux.M12PartB.partial_eq _ _ _ _ _ _ hb,
        Aux.M12PartB.partial_eq _ _ _ _ _ _ hc, domain_numset_list_insert, domain_numset_list_insert]
      exact fun x hx => hx.elim Or.inl (fun hx => Or.inr (hds x hx))
  | Set cut =>
    intro li fi he hi hs hc
    simp only [get_live_tree, check_live_tree] at hc
    have hinj := check_partial_col_success_INJ_lemma li fi _ _ _ f ⟨he.2.symm, hi, hc⟩
    rw [set_MAP_FST_toAList_eq_domain] at hinj
    obtain ⟨fc, hcol⟩ := check_col_success f cut
      (Aux.M12PartB.inj_subset hinj (fun _ h => Or.inl h))
    refine ⟨cut, fc, hcol, ?_⟩
    rw [Aux.M12PartB.partial_eq _ _ _ _ _ _ hc, domain_numset_list_insert,
      set_MAP_FST_toAList_eq_domain]
    exact fun _ h => Or.inl h
  | Branch opt t1 t2 ih1 ih2 =>
    intro li fi he hi hs hc
    have hbranch : ∀ lm fm,
        check_live_tree f (.Branch (get_live_tree t1) (get_live_tree t2)) live' flive' = some (lm, fm) →
        ∃ a b, check_clash_tree f (.Branch none t1 t2) live flive = some (a, b) ∧
          SUBSET (sptree.domain a) (sptree.domain lm) := by
      intro lm fm hm
      cases h1 : check_live_tree f (get_live_tree t1) live' flive' with
      | none => simp [check_live_tree, h1] at hm
      | some p1 =>
        obtain ⟨l1, f1⟩ := p1
        cases h2 : check_live_tree f (get_live_tree t2) live' flive' with
        | none => simp [check_live_tree, h1, h2] at hm
        | some p2 =>
          obtain ⟨l2, f2⟩ := p2
          simp only [check_live_tree, h1, h2] at hm
          obtain ⟨a1, b1, ha1, hs1⟩ := ih1 _ _ _ _ _ _ he hi hs h1
          obtain ⟨a2, b2, ha2, hs2⟩ := ih2 _ _ _ _ _ _ he hi hs h2
          have hc1 := check_live_tree_success _ _ _ _ _ _ ⟨he.2.symm, hi, h1⟩
          have ha1inv := check_clash_tree_output _ _ _ _ _ _
            ⟨he.1.symm, Aux.M12PartB.inj_subset hi hs, ha1⟩
          have hu := check_partial_col_success_INJ_lemma lm fm _ _ _ f ⟨hc1.1, hc1.2, hm⟩
          rw [branch_domain] at hu
          obtain ⟨a, b, hab⟩ := Aux.M12PartB.partial_succeeds f
            (MAP Prod.fst (sptree.toAList (sptree.difference a2 a1))) a1 b1 ha1inv.1 (by
              rw [branch_domain]
              apply Aux.M12PartB.inj_subset hu
              intro x hx
              exact hx.elim (fun hx => Or.inl (hs1 x hx)) (fun hx => Or.inr (hs2 x hx)))
          refine ⟨a, b, by simp only [check_clash_tree, ha1, ha2]; exact hab, ?_⟩
          rw [check_partial_col_branch_domain _ _ _ _ _ _ hab,
            check_partial_col_branch_domain _ _ _ _ _ _ hm]
          exact fun x hx => hx.elim (fun hx => Or.inl (hs1 x hx)) (fun hx => Or.inr (hs2 x hx))
    cases opt with
    | none => exact hbranch li fi hc
    | some cut =>
      change (match check_live_tree f (.Branch (get_live_tree t1) (get_live_tree t2)) live' flive' with
        | none => none
        | some (a, b) => check_partial_col f (MAP Prod.fst (sptree.toAList cut)) a b) = some (li, fi) at hc
      cases hm : check_live_tree f (.Branch (get_live_tree t1) (get_live_tree t2)) live' flive' with
      | none => rw [hm] at hc; cases hc
      | some p =>
        obtain ⟨lm, fm⟩ := p
        rw [hm] at hc
        have hmi := check_live_tree_success _ _ _ _ _ _ ⟨he.2.symm, hi, hm⟩
        have hci := check_partial_col_success_INJ_lemma li fi _ _ _ f ⟨hmi.1, hmi.2, hc⟩
        rw [set_MAP_FST_toAList_eq_domain] at hci
        obtain ⟨fc, hcol⟩ := check_col_success f cut
          (Aux.M12PartB.inj_subset hci (fun _ h => Or.inl h))
        have hsub : SUBSET (sptree.domain cut) (sptree.domain li) := by
          rw [Aux.M12PartB.partial_eq _ _ _ _ _ _ hc, domain_numset_list_insert,
            set_MAP_FST_toAList_eq_domain]
          exact fun _ h => Or.inl h
        obtain ⟨a, b, hab, _⟩ := hbranch lm fm hm
        cases ha1 : check_clash_tree f t1 live flive with
        | none => simp [check_clash_tree, ha1] at hab
        | some p1 =>
          obtain ⟨a1, b1⟩ := p1
          cases ha2 : check_clash_tree f t2 live flive with
          | none => simp [check_clash_tree, ha1, ha2] at hab
          | some p2 =>
            obtain ⟨a2, b2⟩ := p2
            exact ⟨cut, fc, by simp only [check_clash_tree, ha1, ha2]; exact hcol, hsub⟩
  | Seq t1 t2 ih1 ih2 =>
    intro li fi he hi hs hc
    cases h2 : check_live_tree f (get_live_tree t2) live' flive' with
    | none => simp [get_live_tree, check_live_tree, h2] at hc
    | some p2 =>
      obtain ⟨l2, f2⟩ := p2
      simp only [get_live_tree, check_live_tree, h2] at hc
      obtain ⟨a2, b2, ha2, hs2⟩ := ih2 _ _ _ _ _ _ he hi hs h2
      have hc2 := check_live_tree_success _ _ _ _ _ _ ⟨he.2.symm, hi, h2⟩
      have ha2inv := check_clash_tree_output _ _ _ _ _ _
        ⟨he.1.symm, Aux.M12PartB.inj_subset hi hs, ha2⟩
      obtain ⟨a1, b1, ha1, hs1⟩ := ih1 _ _ _ _ _ _ ⟨ha2inv.1.symm, hc2.1.symm⟩ hc2.2 hs2 hc
      exact ⟨a1, b1, by simp only [check_clash_tree, ha2]; exact ha1, hs1⟩

/- HOL4: !f live flive ct livein flivein. IMAGE f (domain live) = domain flive ==>
    INJ f (domain live) UNIV ==> check_live_tree f (get_live_tree ct) live flive = SOME (livein, flivein) ==>
    ?livein' flivein'. check_clash_tree f ct live flive = SOME (livein', flivein') -/
theorem get_live_tree_correct : ∀ f live flive ct livein flivein,
    IMAGE f (sptree.domain live) = sptree.domain flive → INJ f (sptree.domain live) UNIV →
    check_live_tree f (get_live_tree ct) live flive = some (livein, flivein) →
    ∃ livein' flivein', check_clash_tree f ct live flive = some (livein', flivein') := by
  intro f live flive ct livein flivein he hi hc
  obtain ⟨a, b, hab, hs⟩ := get_live_tree_correct_lemma f live flive live flive ct livein flivein
    ⟨he, he⟩ hi (fun _ h => h) hc
  exact ⟨a, b, hab⟩

/- HOL4: !f ct livein flivein. check_live_tree f (get_live_tree ct) LN LN = SOME (livein, flivein) ==>
    ?livein' flivein'. check_clash_tree f ct LN LN = SOME (livein', flivein') -/
theorem get_live_tree_correct_LN : ∀ f ct livein flivein,
    check_live_tree f (get_live_tree ct) .LN .LN = some (livein, flivein) →
    ∃ livein' flivein', check_clash_tree f ct .LN .LN = some (livein', flivein') := by
  intro f ct livein flivein hc
  apply get_live_tree_correct f .LN .LN ct livein flivein _ _ hc
  · funext x; simp [sptree.domain, IMAGE, EMPTY]
  · exact ⟨fun _ _ => trivial, fun _ _ h => False.elim h⟩

/- HOL4: !f l live flive liveout fliveout. check_partial_col f l live flive = SOME (liveout, fliveout) ==>
    liveout = numset_list_insert l live -/
theorem check_partial_col_numset_list_insert : ∀ f l live flive liveout fliveout,
    check_partial_col f l live flive = some (liveout, fliveout) → liveout = numset_list_insert l live := by
  intro f l live flive liveout fliveout hc
  exact Aux.M12PartB.partial_eq f l live flive liveout fliveout hc

/- HOL4: !f lt live flive liveout fliveout. check_live_tree f lt live flive = SOME (liveout, fliveout) ==>
    liveout = get_live_backward lt live -/
theorem check_live_tree_eq_get_live_backward : ∀ f lt live flive liveout fliveout,
    check_live_tree f lt live flive = some (liveout, fliveout) → liveout = get_live_backward lt live := by
  intro f lt
  induction lt with
  | Writes l =>
    intro live flive liveout fliveout hc
    cases hp : check_partial_col f l live flive <;> simp [check_live_tree, hp] at hc
    exact hc.1.symm
  | Reads l => exact fun _ _ _ _ h => check_partial_col_numset_list_insert _ _ _ _ _ _ h
  | Branch t1 t2 ih1 ih2 =>
    intro live flive liveout fliveout hc
    cases h1 : check_live_tree f t1 live flive with
    | none => simp [check_live_tree, h1] at hc
    | some p1 =>
      obtain ⟨l1, f1⟩ := p1
      cases h2 : check_live_tree f t2 live flive with
      | none => simp [check_live_tree, h1, h2] at hc
      | some p2 =>
        obtain ⟨l2, f2⟩ := p2
        simp only [check_live_tree, h1, h2] at hc
        rw [check_partial_col_numset_list_insert _ _ _ _ _ _ hc, ih1 _ _ _ _ h1, ih2 _ _ _ _ h2]
        rfl
  | Seq t1 t2 ih1 ih2 =>
    intro live flive liveout fliveout hc
    cases h2 : check_live_tree f t2 live flive with
    | none => simp [check_live_tree, h2] at hc
    | some p2 =>
      obtain ⟨l2, f2⟩ := p2
      simp only [check_live_tree, h2] at hc
      rw [ih1 _ _ _ _ hc, ih2 _ _ _ _ h2]
      rfl

/- HOL4: !lt. domain (get_live_backward (fix_domination lt) LN) = EMPTY -/
theorem fix_domination_fixes_domination : ∀ lt,
    sptree.domain (get_live_backward (fix_domination lt) .LN) = EMPTY := by
  intro lt
  simp only [fix_domination]
  split
  · rename_i h
    rw [h]
    rfl
  · simp only [get_live_backward, domain_numset_list_delete, set_MAP_FST_toAList_eq_domain]
    funext x
    apply propext
    simp [DIFF, EMPTY]

/- HOL4: !f lt liveout fliveout. check_live_tree f (fix_domination lt) LN LN = SOME (liveout, fliveout) ==>
    ?liveout' fliveout'. check_live_tree f lt LN LN = SOME (liveout', fliveout') -/
theorem fix_domination_check_live_tree : ∀ f lt liveout fliveout,
    check_live_tree f (fix_domination lt) .LN .LN = some (liveout, fliveout) →
    ∃ liveout' fliveout', check_live_tree f lt .LN .LN = some (liveout', fliveout') := by
  intro f lt liveout fliveout hc
  simp only [fix_domination] at hc
  split at hc
  · exact ⟨liveout, fliveout, hc⟩
  · cases hp : check_live_tree f lt .LN .LN with
    | none => simp [check_live_tree, hp] at hc
    | some p => obtain ⟨a, b⟩ := p; exact ⟨a, b, rfl⟩

/- HOL4: !lt. 0 <= size_of_live_tree lt -/
theorem size_of_live_tree_positive : ∀ lt, 0 ≤ size_of_live_tree lt := by
  intro lt
  induction lt with
  | Writes _ => simp [size_of_live_tree]
  | Reads _ => simp [size_of_live_tree]
  | Branch a b iha ihb => exact Int.add_nonneg iha ihb
  | Seq a b iha ihb => exact Int.add_nonneg iha ihb

/- HOL4: !P Q lt n live. (!n' live'. P n' live' ==> Q n' live') /\
    check_number_property_strong P lt n live ==> check_number_property_strong Q lt n live -/
theorem check_number_property_strong_monotone_weak : ∀ P Q lt n live,
    (∀ n' live', P n' live' → Q n' live') ∧ check_number_property_strong P lt n live →
    check_number_property_strong Q lt n live := by
  intro P Q lt
  induction lt with
  | Writes l | Reads l =>
    intro n live h
    simp only [check_number_property_strong] at h ⊢
    exact h.1 _ _ h.2
  | Branch a b iha ihb =>
    intro n live h
    simp only [check_number_property_strong] at h ⊢
    exact ⟨iha _ _ ⟨h.1, h.2.1⟩, ihb _ _ ⟨h.1, h.2.2.1⟩, h.1 _ _ h.2.2.2⟩
  | Seq a b iha ihb =>
    intro n live h
    simp only [check_number_property_strong] at h ⊢
    exact ⟨iha _ _ ⟨h.1, h.2.1⟩, ihb _ _ ⟨h.1, h.2.2⟩⟩

/- HOL4: !P Q lt n live. (!n' live'. (n - size_of_live_tree lt) <= n' /\ P n' live' ==> Q n' live') /\
    check_number_property_strong P lt n live ==> check_number_property_strong Q lt n live -/
theorem check_number_property_strong_monotone : ∀ P Q lt n live,
    (∀ n' live', n - size_of_live_tree lt ≤ n' ∧ P n' live' → Q n' live') ∧ check_number_property_strong P lt n live →
    check_number_property_strong Q lt n live := by
  intro P Q lt
  induction lt with
  | Writes l | Reads l =>
    intro n live ⟨hm, hc⟩
    exact hm _ _ ⟨Int.le_refl _, hc⟩
  | Branch t1 t2 ih1 ih2 =>
    intro n live ⟨hm, hc⟩
    simp only [check_number_property_strong] at hc ⊢
    refine ⟨ih1 _ _ ⟨?_, hc.1⟩, ih2 _ _ ⟨?_, hc.2.1⟩, hm _ _ ⟨Int.le_refl _, hc.2.2⟩⟩
    · intro n' live' ⟨hn, hp⟩
      apply hm _ _ ⟨?_, hp⟩
      simp only [size_of_live_tree]
      omega
    · intro n' live' ⟨hn, hp⟩
      have hs := size_of_live_tree_positive t1
      apply hm _ _ ⟨?_, hp⟩
      simp only [size_of_live_tree]
      omega
  | Seq t1 t2 ih1 ih2 =>
    intro n live ⟨hm, hc⟩
    simp only [check_number_property_strong] at hc ⊢
    refine ⟨ih1 _ _ ⟨?_, hc.1⟩, ih2 _ _ ⟨?_, hc.2⟩⟩
    · intro n' live' ⟨hn, hp⟩
      apply hm _ _ ⟨?_, hp⟩
      simp only [size_of_live_tree]
      omega
    · intro n' live' ⟨hn, hp⟩
      have hs := size_of_live_tree_positive t1
      apply hm _ _ ⟨?_, hp⟩
      simp only [size_of_live_tree]
      omega

/- HOL4: !P lt n live. check_number_property_strong P lt n live ==>
    P (n - size_of_live_tree lt) (get_live_backward lt live) -/
theorem check_number_property_strong_end : ∀ P lt n live,
    check_number_property_strong P lt n live → P (n - size_of_live_tree lt) (get_live_backward lt live) := by
  intro P lt
  induction lt with
  | Writes l | Reads l => intro n live hc; exact hc
  | Branch t1 t2 ih1 ih2 => intro n live hc; exact hc.2.2
  | Seq t1 t2 ih1 ih2 =>
    intro n live hc
    have h := ih1 _ _ hc.1
    simpa only [size_of_live_tree, get_live_backward, Int.sub_sub, Int.add_comm] using h

/- HOL4: !P Q lt n live. (!n' live'. P n' live' ==> Q n' live') /\
    check_number_property P lt n live ==> check_number_property Q lt n live -/
theorem check_number_property_monotone_weak : ∀ P Q lt n live,
    (∀ n' live', P n' live' → Q n' live') ∧ check_number_property P lt n live → check_number_property Q lt n live := by
  intro P Q lt
  induction lt with
  | Writes l | Reads l =>
    intro n live h
    simp only [check_number_property] at h ⊢
    exact h.1 _ _ h.2
  | Branch a b iha ihb =>
    intro n live h
    simp only [check_number_property] at h ⊢
    exact ⟨iha _ _ ⟨h.1, h.2.1⟩, ihb _ _ ⟨h.1, h.2.2⟩⟩
  | Seq a b iha ihb =>
    intro n live h
    simp only [check_number_property] at h ⊢
    exact ⟨iha _ _ ⟨h.1, h.2.1⟩, ihb _ _ ⟨h.1, h.2.2⟩⟩

/- HOL4: !r l v s. lookup r (numset_list_add_if l v s P) =
    if MEM r l then case lookup r s of (SOME vr) => if P v vr then SOME v else SOME vr | NONE => SOME v
    else lookup r s -/
theorem lookup_numset_list_add_if (P : Int → Int → Prop) : ∀ r l v s,
    sptree.lookup r (numset_list_add_if l v s P) =
    if MEM r l then (match sptree.lookup r s with
      | some vr => if P v vr then some v else some vr
      | none => some v) else sptree.lookup r s := by
  intro r l
  induction l with
  | nil => intro v s; simp [numset_list_add_if, MEM]
  | cons a l ih =>
    intro v s
    simp only [numset_list_add_if]
    cases hs : sptree.lookup a s with
    | none =>
      simp only [hs] at ⊢
      rw [ih]
      by_cases hr : r = a
      · subst r; simp [MEM, hs, Aux.lookup_insert]
      · simp [MEM, hr, Aux.lookup_insert]
    | some w =>
      simp only [hs] at ⊢
      split
      · rw [ih]
        by_cases hr : r = a
        · subst r; simp [MEM, hs, Aux.lookup_insert, *]
        · simp [MEM, hr, Aux.lookup_insert]
      · rw [ih]
        by_cases hr : r = a
        · subst r; simp [MEM, hs, *]
        · simp [MEM, hr]

/- HOL4: !r l v s. lookup r (numset_list_add_if_lt l v s) =
    if MEM r l then case lookup r s of (SOME vr) => if v <= vr then SOME v else SOME vr | NONE => SOME v
    else lookup r s -/
theorem lookup_numset_list_add_if_lt : ∀ r l v s,
    sptree.lookup r (numset_list_add_if_lt l v s) =
    if MEM r l then (match sptree.lookup r s with
      | some vr => if v ≤ vr then some v else some vr
      | none => some v) else sptree.lookup r s := by
  intro r l v s
  have h := lookup_numset_list_add_if (· ≤ ·) r l v s
  by_cases hm : MEM r l
  · cases hs : sptree.lookup r s with
    | none => simpa [numset_list_add_if_lt, hm, hs] using h
    | some w =>
      by_cases hw : v ≤ w <;> simpa [numset_list_add_if_lt, hm, hs, hw] using h
  · simpa [numset_list_add_if_lt, hm] using h

/- HOL4: !r l v s. lookup r (numset_list_add_if_gt l v s) =
    if MEM r l then case lookup r s of (SOME vr) => if vr <= v then SOME v else SOME vr | NONE => SOME v
    else lookup r s -/
theorem lookup_numset_list_add_if_gt : ∀ r l v s,
    sptree.lookup r (numset_list_add_if_gt l v s) =
    if MEM r l then (match sptree.lookup r s with
      | some vr => if vr ≤ v then some v else some vr
      | none => some v) else sptree.lookup r s := by
  intro r l v s
  have h := lookup_numset_list_add_if (fun a b => b ≤ a) r l v s
  by_cases hm : MEM r l
  · cases hs : sptree.lookup r s with
    | none => simpa [numset_list_add_if_gt, hm, hs] using h
    | some w =>
      by_cases hw : w ≤ v <;> simpa [numset_list_add_if_gt, hm, hs, hw] using h
  · simpa [numset_list_add_if_gt, hm] using h

/- HOL4: !l v s P. domain (numset_list_add_if l v s P) = set l UNION domain s -/
theorem domain_numset_list_add_if : ∀ l v s P,
    sptree.domain (numset_list_add_if l v s P) = UNION (LIST_TO_SET l) (sptree.domain s) := by
  intro l v s P
  funext x
  apply propext
  simp only [Aux.domain_iff, lookup_numset_list_add_if, UNION, LIST_TO_SET, MEM]
  by_cases hm : x ∈ l
  · simp only [hm, if_pos, true_or]
    cases sptree.lookup x s with
    | none => simp
    | some w => by_cases hw : P v w <;> simp [hw]
  · simp [hm]

/- HOL4: !l v s. domain (numset_list_add_if_lt l v s) = set l UNION domain s -/
theorem domain_numset_list_add_if_lt : ∀ l v s,
    sptree.domain (numset_list_add_if_lt l v s) = UNION (LIST_TO_SET l) (sptree.domain s) := by
  intro l v s
  exact domain_numset_list_add_if l v s (· ≤ ·)

/- HOL4: !l v s. domain (numset_list_add_if_gt l v s) = set l UNION domain s -/
theorem domain_numset_list_add_if_gt : ∀ l v s,
    sptree.domain (numset_list_add_if_gt l v s) = UNION (LIST_TO_SET l) (sptree.domain s) := by
  intro l v s
  exact domain_numset_list_add_if l v s (fun a b => b ≤ a)

/- HOL4: !l s x. lookup x (numset_list_delete l s) = if MEM x l then NONE else lookup x s -/
theorem lookup_numset_list_delete {α : Type} : ∀ l (s : spt α) x,
    sptree.lookup x (numset_list_delete l s) = if MEM x l then none else sptree.lookup x s := by
  intro l
  induction l with
  | nil => intro s x; simp [numset_list_delete, MEM]
  | cons a l ih =>
    intro s x
    simp only [numset_list_delete, ih, Aux.lookup_delete, MEM, List.mem_cons]
    by_cases h : x = a <;> by_cases h' : x ∈ l <;> simp [h, h']

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ==> n_out = n_in - (size_of_live_tree lt) -/
theorem get_intervals_nout : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in → n_out = n_in - size_of_live_tree lt := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e no bo eo h
    exact congrArg Prod.fst h
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo h
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    have hn2 := ih2 _ _ _ _ _ _ h2.symm
    simp only [get_intervals, h2] at h
    have hn1 := ih1 _ _ _ _ _ _ h
    simp only [size_of_live_tree]
    omega

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out live.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live ==> n_out = n_in - (size_of_live_tree lt) -/
theorem get_intervals_withlive_nout : ∀ lt n_in beg_in end_in n_out beg_out end_out live,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live → n_out = n_in - size_of_live_tree lt := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e no bo eo live h
    exact congrArg Prod.fst h
  | Branch t1 t2 ih1 ih2 =>
    intro n b e no bo eo live h
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
    have hn2 := ih2 _ _ _ _ _ _ _ h2.symm
    have hn1 := ih1 _ _ _ _ _ _ _ h1.symm
    simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
    simp only [size_of_live_tree]
    omega
  | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo live h
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    have hn2 := ih2 _ _ _ _ _ _ _ h2.symm
    simp only [get_intervals_withlive, h2] at h
    have hn1 := ih1 _ _ _ _ _ _ _ h
    simp only [size_of_live_tree]
    omega

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ==>
    !r v. lookup r end_in = SOME v ==> (?v'. lookup r end_out = SOME v' /\ v <= v') -/
theorem get_intervals_intend_augment : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in →
    ∀ r v, sptree.lookup r end_in = some v → ∃ v', sptree.lookup r end_out = some v' ∧ v ≤ v' := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e no bo eo h
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro r v hv
    rw [lookup_numset_list_add_if_gt]
    by_cases hm : MEM r l
    · simp only [hm, if_pos, hv]
      by_cases hn : v ≤ n
      · exact ⟨n, by simp [hn], hn⟩
      · exact ⟨v, by simp [hn], Int.le_refl _⟩
    · exact ⟨v, by simp [hm, hv], Int.le_refl _⟩
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo h
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    intro r v hv
    obtain ⟨v2, hv2, hle2⟩ := ih2 _ _ _ _ _ _ h2.symm r v hv
    obtain ⟨v1, hv1, hle1⟩ := ih1 _ _ _ _ _ _ h r v2 hv2
    exact ⟨v1, hv1, Int.le_trans hle2 hle1⟩

/- HOL4: !end_out lt n_in live_in.
    check_number_property (\n (live : num_set). !r. r IN domain live ==> ?v. lookup r end_out = SOME v /\ n+1 <= v) lt n_in live_in ==>
    !r. r IN domain (get_live_backward lt live_in) ==> ?v. lookup r end_out = SOME v /\ n_in-(size_of_live_tree lt) <= v -/
theorem check_number_property_intend : ∀ end_out lt n_in live_in,
    check_number_property (fun n live => ∀ r, sptree.domain live r → ∃ v, sptree.lookup r end_out = some v ∧ n + 1 ≤ v) lt n_in live_in →
    ∀ r, sptree.domain (get_live_backward lt live_in) r → ∃ v, sptree.lookup r end_out = some v ∧ n_in - size_of_live_tree lt ≤ v := by
  intro e lt
  induction lt with
  | Writes l | Reads l =>
    intro n live hc r hr
    obtain ⟨v, hv, hn⟩ := hc r hr
    exact ⟨v, hv, by simp only [size_of_live_tree]; omega⟩
  | Branch t1 t2 ih1 ih2 =>
    intro n live hc r hr
    simp only [get_live_backward, domain_numset_list_insert, branch_domain] at hr
    rcases hr with hr | hr
    · obtain ⟨v, hv, hn⟩ := ih1 _ _ hc.1 r hr
      exact ⟨v, hv, by simp only [size_of_live_tree]; omega⟩
    · obtain ⟨v, hv, hn⟩ := ih2 _ _ hc.2 r hr
      have hs := size_of_live_tree_positive t1
      exact ⟨v, hv, by simp only [size_of_live_tree]; omega⟩
  | Seq t1 t2 ih1 ih2 =>
    intro n live hc r hr
    obtain ⟨v, hv, hn⟩ := ih1 _ _ hc.1 r hr
    exact ⟨v, hv, by simp only [size_of_live_tree]; omega⟩

/- HOL4: !lt n_in beg_in end_in live_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in /\
    (!r. r IN domain live_in ==> ?v. lookup r end_in = SOME v /\ n_in <= v) ==>
    check_number_property (\n (live : num_set). !r. r IN domain live ==> ?v. lookup r end_out = SOME v /\ n+1 <= v) lt n_in live_in -/
theorem get_intervals_live_less_end : ∀ lt n_in beg_in end_in live_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ∧
    (∀ r, sptree.domain live_in r → ∃ v, sptree.lookup r end_in = some v ∧ n_in ≤ v) →
    check_number_property (fun n live => ∀ r, sptree.domain live r → ∃ v, sptree.lookup r end_out = some v ∧ n + 1 ≤ v) lt n_in live_in := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e live no bo eo ⟨h, he⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro r hr
    have hr' : MEM r l ∨ sptree.domain live r := by
      simp only [check_number_property, domain_numset_list_delete, domain_numset_list_insert] at hr
      first
      | exact Or.inr hr.1
      | exact hr
    rcases hr' with hm | hm
    · rw [lookup_numset_list_add_if_gt]
      simp only [hm, if_pos]
      cases hs : sptree.lookup r e with
      | none => exact ⟨n, rfl, by omega⟩
      | some v =>
        by_cases hn : v ≤ n
        · exact ⟨n, by simp [hn], by omega⟩
        · exact ⟨v, by simp [hn], by omega⟩
    · obtain ⟨v, hv, hn⟩ := he r hm
      obtain ⟨v', hv', hn'⟩ := get_intervals_intend_augment (.Writes l) n .LN e
        (n - 1) (numset_list_add_if_lt l n .LN) (numset_list_add_if_gt l n e) rfl r v hv
      exact ⟨v', hv', by omega⟩
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, he⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hn := get_intervals_nout _ _ _ _ _ _ _ h2.symm
    have hp := size_of_live_tree_positive t2
    have he2 : ∀ r, sptree.domain live r → ∃ v, sptree.lookup r e2 = some v ∧ n2 ≤ v := by
      intro r hr
      obtain ⟨v, hv, hvn⟩ := he r hr
      obtain ⟨v', hv', hvv⟩ := get_intervals_intend_augment _ _ _ _ _ _ _ h2.symm r v hv
      exact ⟨v', hv', by omega⟩
    constructor
    · simpa only [← hn] using ih1 _ _ _ _ _ _ _ ⟨h, he2⟩
    · apply check_number_property_monotone_weak _ _ _ _ _ ⟨?_, ih2 _ _ _ _ _ _ _ ⟨h2.symm, he⟩⟩
      intro m lv hv r hr
      obtain ⟨v, hv, hvn⟩ := hv r hr
      obtain ⟨v', hv', hvv⟩ := get_intervals_intend_augment _ _ _ _ _ _ _ h r v hv
      exact ⟨v', hv', by omega⟩
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, he⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hn := get_intervals_nout _ _ _ _ _ _ _ h2.symm
    have hc2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, he⟩
    have he2 := check_number_property_intend e2 t2 n live hc2
    constructor
    · apply ih1 _ _ _ _ _ _ _
      exact ⟨by simpa only [← hn] using h, he2⟩
    · apply check_number_property_monotone_weak _ _ _ _ _ ⟨?_, hc2⟩
      intro m lv hv r hr
      obtain ⟨v, hv, hvn⟩ := hv r hr
      obtain ⟨v', hv', hvv⟩ := get_intervals_intend_augment _ _ _ _ _ _ _ h r v hv
      exact ⟨v', hv', by omega⟩

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out live.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) ==>
    (!r. option_CASE (lookup r beg_out) n_out (\x.x) <= option_CASE (lookup r beg_in) n_in (\x.x)) /\
    (!r v. lookup r beg_out = SOME v ==> n_out <= v) -/
theorem get_intervals_withlive_intbeg_reduce : ∀ lt n_in beg_in end_in n_out beg_out end_out live,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) →
    (∀ r, (sptree.lookup r beg_out).getD n_out ≤ (sptree.lookup r beg_in).getD n_in) ∧
    (∀ r v, sptree.lookup r beg_out = some v → n_out ≤ v) := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e no bo eo live ⟨h, hb⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    constructor
    · intro r
      rw [lookup_numset_list_add_if_lt]
      cases hs : sptree.lookup r b with
      | none => by_cases hm : MEM r l <;> simp [hm] <;> omega
      | some v =>
        have hv := hb r v hs
        by_cases hm : MEM r l <;> by_cases hn : n ≤ v <;> simp [hm, hn] <;> omega
    · intro r v hv
      rw [lookup_numset_list_add_if_lt] at hv
      by_cases hm : MEM r l
      · simp only [hm, if_pos] at hv
        cases hs : sptree.lookup r b with
        | none => simp [hs] at hv; omega
        | some w =>
          simp only [hs] at hv
          by_cases hn : n ≤ w <;> simp [hn] at hv
          · omega
          · have := hb _ _ hs; omega
      · simp only [hm, if_neg] at hv
        have := hb _ _ hv
        omega
  | Reads l =>
    intro n b e no bo eo live ⟨h, hb⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    apply Aux.M12PartB.erasure_bounds b _ n (n - 1) (by omega) hb
    intro r v hv
    rw [lookup_numset_list_delete] at hv
    by_cases hm : MEM r l <;> simp_all
  | Branch t1 t2 ih1 ih2 =>
    intro n b e no bo eo live ⟨h, hb⟩
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
    have hi2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hd2 := Aux.M12PartB.difference_bounds b2 live n2 hi2.2
    have hi1 := ih1 _ _ _ _ _ _ _ ⟨h1.symm, hd2.2⟩
    have hd1 := Aux.M12PartB.difference_bounds b1
      (sptree.union (get_live_backward t1 live) (get_live_backward t2 live)) n1 hi1.2
    simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨fun r => Int.le_trans (hd1.1 r)
      (Int.le_trans (hi1.1 r) (Int.le_trans (hd2.1 r) (hi2.1 r))), hd1.2⟩
  | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo live ⟨h, hb⟩
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    simp only [get_intervals_withlive, h2] at h
    have hi2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hi1 := ih1 _ _ _ _ _ _ _ ⟨h, hi2.2⟩
    exact ⟨fun r => Int.le_trans (hi1.1 r) (hi2.1 r), hi1.2⟩

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out live.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) ==> (!r v. lookup r beg_out = SOME v ==> n_out <= v) -/
theorem get_intervals_withlive_intbeg_nout : ∀ lt n_in beg_in end_in n_out beg_out end_out live,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) →
    ∀ r v, sptree.lookup r beg_out = some v → n_out ≤ v := by
  intro lt n b e no bo eo live h
  exact (get_intervals_withlive_intbeg_reduce lt n b e no bo eo live h).2

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) ==> (!r v. lookup r beg_out = SOME v ==> n_out <= v) -/
theorem get_intervals_intbeg_nout : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) →
    ∀ r v, sptree.lookup r beg_out = some v → n_out ≤ v := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e no bo eo ⟨h, hb⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro r v hv
    rw [lookup_numset_list_add_if_lt] at hv
    by_cases hm : MEM r l
    · simp only [hm, if_pos] at hv
      cases hs : sptree.lookup r b with
      | none => simp [hs] at hv; omega
      | some w =>
        simp only [hs] at hv
        by_cases hn : n ≤ w <;> simp [hn] at hv
        · omega
        · have := hb _ _ hs; omega
    · simp only [hm, if_neg] at hv
      have := hb _ _ hv
      omega
  | Reads l =>
    intro n b e no bo eo ⟨h, hb⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro r v hv
    have := hb _ _ hv
    omega
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo ⟨h, hb⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    exact ih1 _ _ _ _ _ _ ⟨h, ih2 _ _ _ _ _ _ ⟨h2.symm, hb⟩⟩

/- HOL4: !lt n_in beg_in end_in live n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live /\
    (!r. r IN domain live ==> r NOTIN domain beg_in) ==>
    (!r. r IN domain (get_live_backward lt live) ==> r NOTIN domain beg_out) -/
theorem get_intervals_withlive_live_intbeg : ∀ lt n_in beg_in end_in live n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live ∧
    (∀ r, sptree.domain live r → ¬ sptree.domain beg_in r) →
    ∀ r, sptree.domain (get_live_backward lt live) r → ¬ sptree.domain beg_out r := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e live no bo eo ⟨h, hd⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [get_live_backward, domain_numset_list_delete, domain_numset_list_add_if_lt,
      DIFF, UNION, LIST_TO_SET]
    intro r ⟨hr, hn⟩ hb
    exact hb.elim hn (hd r hr)
  | Reads l =>
    intro n b e live no bo eo ⟨h, hd⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [get_live_backward, domain_numset_list_insert, domain_numset_list_delete,
      DIFF, UNION, LIST_TO_SET]
    intro r hr ⟨hb, hn⟩
    exact hr.elim hn (fun hr => hd r hr hb)
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hd⟩
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
    simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [get_live_backward, domain_numset_list_insert, branch_domain,
      Aux.M12PartB.domain_difference, Aux.M12PartB.domain_union]
    simp only [DIFF, UNION]
    exact fun r hr hb => hb.2 hr
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hd⟩
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    simp only [get_intervals_withlive, h2] at h
    exact ih1 _ _ _ _ _ _ _ ⟨h, ih2 _ _ _ _ _ _ _ ⟨h2.symm, hd⟩⟩

/- HOL4: !lt n_in beg_in end_in live_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) /\ (!r. r IN domain live_in ==> r NOTIN domain beg_in) ==>
    check_number_property_strong (\n (live : num_set). !r. r IN domain live ==> option_CASE (lookup r beg_out) n_out (\x.x) <= n) lt n_in live_in -/
theorem get_intervals_withlive_beg_less_live : ∀ lt n_in beg_in end_in live_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) ∧
    (∀ r, sptree.domain live_in r → ¬ sptree.domain beg_in r) →
    check_number_property_strong (fun n live => ∀ r, sptree.domain live r → (sptree.lookup r beg_out).getD n_out ≤ n) lt n_in live_in := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e live no bo eo ⟨h, hb, hd⟩
    have hdis := get_intervals_withlive_live_intbeg _ _ _ _ _ _ _ _ ⟨h, hd⟩
    have hn := get_intervals_withlive_nout _ _ _ _ _ _ _ _ h
    intro r hr
    rw [Aux.M12PartB.lookup_none_of_not_domain bo r (hdis r hr)]
    simp only [Option.getD_none]
    simp only [size_of_live_tree] at hn
    exact Int.le_of_eq hn
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hb, hd⟩
    have hdis := get_intervals_withlive_live_intbeg _ _ _ _ _ _ _ _ ⟨h, hd⟩
    have hn := get_intervals_withlive_nout _ _ _ _ _ _ _ _ h
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
    have hn2 := get_intervals_withlive_nout _ _ _ _ _ _ _ _ h2.symm
    have hr2 := get_intervals_withlive_intbeg_reduce _ _ _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hd2 := Aux.M12PartB.difference_bounds b2 live n2 hr2.2
    have hdd : ∀ r, sptree.domain live r → ¬ sptree.domain (sptree.difference b2 live) r := by
      rw [Aux.M12PartB.domain_difference]
      exact fun r hr h => h.2 hr
    have hr1 := get_intervals_withlive_intbeg_reduce _ _ _ _ _ _ _ _ ⟨h1.symm, hd2.2⟩
    have hc1 := ih1 _ _ _ _ _ _ _ ⟨h1.symm, hd2.2, hdd⟩
    have hc2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hb, hd⟩
    have hdf := Aux.M12PartB.difference_bounds b1
      (sptree.union (get_live_backward t1 live) (get_live_backward t2 live)) n1 hr1.2
    simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hn2]
      apply check_number_property_strong_monotone_weak _ _ _ _ _ ⟨?_, hc1⟩
      intro m lv hm r hr
      exact Int.le_trans (hdf.1 r) (hm r hr)
    · apply check_number_property_strong_monotone_weak _ _ _ _ _ ⟨?_, hc2⟩
      intro m lv hm r hr
      exact Int.le_trans (hdf.1 r)
        (Int.le_trans (hr1.1 r) (Int.le_trans (hd2.1 r) (hm r hr)))
    · intro r hr
      rw [Aux.M12PartB.lookup_none_of_not_domain _ r (hdis r hr)]
      exact Int.le_of_eq hn
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hb, hd⟩
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    simp only [get_intervals_withlive, h2] at h
    have hn2 := get_intervals_withlive_nout _ _ _ _ _ _ _ _ h2.symm
    have hb2 := get_intervals_withlive_intbeg_nout _ _ _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hd2 := get_intervals_withlive_live_intbeg _ _ _ _ _ _ _ _ ⟨h2.symm, hd⟩
    have hc1 := ih1 _ _ _ _ _ _ _ ⟨h, hb2, hd2⟩
    have hc2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hb, hd⟩
    have hr1 := get_intervals_withlive_intbeg_reduce _ _ _ _ _ _ _ _ ⟨h, hb2⟩
    refine ⟨by simpa only [← hn2] using hc1, ?_⟩
    apply check_number_property_strong_monotone_weak _ _ _ _ _ ⟨?_, hc2⟩
    intro m lv hm r hr
    exact Int.le_trans (hr1.1 r) (hm r hr)

/- HOL4: !lt n beg end beg' end' n1 beg1 end1 n2 beg2 end2 live.
    (n1, beg1, end1) = get_intervals lt n beg end /\
    (n2, beg2, end2) = get_intervals_withlive lt n beg' end' live ==> n1 = n2 -/
theorem get_intervals_withlive_n_eq_get_intervals_n : ∀ lt n beg «end» beg' end' n1 beg1 end1 n2 beg2 end2 live,
    (n1, beg1, end1) = get_intervals lt n beg «end» ∧
    (n2, beg2, end2) = get_intervals_withlive lt n beg' end' live → n1 = n2 := by
  intro lt n b e b' e' n1 b1 e1 n2 b2 e2 live ⟨h1, h2⟩
  exact (get_intervals_nout _ _ _ _ _ _ _ h1).trans
    (get_intervals_withlive_nout _ _ _ _ _ _ _ _ h2).symm

/- HOL4: !lt n beg beg' end n1 beg1 end1 n2 beg2 end2 live.
    (n1, beg1, end1) = get_intervals lt n beg end /\
    (n2, beg2, end2) = get_intervals_withlive lt n beg' end live ==> end1 = end2 -/
theorem get_intervals_withlive_end_eq_get_intervals_end : ∀ lt n beg beg' «end» n1 beg1 end1 n2 beg2 end2 live,
    (n1, beg1, end1) = get_intervals lt n beg «end» ∧
    (n2, beg2, end2) = get_intervals_withlive lt n beg' «end» live → end1 = end2 := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2⟩
    exact (congrArg (fun p => p.2.2) h1).trans (congrArg (fun p => p.2.2) h2).symm
  | Branch t1 t2 ih1 ih2 =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2⟩
    rcases hp : get_intervals t2 n b e with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n b' e live with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    have he := ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    subst nq; subst eq
    rcases ht : get_intervals_withlive t1 np (sptree.difference bq live) ep live with ⟨nt, bt, et⟩
    simp only [get_intervals, hp] at h1
    simp only [get_intervals_withlive, hq, ht, Prod.mk.injEq] at h2
    exact (ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨h1, ht.symm⟩).trans h2.2.2.symm
  | Seq t1 t2 ih1 ih2 =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2⟩
    rcases hp : get_intervals t2 n b e with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n b' e live with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    have he := ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    subst nq; subst eq
    simp only [get_intervals, hp] at h1
    simp only [get_intervals_withlive, hq] at h2
    exact ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨h1, h2⟩

/- HOL4: !lt n beg beg' end n1 beg1 end1 n2 beg2 end2 live.
    (n1, beg1, end1) = get_intervals lt n beg end /\ (n2, beg2, end2) = get_intervals_withlive lt n beg' end live /\
    (!r v. lookup r beg = SOME v ==> n <= v) /\ (!r v. lookup r beg' = SOME v ==> n <= v) /\
    (!r v1 v2. lookup r beg = SOME v1 /\ lookup r beg' = SOME v2 ==> v1 = v2) ==>
    !r v1 v2. lookup r beg1 = SOME v1 /\ lookup r beg2 = SOME v2 ==> v1 = v2 -/
theorem get_intervals_withlive_beg_eq_get_intervals_beg_when_some : ∀ lt n beg beg' «end» n1 beg1 end1 n2 beg2 end2 live,
    (n1, beg1, end1) = get_intervals lt n beg «end» ∧ (n2, beg2, end2) = get_intervals_withlive lt n beg' «end» live ∧
    (∀ r v, sptree.lookup r beg = some v → n ≤ v) ∧ (∀ r v, sptree.lookup r beg' = some v → n ≤ v) ∧
    (∀ r v1 v2, sptree.lookup r beg = some v1 ∧ sptree.lookup r beg' = some v2 → v1 = v2) →
    ∀ r v1 v2, sptree.lookup r beg1 = some v1 ∧ sptree.lookup r beg2 = some v2 → v1 = v2 := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2, hb, hb', he⟩
    simp only [get_intervals, get_intervals_withlive, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨rfl, rfl, rfl⟩
    intro r v1 v2 ⟨hv1, hv2⟩
    have hmin : ∀ s : spt Int, (∀ r v, sptree.lookup r s = some v → n ≤ v) →
        sptree.lookup r (numset_list_add_if_lt l n s) = if MEM r l then some n else sptree.lookup r s := by
      intro s hs
      rw [lookup_numset_list_add_if_lt]
      cases hk : sptree.lookup r s with
      | none => rfl
      | some v => simp [hs r v hk]
    rw [hmin b hb] at hv1
    rw [hmin b' hb'] at hv2
    by_cases hm : MEM r l
    · simp [hm] at hv1 hv2; omega
    · simp only [hm, if_neg] at hv1 hv2
      exact he r v1 v2 ⟨hv1, hv2⟩
  | Reads l =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2, hb, hb', he⟩
    simp only [get_intervals, get_intervals_withlive, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨rfl, rfl, rfl⟩
    intro r v1 v2 ⟨hv1, hv2⟩
    rw [lookup_numset_list_delete] at hv2
    by_cases hm : MEM r l
    · simp [hm] at hv2
    · exact he r v1 v2 ⟨hv1, by simpa [hm] using hv2⟩
  | Branch t1 t2 ih1 ih2 =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2, hb, hb', he⟩
    rcases hp : get_intervals t2 n b e with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n b' e live with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    have hend := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    subst nq; subst eq
    have he2 := ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hb, hb', he⟩
    have hbp := get_intervals_intbeg_nout _ _ _ _ _ _ _ ⟨hp.symm, hb⟩
    have hbq := get_intervals_withlive_intbeg_nout _ _ _ _ _ _ _ _ ⟨hq.symm, hb'⟩
    have hbd := (Aux.M12PartB.difference_bounds bq live np hbq).2
    rcases ht : get_intervals_withlive t1 np (sptree.difference bq live) ep live with ⟨nt, bt, et⟩
    simp only [get_intervals, hp] at h1
    have he1 := ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨h1, ht.symm, hbp, hbd, by
      intro r v1 v2 ⟨hv1, hv2⟩
      rw [Aux.M12PartB.lookup_difference] at hv2
      cases hs : sptree.lookup r live with
      | none => exact he2 r v1 v2 ⟨hv1, by simpa [hs] using hv2⟩
      | some v => simp [hs] at hv2⟩
    simp only [get_intervals_withlive, hq, ht, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    intro r v1 v2 ⟨hv1, hv2⟩
    rw [Aux.M12PartB.lookup_difference] at hv2
    cases hs : sptree.lookup r (sptree.union (get_live_backward t1 live) (get_live_backward t2 live)) with
    | none => exact he1 r v1 v2 ⟨hv1, by simpa [hs] using hv2⟩
    | some v => simp [hs] at hv2
  | Seq t1 t2 ih1 ih2 =>
    intro n b b' e n1 b1 e1 n2 b2 e2 live ⟨h1, h2, hb, hb', he⟩
    rcases hp : get_intervals t2 n b e with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n b' e live with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    have hend := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm⟩
    subst nq; subst eq
    have he2 := ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hb, hb', he⟩
    have hbp := get_intervals_intbeg_nout _ _ _ _ _ _ _ ⟨hp.symm, hb⟩
    have hbq := get_intervals_withlive_intbeg_nout _ _ _ _ _ _ _ _ ⟨hq.symm, hb'⟩
    simp only [get_intervals, hp] at h1
    simp only [get_intervals_withlive, hq] at h2
    exact ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨h1, h2, hbp, hbq, he2⟩

/- HOL4: !lt n beg_in1 beg_in2 end n1 beg_out1 end1 n2 beg_out2 end2 live.
    (n1, beg_out1, end1) = get_intervals_withlive lt n beg_in1 end live /\
    (n2, beg_out2, end2) = get_intervals lt n beg_in2 end /\ domain beg_in1 SUBSET domain beg_in2 ==>
    domain beg_out1 SUBSET domain beg_out2 -/
theorem get_intervals_withlive_beg_subset_get_intervals_beg : ∀ lt n beg_in1 beg_in2 «end» n1 beg_out1 end1 n2 beg_out2 end2 live,
    (n1, beg_out1, end1) = get_intervals_withlive lt n beg_in1 «end» live ∧
    (n2, beg_out2, end2) = get_intervals lt n beg_in2 «end» ∧ SUBSET (sptree.domain beg_in1) (sptree.domain beg_in2) →
    SUBSET (sptree.domain beg_out1) (sptree.domain beg_out2) := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b b' e no bo eo no' bo' eo' live ⟨h, h', hd⟩
    simp only [get_intervals_withlive, get_intervals, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl, rfl⟩
    rcases h' with ⟨rfl, rfl, rfl⟩
    simp only [domain_numset_list_add_if_lt, UNION]
    exact fun r hr => hr.elim Or.inl (fun hr => Or.inr (hd r hr))
  | Reads l =>
    intro n b b' e no bo eo no' bo' eo' live ⟨h, h', hd⟩
    simp only [get_intervals_withlive, get_intervals, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl, rfl⟩
    rcases h' with ⟨rfl, rfl, rfl⟩
    rw [domain_numset_list_delete]
    exact fun r hr => hd r hr.1
  | Branch t1 t2 ih1 ih2 =>
    intro n b b' e no bo eo no' bo' eo' live ⟨h, h', hd⟩
    rcases hp : get_intervals_withlive t2 n b e live with ⟨np, bp, ep⟩
    rcases hq : get_intervals t2 n b' e with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hq.symm, hp.symm⟩
    have he := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨hq.symm, hp.symm⟩
    subst nq; subst eq
    have hs := ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hd⟩
    rcases ht : get_intervals_withlive t1 np (sptree.difference bp live) ep live with ⟨nt, bt, et⟩
    simp only [get_intervals_withlive, hp, ht, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [get_intervals, hq] at h'
    have hs' := ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨ht.symm, h',
      fun r hr => hs r ((congrFun (Aux.M12PartB.domain_difference bp live) r ▸ hr).1)⟩
    rw [Aux.M12PartB.domain_difference]
    exact fun r hr => hs' r hr.1
  | Seq t1 t2 ih1 ih2 =>
    intro n b b' e no bo eo no' bo' eo' live ⟨h, h', hd⟩
    rcases hp : get_intervals_withlive t2 n b e live with ⟨np, bp, ep⟩
    rcases hq : get_intervals t2 n b' e with ⟨nq, bq, eq⟩
    have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hq.symm, hp.symm⟩
    have he := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨hq.symm, hp.symm⟩
    subst nq; subst eq
    simp only [get_intervals_withlive, hp] at h
    simp only [get_intervals, hq] at h'
    exact ih1 _ _ _ _ _ _ _ _ _ _ _ ⟨h, h', ih2 _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hd⟩⟩

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ==>
    domain beg_out SUBSET (domain beg_in UNION (live_tree_registers lt)) -/
theorem get_intervals_beg_subset_registers : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in →
    SUBSET (sptree.domain beg_out) (UNION (sptree.domain beg_in) (live_tree_registers lt)) := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e no bo eo h
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rw [domain_numset_list_add_if_lt]
    exact fun _ h => h.elim Or.inr Or.inl
  | Reads l =>
    intro n b e no bo eo h
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact fun _ h => Or.inl h
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo h
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    intro r hr
    rcases ih1 _ _ _ _ _ _ h r hr with hr | hr
    · rcases ih2 _ _ _ _ _ _ h2.symm r hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hr)

/- HOL4: !lt n1 beg1 end1 live n2 beg2 end2 (s : int num_map) nout1 begout1 endout1 nout2 begout2 endout2.
    (nout1, begout1, endout1) = get_intervals_withlive lt n1 beg1 end1 live /\
    (nout2, begout2, endout2) = get_intervals_withlive lt n2 beg2 end2 live /\
    domain beg2 SUBSET domain beg1 UNION domain s ==> domain begout2 SUBSET domain begout1 UNION domain s -/
theorem get_intervals_withlive_beg_lipschitz : ∀ lt n1 beg1 end1 live n2 beg2 end2 (s : HOL.num_map Int) nout1 begout1 endout1 nout2 begout2 endout2,
    (nout1, begout1, endout1) = get_intervals_withlive lt n1 beg1 end1 live ∧
    (nout2, begout2, endout2) = get_intervals_withlive lt n2 beg2 end2 live ∧
    SUBSET (sptree.domain beg2) (UNION (sptree.domain beg1) (sptree.domain s)) →
    SUBSET (sptree.domain begout2) (UNION (sptree.domain begout1) (sptree.domain s)) := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e live n' b' e' s no bo eo no' bo' eo' ⟨h, h', hs⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl, rfl⟩
    rcases h' with ⟨rfl, rfl, rfl⟩
    simp only [domain_numset_list_add_if_lt]
    intro r hr
    rcases hr with hr | hr
    · exact Or.inl (Or.inl hr)
    · rcases hs r hr with hr | hr
      · exact Or.inl (Or.inr hr)
      · exact Or.inr hr
  | Reads l =>
    intro n b e live n' b' e' s no bo eo no' bo' eo' ⟨h, h', hs⟩
    simp only [get_intervals_withlive, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl, rfl⟩
    rcases h' with ⟨rfl, rfl, rfl⟩
    simp only [domain_numset_list_delete]
    intro r hr
    rcases hs r hr.1 with ha | hs
    · exact Or.inl ⟨ha, hr.2⟩
    · exact Or.inr hs
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live n' b' e' s no bo eo no' bo' eo' ⟨h, h', hs⟩
    rcases hp : get_intervals_withlive t2 n b e live with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n' b' e' live with ⟨nq, bq, eq⟩
    rcases hp1 : get_intervals_withlive t1 np (sptree.difference bp live) ep live with ⟨np1, bp1, ep1⟩
    rcases hq1 : get_intervals_withlive t1 nq (sptree.difference bq live) eq live with ⟨nq1, bq1, eq1⟩
    have hs2 := ih2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hs⟩
    have hs1 := ih1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp1.symm, hq1.symm,
      Aux.M12PartB.difference_domain_subset bp bq s live hs2⟩
    simp only [get_intervals_withlive, hp, hp1, Prod.mk.injEq] at h
    simp only [get_intervals_withlive, hq, hq1, Prod.mk.injEq] at h'
    rcases h with ⟨rfl, rfl, rfl⟩
    rcases h' with ⟨rfl, rfl, rfl⟩
    exact Aux.M12PartB.difference_domain_subset _ _ _ _ hs1
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live n' b' e' s no bo eo no' bo' eo' ⟨h, h', hs⟩
    rcases hp : get_intervals_withlive t2 n b e live with ⟨np, bp, ep⟩
    rcases hq : get_intervals_withlive t2 n' b' e' live with ⟨nq, bq, eq⟩
    have hs2 := ih2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, hq.symm, hs⟩
    simp only [get_intervals_withlive, hp] at h
    simp only [get_intervals_withlive, hq] at h'
    exact ih1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h, h', hs2⟩

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out live_in.
    domain end_in SUBSET domain beg_in UNION domain live_in /\
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in ==>
    domain end_out SUBSET domain beg_out UNION domain (get_live_backward lt live_in) -/
theorem get_intervals_withlive_registers_subset_beg : ∀ lt n_in beg_in end_in n_out beg_out end_out live_in,
    SUBSET (sptree.domain end_in) (UNION (sptree.domain beg_in) (sptree.domain live_in)) ∧
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in →
    SUBSET (sptree.domain end_out) (UNION (sptree.domain beg_out) (sptree.domain (get_live_backward lt live_in))) := by
  have haux : ∀ lt n b e no bo eo live (extra : HOL.set Nat),
      SUBSET (sptree.domain e) (UNION (sptree.domain b) (UNION (sptree.domain live) extra)) →
      (no, bo, eo) = get_intervals_withlive lt n b e live →
      SUBSET (sptree.domain eo) (UNION (sptree.domain bo)
        (UNION (sptree.domain (get_live_backward lt live)) extra)) := by
    intro lt
    induction lt with
    | Writes l =>
      intro n b e no bo eo live extra hs h
      simp only [get_intervals_withlive, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [get_live_backward, domain_numset_list_add_if_gt, domain_numset_list_add_if_lt,
        domain_numset_list_delete]
      intro r hr
      rcases hr with hr | hr
      · exact Or.inl (Or.inl hr)
      · rcases hs r hr with hr | hr | hr
        · exact Or.inl (Or.inr hr)
        · by_cases hm : MEM r l
          · exact Or.inl (Or.inl hm)
          · exact Or.inr (Or.inl ⟨hr, hm⟩)
        · exact Or.inr (Or.inr hr)
    | Reads l =>
      intro n b e no bo eo live extra hs h
      simp only [get_intervals_withlive, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [get_live_backward, domain_numset_list_add_if_gt, domain_numset_list_insert,
        domain_numset_list_delete]
      intro r hr
      rcases hr with hr | hr
      · exact Or.inr (Or.inl (Or.inl hr))
      · rcases hs r hr with hr | hr | hr
        · by_cases hm : MEM r l
          · exact Or.inr (Or.inl (Or.inl hm))
          · exact Or.inl ⟨hr, hm⟩
        · exact Or.inr (Or.inl (Or.inr hr))
        · exact Or.inr (Or.inr hr)
    | Branch t1 t2 ih1 ih2 =>
      intro n b e no bo eo live extra hs h
      rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
      rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
      have hs2 := ih2 _ _ _ _ _ _ _ extra hs h2.symm
      have hs1 := ih1 _ _ _ _ _ _ _ (UNION (sptree.domain (get_live_backward t2 live)) extra) (by
        rw [Aux.M12PartB.domain_difference]
        intro r hr
        rcases hs2 r hr with hr | hr | hr
        · by_cases hl : sptree.domain live r
          · exact Or.inr (Or.inl hl)
          · exact Or.inl ⟨hr, hl⟩
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr hr))) h1.symm
      simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [get_live_backward, domain_numset_list_insert, branch_domain,
        Aux.M12PartB.domain_difference, Aux.M12PartB.domain_union]
      intro r hr
      rcases hs1 r hr with hr | hr | hr | hr
      · by_cases hl : sptree.domain (get_live_backward t1 live) r ∨ sptree.domain (get_live_backward t2 live) r
        · exact Or.inr (Or.inl hl)
        · exact Or.inl ⟨hr, hl⟩
      · exact Or.inr (Or.inl (Or.inl hr))
      · exact Or.inr (Or.inl (Or.inr hr))
      · exact Or.inr (Or.inr hr)
    | Seq t1 t2 ih1 ih2 =>
      intro n b e no bo eo live extra hs h
      rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
      simp only [get_intervals_withlive, h2] at h
      exact ih1 _ _ _ _ _ _ _ extra (ih2 _ _ _ _ _ _ _ extra hs h2.symm) h
  intro lt n b e no bo eo live ⟨hs, h⟩
  have hh := haux lt n b e no bo eo live EMPTY (by
    intro r hr
    exact (hs r hr).elim Or.inl (fun hr => Or.inr (Or.inl hr))) h
  intro r hr
  rcases hh r hr with hr | hr | hr
  · exact Or.inl hr
  · exact Or.inr hr
  · exact False.elim hr

/- HOL4: !lt n_in beg_in end_in live_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in ==>
    domain end_in UNION live_tree_registers lt SUBSET domain end_out -/
theorem get_intervals_withlive_live_tree_registers_subset_endout : ∀ lt n_in beg_in end_in live_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals_withlive lt n_in beg_in end_in live_in →
    SUBSET (UNION (sptree.domain end_in) (live_tree_registers lt)) (sptree.domain end_out) := by
  intro lt
  induction lt with
  | Writes l | Reads l =>
    intro n b e live no bo eo h
    simp only [get_intervals_withlive, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rw [domain_numset_list_add_if_gt]
    exact fun _ h => h.elim Or.inr Or.inl
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live no bo eo h
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    rcases h1 : get_intervals_withlive t1 n2 (sptree.difference b2 live) e2 live with ⟨n1, b1, e1⟩
    simp only [get_intervals_withlive, h2, h1, Prod.mk.injEq] at h
    rw [h.2.2]
    intro r hr
    apply ih1 _ _ _ _ _ _ _ h1.symm r
    rcases hr with hr | (hr | hr)
    · exact Or.inl (ih2 _ _ _ _ _ _ _ h2.symm r (Or.inl hr))
    · exact Or.inr hr
    · exact Or.inl (ih2 _ _ _ _ _ _ _ h2.symm r (Or.inr hr))
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo h
    rcases h2 : get_intervals_withlive t2 n b e live with ⟨n2, b2, e2⟩
    simp only [get_intervals_withlive, h2] at h
    intro r hr
    apply ih1 _ _ _ _ _ _ _ h r
    rcases hr with hr | (hr | hr)
    · exact Or.inl (ih2 _ _ _ _ _ _ _ h2.symm r (Or.inl hr))
    · exact Or.inr hr
    · exact Or.inl (ih2 _ _ _ _ _ _ _ h2.symm r (Or.inr hr))

/- HOL4: !lt n beg end. (n, beg, end) = get_intervals (fix_domination lt) 0 LN LN ==>
    domain beg = live_tree_registers (fix_domination lt) /\ domain end = live_tree_registers (fix_domination lt) -/
theorem get_intervals_domain_eq_live_tree_registers : ∀ lt n beg «end»,
    (n, beg, «end») = get_intervals (fix_domination lt) 0 .LN .LN →
    sptree.domain beg = live_tree_registers (fix_domination lt) ∧ sptree.domain «end» = live_tree_registers (fix_domination lt) := by
  have upper : ∀ t n b e no bo eo, (no, bo, eo) = get_intervals t n b e →
      SUBSET (sptree.domain eo) (UNION (sptree.domain e) (live_tree_registers t)) := by
    intro t
    induction t with
    | Writes l | Reads l =>
      intro n b e no bo eo h
      simp only [get_intervals, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [domain_numset_list_add_if_gt]
      exact fun _ h => h.elim Or.inr Or.inl
    | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
      intro n b e no bo eo h
      rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
      simp only [get_intervals, h2] at h
      intro r hr
      rcases ih1 _ _ _ _ _ _ h r hr with hr | hr
      · rcases ih2 _ _ _ _ _ _ h2.symm r hr with hr | hr
        · exact Or.inl hr
        · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl hr)
  intro lt n b e h
  rcases hp : get_intervals_withlive (fix_domination lt) 0 .LN .LN .LN with ⟨np, bp, ep⟩
  have he := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨h, hp.symm⟩
  have hlow := get_intervals_withlive_live_tree_registers_subset_endout _ _ _ _ _ _ _ _ hp.symm
  have hbeg := get_intervals_beg_subset_registers _ _ _ _ _ _ _ h
  have hend := upper _ _ _ _ _ _ _ h
  have hsub := get_intervals_withlive_registers_subset_beg (fix_domination lt) 0 .LN .LN np bp ep .LN
    ⟨(fun _ h => False.elim h), hp.symm⟩
  have hbs := get_intervals_withlive_beg_subset_get_intervals_beg _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hp.symm, h, fun _ h => h⟩
  constructor
  · funext r
    apply propext
    constructor
    · intro hr
      exact (hbeg r hr).elim False.elim (fun h => h)
    · intro hr
      have hre := hlow r (Or.inr hr)
      rcases hsub r hre with hrb | hrl
      · exact hbs r hrb
      · rw [fix_domination_fixes_domination] at hrl
        exact False.elim hrl
  · funext r
    apply propext
    constructor
    · intro hr
      exact (hend r hr).elim False.elim (fun h => h)
    · intro hr
      rw [he]
      exact hlow r (Or.inr hr)

/- HOL4: !lt n beg end. (n, beg, end) = get_intervals_withlive (fix_domination lt) 0 LN LN LN ==>
    domain beg = live_tree_registers (fix_domination lt) /\ domain end = live_tree_registers (fix_domination lt) -/
theorem get_intervals_withlive_domain_eq_live_tree_registers : ∀ lt n beg «end»,
    (n, beg, «end») = get_intervals_withlive (fix_domination lt) 0 .LN .LN .LN →
    sptree.domain beg = live_tree_registers (fix_domination lt) ∧ sptree.domain «end» = live_tree_registers (fix_domination lt) := by
  intro lt n b e h
  rcases hp : get_intervals (fix_domination lt) 0 .LN .LN with ⟨np, bp, ep⟩
  have hd := get_intervals_domain_eq_live_tree_registers _ _ _ _ hp.symm
  have he := get_intervals_withlive_end_eq_get_intervals_end _ _ _ _ _ _ _ _ _ _ _ _ ⟨hp.symm, h⟩
  have hb := get_intervals_withlive_registers_subset_beg (fix_domination lt) 0 .LN .LN n b e .LN
    ⟨(fun _ h => False.elim h), h⟩
  have hs := get_intervals_withlive_beg_subset_get_intervals_beg _ _ _ _ _ _ _ _ _ _ _ _
    ⟨h, hp.symm, fun _ h => h⟩
  constructor
  · funext r
    apply propext
    constructor
    · intro hr
      rw [← hd.1]
      exact hs r hr
    · intro hr
      have hre : sptree.domain e r := by rw [← he, hd.2]; exact hr
      rcases hb r hre with hrb | hrl
      · exact hrb
      · rw [fix_domination_fixes_domination] at hrl
        exact False.elim hrl
  · exact he ▸ hd.2

/- HOL4: !lt n beg end n' beg' end'.
    (n, beg, end) = get_intervals_withlive (fix_domination lt) 0 LN LN LN /\
    (n', beg', end') = get_intervals (fix_domination lt) 0 LN LN ==> !(r:num). lookup r beg = lookup r beg' -/
theorem get_intervals_withlive_beg_eq_get_intervals_beg : ∀ lt n beg «end» n' beg' end',
    (n, beg, «end») = get_intervals_withlive (fix_domination lt) 0 .LN .LN .LN ∧
    (n', beg', end') = get_intervals (fix_domination lt) 0 .LN .LN → ∀ (r : Nat), sptree.lookup r beg = sptree.lookup r beg' := by
  intro lt n b e n' b' e' ⟨h, h'⟩ r
  have hd := get_intervals_withlive_domain_eq_live_tree_registers _ _ _ _ h
  have hd' := get_intervals_domain_eq_live_tree_registers _ _ _ _ h'
  have he := get_intervals_withlive_beg_eq_get_intervals_beg_when_some
    (fix_domination lt) 0 .LN .LN .LN n' b' e' n b e .LN
    ⟨h', h, by simp [Aux.lookup_LN], by simp [Aux.lookup_LN], by simp [Aux.lookup_LN]⟩
  have hd_eq : sptree.domain b = sptree.domain b' := hd.1.trans hd'.1.symm
  cases hb : sptree.lookup r b with
  | none =>
    cases hb' : sptree.lookup r b' with
    | none => rfl
    | some v =>
      have hr : sptree.domain b r := by rw [hd_eq]; exact (Aux.domain_iff _ _).2 ⟨v, hb'⟩
      obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 hr
      simp [hb] at hw
  | some v =>
    have hr : sptree.domain b' r := by rw [← hd_eq]; exact (Aux.domain_iff _ _).2 ⟨v, hb⟩
    obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 hr
    have hvw := he r w v ⟨hw, hb⟩
    simp [hw, hvw]

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ==> domain end_in SUBSET domain end_out -/
theorem get_intervals_end_increase : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in → SUBSET (sptree.domain end_in) (sptree.domain end_out) := by
  intro lt n b e no bo eo h r hr
  obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 hr
  obtain ⟨v', hv', _⟩ := get_intervals_intend_augment _ _ _ _ _ _ _ h r v hv
  exact (Aux.domain_iff _ _).2 ⟨v', hv'⟩

/- HOL4: !lt n_in beg_in end_in live_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in /\ domain live_in SUBSET domain end_in ==>
    check_number_property_strong (\n (live:num_set). domain live SUBSET domain end_out) lt n_in live_in -/
theorem check_number_property_subset_endout : ∀ lt n_in beg_in end_in live_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ∧ SUBSET (sptree.domain live_in) (sptree.domain end_in) →
    check_number_property_strong (fun _ live => SUBSET (sptree.domain live) (sptree.domain end_out)) lt n_in live_in := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e live no bo eo ⟨h, hs⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [check_number_property_strong, domain_numset_list_delete, domain_numset_list_add_if_gt]
    exact fun r hr => Or.inr (hs r hr.1)
  | Reads l =>
    intro n b e live no bo eo ⟨h, hs⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [check_number_property_strong, domain_numset_list_insert, domain_numset_list_add_if_gt]
    exact fun r hr => hr.elim Or.inl (fun hr => Or.inr (hs r hr))
  | Branch t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hs⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hn := get_intervals_nout _ _ _ _ _ _ _ h2.symm
    have hs2 := get_intervals_end_increase _ _ _ _ _ _ _ h2.symm
    have hs1 := get_intervals_end_increase _ _ _ _ _ _ _ h
    have hc1 := ih1 _ _ _ _ _ _ _ ⟨h, fun r hr => hs2 r (hs r hr)⟩
    have hc2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hs⟩
    have hc2' := check_number_property_strong_monotone_weak _
      (fun _ lv => SUBSET (sptree.domain lv) (sptree.domain eo)) t2 n live
      ⟨fun _ _ hs r hr => hs1 r (hs r hr), hc2⟩
    refine ⟨by simpa only [← hn] using hc1, hc2', ?_⟩
    have he1 := check_number_property_strong_end _ _ _ _ hc1
    have he2 := check_number_property_strong_end _ _ _ _ hc2'
    simp only [get_live_backward, domain_numset_list_insert, branch_domain]
    exact fun r hr => hr.elim (fun hr => he1 r hr) (fun hr => he2 r hr)
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo ⟨h, hs⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hn := get_intervals_nout _ _ _ _ _ _ _ h2.symm
    have hc2 := ih2 _ _ _ _ _ _ _ ⟨h2.symm, hs⟩
    have he2 := check_number_property_strong_end _ _ _ _ hc2
    constructor
    · simpa only [← hn] using ih1 _ _ _ _ _ _ _ ⟨h, he2⟩
    · apply check_number_property_strong_monotone_weak _ _ _ _ _ ⟨?_, hc2⟩
      intro _ lv hs r hr
      exact get_intervals_end_increase _ _ _ _ _ _ _ h r (hs r hr)

/- HOL4: !lt live_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals (fix_domination lt) 0 LN LN ==>
    check_number_property_strong (\n (live : num_set). !r. r IN domain live ==> option_CASE (lookup r beg_out) n_out (\x.x) <= n) (fix_domination lt) 0 LN -/
theorem get_intervals_beg_less_live {α : Type} : ∀ lt (_live_in : α) n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals (fix_domination lt) 0 .LN .LN →
    check_number_property_strong (fun n live => ∀ r, sptree.domain live r → (sptree.lookup r beg_out).getD n_out ≤ n) (fix_domination lt) 0 .LN := by
  intro lt live no bo eo h
  rcases hp : get_intervals_withlive (fix_domination lt) 0 .LN .LN .LN with ⟨np, bp, ep⟩
  have hc := get_intervals_withlive_beg_less_live _ _ _ _ _ _ _ _
    ⟨hp.symm, by simp [Aux.lookup_LN], fun _ h => False.elim h⟩
  have he := get_intervals_withlive_beg_eq_get_intervals_beg _ _ _ _ _ _ _ ⟨hp.symm, h⟩
  have hn := get_intervals_withlive_n_eq_get_intervals_n _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h, hp.symm⟩
  apply check_number_property_strong_monotone_weak _ _ _ _ _ ⟨?_, hc⟩
  intro n live hn' r hr
  rw [← he r, hn]
  exact hn' r hr

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out live.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) ==>
    (!r. option_CASE (lookup r beg_out) n_out (\x.x) <= option_CASE (lookup r beg_in) n_in (\x.x)) /\
    (!r v. lookup r beg_out = SOME v ==> n_out <= v) -/
theorem get_intervals_intbeg_reduce {α : Type} : ∀ lt n_in beg_in end_in n_out beg_out end_out (_live : α),
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) →
    (∀ r, (sptree.lookup r beg_out).getD n_out ≤ (sptree.lookup r beg_in).getD n_in) ∧
    (∀ r v, sptree.lookup r beg_out = some v → n_out ≤ v) := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e no bo eo live ⟨h, hb⟩
    constructor
    · simp only [get_intervals, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      intro r
      rw [lookup_numset_list_add_if_lt]
      cases hs : sptree.lookup r b with
      | none => by_cases hm : MEM r l <;> simp [hm] <;> omega
      | some v =>
        have hv := hb r v hs
        by_cases hm : MEM r l <;> by_cases hn : n ≤ v <;> simp [hm, hn] <;> omega
    · exact get_intervals_intbeg_nout _ _ _ _ _ _ _ ⟨h, hb⟩
  | Reads l =>
    intro n b e no bo eo live ⟨h, hb⟩
    constructor
    · simp only [get_intervals, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      intro r
      cases sptree.lookup r bo <;> simp <;> omega
    · exact get_intervals_intbeg_nout _ _ _ _ _ _ _ ⟨h, hb⟩
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo live ⟨h, hb⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hi2 := ih2 _ _ _ _ _ _ live ⟨h2.symm, hb⟩
    have hi1 := ih1 _ _ _ _ _ _ live ⟨h, hi2.2⟩
    exact ⟨fun r => Int.le_trans (hi1.1 r) (hi2.1 r), hi1.2⟩

/- HOL4: !lt beg ndef end beg' ndef' end' n_in.
    (!r. option_CASE (lookup r beg') ndef' (\x.x) <= option_CASE (lookup r beg) ndef (\x.x)) /\
    (!r v. lookup r end = SOME v ==> (?v'. lookup r end' = SOME v' /\ v <= v')) /\
    check_startlive_prop lt n_in beg end ndef ==> check_startlive_prop lt n_in beg' end' ndef' -/
theorem check_startlive_prop_monotone : ∀ lt beg ndef «end» beg' ndef' end' n_in,
    (∀ r, (sptree.lookup r beg').getD ndef' ≤ (sptree.lookup r beg).getD ndef) ∧
    (∀ r v, sptree.lookup r «end» = some v → ∃ v', sptree.lookup r end' = some v' ∧ v ≤ v') ∧
    check_startlive_prop lt n_in beg «end» ndef → check_startlive_prop lt n_in beg' end' ndef' := by
  intro lt
  induction lt with
  | Writes l =>
    intro b nd e b' nd' e' n ⟨hb, he, hc⟩ r hr
    have h := hc r hr
    obtain ⟨v, hv, hn⟩ := h.2
    obtain ⟨v', hv', hle⟩ := he r v hv
    have hbr : (match sptree.lookup r b' with | none => nd' | some x => x) ≤
        (match sptree.lookup r b with | none => nd | some x => x) := by
      cases h1 : sptree.lookup r b' <;> cases h2 : sptree.lookup r b <;>
        simpa [h1, h2] using hb r
    exact ⟨Int.le_trans hbr h.1, v', hv', Int.le_trans hn hle⟩
  | Reads l => intro b nd e b' nd' e' n h; trivial
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro b nd e b' nd' e' n ⟨hb, he, hc⟩
    exact ⟨ih1 _ _ _ _ _ _ _ ⟨hb, he, hc.1⟩, ih2 _ _ _ _ _ _ _ ⟨hb, he, hc.2⟩⟩

/- HOL4: !lt n_in beg_out end_out ndef. check_startlive_prop lt n_in beg_out end_out ndef /\
    ndef <= ndef' /\ ndef' <= n_in - size_of_live_tree lt ==> check_startlive_prop lt n_in beg_out end_out ndef' -/
theorem check_startlive_prop_augment_ndef (ndef' : Int) : ∀ lt n_in beg_out end_out ndef,
    check_startlive_prop lt n_in beg_out end_out ndef ∧ ndef ≤ ndef' ∧ ndef' ≤ n_in - size_of_live_tree lt →
    check_startlive_prop lt n_in beg_out end_out ndef' := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e nd ⟨hc, hnd, hn⟩ r hr
    have h := hc r hr
    refine ⟨?_, h.2⟩
    cases hs : sptree.lookup r b with
    | none => simp only [hs]; simp only [size_of_live_tree] at hn; omega
    | some v => simpa only [hs] using h.1
  | Reads l => intro n b e nd h; trivial
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e nd ⟨hc, hnd, hn⟩
    simp only [check_startlive_prop] at hc ⊢
    simp only [size_of_live_tree] at hn
    refine ⟨ih1 _ _ _ _ ⟨hc.1, hnd, ?_⟩, ih2 _ _ _ _ ⟨hc.2, hnd, ?_⟩⟩
    · omega
    · have hs := size_of_live_tree_positive t1; omega

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in /\
    (!r v. lookup r beg_in = SOME v ==> n_in <= v) ==> check_startlive_prop lt n_in beg_out end_out n_out -/
theorem get_intervals_check_startlive_prop : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ∧
    (∀ r v, sptree.lookup r beg_in = some v → n_in ≤ v) → check_startlive_prop lt n_in beg_out end_out n_out := by
  intro lt
  induction lt with
  | Writes l =>
    intro n b e no bo eo ⟨h, hb⟩
    simp only [get_intervals, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro r hr
    constructor
    · rw [lookup_numset_list_add_if_lt]
      have hm : MEM r l := hr
      simp only [hm, if_pos]
      cases hs : sptree.lookup r b with
      | none => exact Int.le_refl _
      | some v => simp [hb r v hs]
    · rw [lookup_numset_list_add_if_gt]
      have hm : MEM r l := hr
      simp only [hm, if_pos]
      cases hs : sptree.lookup r e with
      | none => exact ⟨n, rfl, Int.le_refl _⟩
      | some v =>
        by_cases hn : v ≤ n
        · exact ⟨n, by simp [hn], Int.le_refl _⟩
        · exact ⟨v, by simp [hn], by omega⟩
  | Reads l => intro n b e no bo eo h; trivial
  | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
    intro n b e no bo eo ⟨h, hb⟩
    rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
    simp only [get_intervals, h2] at h
    have hn := get_intervals_nout _ _ _ _ _ _ _ h2.symm
    have hb2 := get_intervals_intbeg_nout _ _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hc1 := ih1 _ _ _ _ _ _ ⟨h, hb2⟩
    have hc2 := ih2 _ _ _ _ _ _ ⟨h2.symm, hb⟩
    have hred := get_intervals_intbeg_reduce t1 n2 b2 e2 no bo eo () ⟨h, hb2⟩
    refine ⟨by simpa only [← hn] using hc1, ?_⟩
    exact check_startlive_prop_monotone t2 b2 n2 e2 bo no eo n
      ⟨hred.1, get_intervals_intend_augment _ _ _ _ _ _ _ h, hc2⟩

/- HOL4: !l1 r1 l2 r2 v. point_inside_interval (l1, r1) v /\ point_inside_interval (l2, r2) v ==>
    interval_intersect (l1, r1) (l2, r2) -/
theorem exists_point_inside_interval_interval_intersect : ∀ l1 r1 l2 r2 v,
    point_inside_interval (l1, r1) v ∧ point_inside_interval (l2, r2) v → interval_intersect (l1, r1) (l2, r2) := by
  intro l1 r1 l2 r2 v h
  exact ⟨Int.le_trans h.1.1 h.2.2, Int.le_trans h.2.1 h.1.2⟩

/- HOL4: !lt n_in beg_out end_out f live flive.
    check_startlive_prop lt n_in beg_out end_out (n_in - size_of_live_tree lt) /\
    check_number_property_strong (\n (live' : num_set). !r. r IN domain live' ==> option_CASE (lookup r beg_out) n_out (\x.x) <= n) lt n_in live /\
    check_number_property (\n (live' : num_set). !r. r IN domain live' ==> ?v. lookup r end_out = SOME v /\ n+1 <= v) lt n_in live /\
    check_number_property_strong (\n (live' : num_set). domain live' SUBSET domain end_out) lt n_in live /\
    domain beg_out = domain end_out /\ live_tree_registers lt SUBSET domain end_out /\
    check_intervals f beg_out end_out /\ domain flive = IMAGE f (domain live) /\ INJ f (domain live) UNIV ==>
    ?liveout fliveout. check_live_tree f lt live flive = SOME (liveout, fliveout) -/
theorem check_intervals_check_live_tree_lemma (n_out : Int) : ∀ lt n_in beg_out end_out f live flive,
    check_startlive_prop lt n_in beg_out end_out (n_in - size_of_live_tree lt) ∧
    check_number_property_strong (fun n live' => ∀ r, sptree.domain live' r → (sptree.lookup r beg_out).getD n_out ≤ n) lt n_in live ∧
    check_number_property (fun n live' => ∀ r, sptree.domain live' r → ∃ v, sptree.lookup r end_out = some v ∧ n + 1 ≤ v) lt n_in live ∧
    check_number_property_strong (fun _ live' => SUBSET (sptree.domain live') (sptree.domain end_out)) lt n_in live ∧
    sptree.domain beg_out = sptree.domain end_out ∧ SUBSET (live_tree_registers lt) (sptree.domain end_out) ∧
    check_intervals f beg_out end_out ∧ sptree.domain flive = IMAGE f (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV →
    ∃ liveout fliveout, check_live_tree f lt live flive = some (liveout, fliveout) := by
  have hpoint : ∀ (b e : spt Int) (f : Nat → Nat) (s : HOL.set Nat) (m : Int),
      sptree.domain b = sptree.domain e → check_intervals f b e →
      (∀ r, s r → (sptree.lookup r b).getD n_out ≤ m ∧
        ∃ v, sptree.lookup r e = some v ∧ m ≤ v) → INJ f s UNIV := by
    intro b e f s m hd hc hp
    have hinside : ∀ r, s r → sptree.domain b r ∧
        point_inside_interval (THE (sptree.lookup r b), THE (sptree.lookup r e)) m := by
      intro r hr
      obtain ⟨hb, v, hv, hm⟩ := hp r hr
      have hde : sptree.domain e r := (Aux.domain_iff _ _).2 ⟨v, hv⟩
      have hdb : sptree.domain b r := hd ▸ hde
      obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 hdb
      refine ⟨hdb, ?_⟩
      simp only [hw, hv, THE, point_inside_interval]
      exact ⟨by simpa only [hw, Option.getD_some] using hb, hm⟩
    refine ⟨fun _ _ => trivial, ?_⟩
    intro r1 r2 hr1 hr2 heq
    have h1 := hinside r1 hr1
    have h2 := hinside r2 hr2
    exact hc r1 r2 h1.1 h2.1
      (exists_point_inside_interval_interval_intersect _ _ _ _ m ⟨h1.2, h2.2⟩) heq
  intro lt
  induction lt with
  | Writes l =>
    intro n b e f live flive ⟨hs, hb, he, hd, hdom, hregs, hc, hf, hi⟩
    have hinj : INJ f (UNION (LIST_TO_SET l) (sptree.domain live)) UNIV := by
      apply hpoint b e f _ n hdom hc
      intro r hr
      rcases hr with hr | hr
      · have h := hs r hr
        obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 (hdom ▸ hregs r hr)
        refine ⟨?_, h.2⟩
        simpa only [hv, Option.getD_some] using h.1
      · by_cases hm : MEM r l
        · have h := hs r hm
          obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).1 (hdom ▸ hregs r hm)
          refine ⟨?_, h.2⟩
          simpa only [hv, Option.getD_some] using h.1
        · have hr' : sptree.domain (numset_list_delete l live) r := by
            rw [domain_numset_list_delete]; exact ⟨hr, hm⟩
          have hb' := hb r hr'
          obtain ⟨v, hv, hn⟩ := he r hr'
          exact ⟨by omega, v, hv, by omega⟩
    obtain ⟨a, fa, ha⟩ := Aux.M12PartB.partial_succeeds f l live flive hf hinj
    exact ⟨numset_list_delete l live, numset_list_delete (MAP f l) flive,
      by simp only [check_live_tree, ha]⟩
  | Reads l =>
    intro n b e f live flive ⟨hs, hb, he, hd, hdom, hregs, hc, hf, hi⟩
    apply Aux.M12PartB.partial_succeeds f l live flive hf
    apply hpoint b e f _ (n - 1) hdom hc
    intro r hr
    have hr' : sptree.domain (numset_list_insert l live) r := by
      rw [domain_numset_list_insert]; exact hr
    obtain ⟨v, hv, hn⟩ := he r hr'
    exact ⟨hb r hr', v, hv, by omega⟩
  | Branch t1 t2 ih1 ih2 =>
    intro n b e f live flive ⟨hs, hb, he, hd, hdom, hregs, hc, hf, hi⟩
    have hs1 : check_startlive_prop t1 (n - size_of_live_tree t2) b e
        (n - size_of_live_tree t2 - size_of_live_tree t1) := by
      simpa only [size_of_live_tree, Int.sub_sub, Int.add_comm] using hs.1
    have hs2 := check_startlive_prop_augment_ndef (n - size_of_live_tree t2) t2 n b e
      (n - size_of_live_tree (.Branch t1 t2))
      ⟨hs.2, by have hp := size_of_live_tree_positive t1; simp only [size_of_live_tree]; omega, Int.le_refl _⟩
    obtain ⟨l1, f1, h1⟩ := ih1 _ _ _ _ _ _
      ⟨hs1, hb.1, he.1, hd.1, hdom, fun r hr => hregs r (Or.inl hr), hc, hf, hi⟩
    obtain ⟨l2, f2, h2⟩ := ih2 _ _ _ _ _ _
      ⟨hs2, hb.2.1, he.2, hd.2.1, hdom, fun r hr => hregs r (Or.inr hr), hc, hf, hi⟩
    have hl1 := check_live_tree_eq_get_live_backward _ _ _ _ _ _ h1
    have hl2 := check_live_tree_eq_get_live_backward _ _ _ _ _ _ h2
    have hsuc1 := check_live_tree_success _ _ _ _ _ _ ⟨hf, hi, h1⟩
    have hinj := hpoint b e f (sptree.domain (get_live_backward (.Branch t1 t2) live))
      (n - size_of_live_tree (.Branch t1 t2)) hdom hc (by
        intro r hr
        exact ⟨hb.2.2 r hr, check_number_property_intend e (.Branch t1 t2) n live he r hr⟩)
    obtain ⟨a, fa, ha⟩ := Aux.M12PartB.partial_succeeds f
      (MAP Prod.fst (sptree.toAList (sptree.difference l2 l1))) l1 f1 hsuc1.1 (by
        rw [branch_domain, hl1, hl2]
        simpa only [get_live_backward, domain_numset_list_insert, branch_domain] using hinj)
    exact ⟨a, fa, by simp only [check_live_tree, h1, h2]; exact ha⟩
  | Seq t1 t2 ih1 ih2 =>
    intro n b e f live flive ⟨hs, hb, he, hd, hdom, hregs, hc, hf, hi⟩
    have hs1 : check_startlive_prop t1 (n - size_of_live_tree t2) b e
        (n - size_of_live_tree t2 - size_of_live_tree t1) := by
      simpa only [size_of_live_tree, Int.sub_sub, Int.add_comm] using hs.1
    have hs2 := check_startlive_prop_augment_ndef (n - size_of_live_tree t2) t2 n b e
      (n - size_of_live_tree (.Seq t1 t2))
      ⟨hs.2, by have hp := size_of_live_tree_positive t1; simp only [size_of_live_tree]; omega, Int.le_refl _⟩
    obtain ⟨l2, f2, h2⟩ := ih2 _ _ _ _ _ _
      ⟨hs2, hb.2, he.2, hd.2, hdom, fun r hr => hregs r (Or.inr hr), hc, hf, hi⟩
    have hl2 := check_live_tree_eq_get_live_backward _ _ _ _ _ _ h2
    have hsuc2 := check_live_tree_success _ _ _ _ _ _ ⟨hf, hi, h2⟩
    obtain ⟨l1, f1, h1⟩ := ih1 _ _ _ _ l2 f2
      ⟨hs1, by simpa only [hl2] using hb.1, by simpa only [hl2] using he.1,
        by simpa only [hl2] using hd.1, hdom, fun r hr => hregs r (Or.inl hr), hc, hsuc2.1, hsuc2.2⟩
    exact ⟨l1, f1, by simp only [check_live_tree, h2]; exact h1⟩

/- HOL4: !lt n_out beg_out end_out f.
    (n_out, beg_out, end_out) = get_intervals (fix_domination lt) 0 LN LN /\ check_intervals f beg_out end_out ==>
    ?liveout fliveout. check_live_tree f (fix_domination lt) LN LN = SOME (liveout, fliveout) -/
theorem check_intervals_check_live_tree : ∀ lt n_out beg_out end_out f,
    (n_out, beg_out, end_out) = get_intervals (fix_domination lt) 0 .LN .LN ∧ check_intervals f beg_out end_out →
    ∃ liveout fliveout, check_live_tree f (fix_domination lt) .LN .LN = some (liveout, fliveout) := by
  intro lt no bo eo f ⟨h, hc⟩
  have hn := get_intervals_nout _ _ _ _ _ _ _ h
  have hs := get_intervals_check_startlive_prop _ _ _ _ _ _ _ ⟨h, by simp [Aux.lookup_LN]⟩
  have hb := get_intervals_beg_less_live lt () no bo eo h
  have he := get_intervals_live_less_end (fix_domination lt) 0 .LN .LN .LN no bo eo
    ⟨h, fun _ h => False.elim h⟩
  have hsub := check_number_property_subset_endout (fix_domination lt) 0 .LN .LN .LN no bo eo
    ⟨h, fun _ h => False.elim h⟩
  have hd := get_intervals_domain_eq_live_tree_registers _ _ _ _ h
  apply check_intervals_check_live_tree_lemma no _ _ _ _ _ .LN .LN
  refine ⟨?_, hb, he, hsub, hd.1.trans hd.2.symm, ?_, hc, ?_, ?_⟩
  · simpa only [hn] using hs
  · intro r hr; rw [hd.2]; exact hr
  · funext r; simp [sptree.domain, IMAGE, EMPTY]
  · exact ⟨fun _ _ => trivial, fun _ _ h => False.elim h⟩

/- HOL4: !ct n_in beg_in end_in live_in live_in' n_out beg_out end_out live_out.
    domain live_in = domain live_in' /\
    (n_out, beg_out, end_out, live_out) = get_intervals_ct_aux ct n_in beg_in end_in live_in ==>
    domain live_out = domain (get_live_backward (get_live_tree ct) live_in') -/
theorem get_intervals_ct_aux_live : ∀ ct n_in beg_in end_in live_in live_in' n_out beg_out end_out live_out,
    sptree.domain live_in = sptree.domain live_in' ∧
    (n_out, beg_out, end_out, live_out) = get_intervals_ct_aux ct n_in beg_in end_in live_in →
    sptree.domain live_out = sptree.domain (get_live_backward (get_live_tree ct) live_in') := by
  intro ct
  induction ct with
  | Delta w r =>
    intro n b e live live' no bo eo lo ⟨he, h⟩
    have hl := congrArg (fun p => p.2.2.2) h
    simp only [get_intervals_ct_aux] at hl
    rw [hl]
    simp only [get_live_tree, get_live_backward, domain_numset_list_insert, domain_numset_list_delete, he]
  | Set s =>
    intro n b e live live' no bo eo lo ⟨he, h⟩
    have hl := congrArg (fun p => p.2.2.2) h
    simp only [get_intervals_ct_aux] at hl
    rw [hl]
    simp only [get_live_tree, get_live_backward, domain_numset_list_insert,
      set_MAP_FST_toAList_eq_domain, Aux.M12PartB.domain_union, he]
  | Branch opt t1 t2 ih1 ih2 =>
    intro n b e live live' no bo eo lo ⟨he, h⟩
    rcases h2 : get_intervals_ct_aux t2 n b e live with ⟨n2, b2, e2, l2⟩
    rcases h1 : get_intervals_ct_aux t1 n2 b2 e2 live with ⟨n1, b1, e1, l1⟩
    have hl2 := ih2 _ _ _ _ _ _ _ _ _ ⟨he, h2.symm⟩
    have hl1 := ih1 _ _ _ _ _ _ _ _ _ ⟨he, h1.symm⟩
    cases opt with
    | none =>
      simp only [get_intervals_ct_aux, h2, h1] at h
      have hl := congrArg (fun p => p.2.2.2) h
      simp only at hl
      rw [hl]
      simp only [get_live_tree, get_live_backward, domain_numset_list_insert, branch_domain,
        Aux.M12PartB.domain_union, hl1, hl2]
    | some s =>
      simp only [get_intervals_ct_aux, h2, h1] at h
      have hl := congrArg (fun p => p.2.2.2) h
      simp only at hl
      rw [hl]
      simp only [get_live_tree, get_live_backward, domain_numset_list_insert,
        Aux.M12PartB.domain_union, hl1, hl2]
      rw [branch_domain, set_MAP_FST_toAList_eq_domain]
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live live' no bo eo lo ⟨he, h⟩
    rcases h2 : get_intervals_ct_aux t2 n b e live with ⟨n2, b2, e2, l2⟩
    have hl2 := ih2 _ _ _ _ _ _ _ _ _ ⟨he, h2.symm⟩
    simp only [get_intervals_ct_aux, h2] at h
    exact ih1 _ _ _ _ _ _ _ _ _ ⟨hl2, h⟩

/- HOL4: !ct n_in beg_in end_in live_in n_out beg_out end_out live_out.
    (n_out, beg_out, end_out, live_out) = get_intervals_ct_aux ct n_in beg_in end_in live_in ==>
    (n_out, beg_out, end_out) = get_intervals (get_live_tree ct) n_in beg_in end_in -/
theorem get_intervals_ct_aux_int : ∀ ct n_in beg_in end_in live_in n_out beg_out end_out live_out,
    (n_out, beg_out, end_out, live_out) = get_intervals_ct_aux ct n_in beg_in end_in live_in →
    (n_out, beg_out, end_out) = get_intervals (get_live_tree ct) n_in beg_in end_in := by
  intro ct
  induction ct with
  | Delta w r =>
    intro n b e live no bo eo lo h
    have hi := congrArg (fun p => (p.1, p.2.1, p.2.2.1)) h
    simpa [get_intervals_ct_aux, get_live_tree, get_intervals, Int.sub_sub] using hi
  | Set s =>
    intro n b e live no bo eo lo h
    exact congrArg (fun p => (p.1, p.2.1, p.2.2.1)) h
  | Branch opt t1 t2 ih1 ih2 =>
    intro n b e live no bo eo lo h
    rcases h2 : get_intervals_ct_aux t2 n b e live with ⟨n2, b2, e2, l2⟩
    rcases h1 : get_intervals_ct_aux t1 n2 b2 e2 live with ⟨n1, b1, e1, l1⟩
    have hi2 := ih2 _ _ _ _ _ _ _ _ h2.symm
    have hi1 := ih1 _ _ _ _ _ _ _ _ h1.symm
    cases opt <;>
      simp only [get_intervals_ct_aux, h2, h1] at h <;>
      simp only [get_live_tree, get_intervals, ← hi2, ← hi1] <;>
      exact congrArg (fun p => (p.1, p.2.1, p.2.2.1)) h
  | Seq t1 t2 ih1 ih2 =>
    intro n b e live no bo eo lo h
    rcases h2 : get_intervals_ct_aux t2 n b e live with ⟨n2, b2, e2, l2⟩
    have hi2 := ih2 _ _ _ _ _ _ _ _ h2.symm
    simp only [get_intervals_ct_aux, h2] at h
    simpa only [get_live_tree, get_intervals, ← hi2] using ih1 _ _ _ _ _ _ _ _ h

/- HOL4: !ct int_beg1 int_beg2 int_end1 int_end2 n1 n2.
    (n1, int_beg1, int_end1) = get_intervals_ct ct /\
    (n2, int_beg2, int_end2) = get_intervals (fix_domination (get_live_tree ct)) 0 LN LN ==>
    (!r. lookup r int_beg1 = lookup r int_beg2) /\ (!r. lookup r int_end1 = lookup r int_end2) -/
theorem get_intervals_ct_eq : ∀ ct int_beg1 int_beg2 int_end1 int_end2 n1 n2,
    (n1, int_beg1, int_end1) = get_intervals_ct ct ∧
    (n2, int_beg2, int_end2) = get_intervals (fix_domination (get_live_tree ct)) 0 .LN .LN →
    (∀ r, sptree.lookup r int_beg1 = sptree.lookup r int_beg2) ∧ (∀ r, sptree.lookup r int_end1 = sptree.lookup r int_end2) := by
  intro ct b1 b2 e1 e2 n1 n2 ⟨h1, h2⟩
  rcases ha : get_intervals_ct_aux ct 0 .LN .LN .LN with ⟨na, ba, ea, la⟩
  have hi := get_intervals_ct_aux_int _ _ _ _ _ _ _ _ _ ha.symm
  have hl := get_intervals_ct_aux_live ct 0 .LN .LN .LN .LN na ba ea la ⟨rfl, ha.symm⟩
  have hm : ∀ r, MEM r (MAP Prod.fst (sptree.toAList la)) ↔
      MEM r (MAP Prod.fst (sptree.toAList (get_live_backward (get_live_tree ct) .LN))) := by
    intro r
    change LIST_TO_SET _ r ↔ LIST_TO_SET _ r
    rw [set_MAP_FST_toAList_eq_domain, set_MAP_FST_toAList_eq_domain, hl]
  simp only [get_intervals_ct, ha, Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, rfl, rfl⟩
  simp only [fix_domination] at h2
  split at h2
  · rename_i he
    rw [← hi] at h2
    have hb := congrArg (fun p => p.2.1) h2
    have hend := congrArg (fun p => p.2.2) h2
    dsimp only at hb hend
    constructor <;> intro r
    · rw [hb, lookup_numset_list_add_if_lt]
      have hn : ¬ MEM r (MAP Prod.fst (sptree.toAList la)) := by
        change ¬ LIST_TO_SET _ r
        rw [set_MAP_FST_toAList_eq_domain, hl, he]
        exact fun h => h
      simp [hn]
    · rw [hend, lookup_numset_list_add_if_gt]
      have hn : ¬ MEM r (MAP Prod.fst (sptree.toAList la)) := by
        change ¬ LIST_TO_SET _ r
        rw [set_MAP_FST_toAList_eq_domain, hl, he]
        exact fun h => h
      simp [hn]
  · simp only [get_intervals, ← hi, Prod.mk.injEq] at h2
    rcases h2 with ⟨hn, hb, he⟩
    constructor <;> intro r
    · rw [hb, lookup_numset_list_add_if_lt, lookup_numset_list_add_if_lt]
      simp only [hm]
    · rw [he, lookup_numset_list_add_if_gt, lookup_numset_list_add_if_gt]
      simp only [hm]

/- HOL4: colors_sub n s = if n < LENGTH s.colors then (M_success (EL n s.colors),s) else (M_failure (Subscript),s) -/
theorem colors_sub_eqn (n : Nat) (s : linear_scan_hidden_state) :
    colors_sub n s = if n < LENGTH s.colors then (M_success (EL n s.colors), s) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.colors <;>
    simp [colors_sub, Marray_sub, Aux.M12PartB.msub_eqn, h]

/- HOL4: update_colors n t s = if n < LENGTH s.colors then
    (M_success (),s with colors := LUPDATE t n s.colors) else (M_failure (Subscript),s) -/
theorem update_colors_eqn (n t : Nat) (s : linear_scan_hidden_state) :
    update_colors n t s = if n < LENGTH s.colors then (M_success (), {s with colors := LUPDATE t n s.colors}) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.colors <;>
    simp [update_colors, Marray_update, Aux.M12PartB.mupdate_eqn, h]

/- HOL4: int_beg_sub n s = if n < LENGTH s.int_beg then (M_success (EL n s.int_beg),s) else (M_failure (Subscript),s) -/
theorem int_beg_sub_eqn (n : Nat) (s : linear_scan_hidden_state) :
    int_beg_sub n s = if n < LENGTH s.int_beg then (M_success (EL n s.int_beg), s) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.int_beg <;>
    simp [int_beg_sub, Marray_sub, Aux.M12PartB.msub_eqn, h]

/- HOL4: update_int_beg n t s = if n < LENGTH s.int_beg then
    (M_success (),s with int_beg := LUPDATE t n s.int_beg) else (M_failure (Subscript),s) -/
theorem update_int_beg_eqn (n : Nat) (t : Int) (s : linear_scan_hidden_state) :
    update_int_beg n t s = if n < LENGTH s.int_beg then (M_success (), {s with int_beg := LUPDATE t n s.int_beg}) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.int_beg <;>
    simp [update_int_beg, Marray_update, Aux.M12PartB.mupdate_eqn, h]

/- HOL4: int_end_sub n s = if n < LENGTH s.int_end then (M_success (EL n s.int_end),s) else (M_failure (Subscript),s) -/
theorem int_end_sub_eqn (n : Nat) (s : linear_scan_hidden_state) :
    int_end_sub n s = if n < LENGTH s.int_end then (M_success (EL n s.int_end), s) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.int_end <;>
    simp [int_end_sub, Marray_sub, Aux.M12PartB.msub_eqn, h]

/- HOL4: update_int_end n t s = if n < LENGTH s.int_end then
    (M_success (),s with int_end := LUPDATE t n s.int_end) else (M_failure (Subscript),s) -/
theorem update_int_end_eqn (n : Nat) (t : Int) (s : linear_scan_hidden_state) :
    update_int_end n t s = if n < LENGTH s.int_end then (M_success (), {s with int_end := LUPDATE t n s.int_end}) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.int_end <;>
    simp [update_int_end, Marray_update, Aux.M12PartB.mupdate_eqn, h]

/- HOL4: sorted_regs_sub n s = if n < LENGTH s.sorted_regs then (M_success (EL n s.sorted_regs),s) else (M_failure (Subscript),s) -/
theorem sorted_regs_sub_eqn (n : Nat) (s : linear_scan_hidden_state) :
    sorted_regs_sub n s = if n < LENGTH s.sorted_regs then (M_success (EL n s.sorted_regs), s) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.sorted_regs <;>
    simp [sorted_regs_sub, Marray_sub, Aux.M12PartB.msub_eqn, h]

/- HOL4: update_sorted_regs n t s = if n < LENGTH s.sorted_regs then
    (M_success (),s with sorted_regs := LUPDATE t n s.sorted_regs) else (M_failure (Subscript),s) -/
theorem update_sorted_regs_eqn (n t : Nat) (s : linear_scan_hidden_state) :
    update_sorted_regs n t s = if n < LENGTH s.sorted_regs then (M_success (), {s with sorted_regs := LUPDATE t n s.sorted_regs}) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.sorted_regs <;>
    simp [update_sorted_regs, Marray_update, Aux.M12PartB.mupdate_eqn, h]

/- HOL4: sorted_moves_sub n s = if n < LENGTH s.sorted_moves then (M_success (EL n s.sorted_moves),s) else (M_failure (Subscript),s) -/
theorem sorted_moves_sub_eqn (n : Nat) (s : linear_scan_hidden_state) :
    sorted_moves_sub n s = if n < LENGTH s.sorted_moves then (M_success (EL n s.sorted_moves), s) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.sorted_moves <;>
    simp [sorted_moves_sub, Marray_sub, Aux.M12PartB.msub_eqn, h]

/- HOL4: update_sorted_moves n t s = if n < LENGTH s.sorted_moves then
    (M_success (),s with sorted_moves := LUPDATE t n s.sorted_moves) else (M_failure (Subscript),s) -/
theorem update_sorted_moves_eqn (n : Nat) (t : Nat × Nat × Nat) (s : linear_scan_hidden_state) :
    update_sorted_moves n t s = if n < LENGTH s.sorted_moves then (M_success (), {s with sorted_moves := LUPDATE t n s.sorted_moves}) else (M_failure state_exn.Subscript, s) := by
  by_cases h : n < LENGTH s.sorted_moves <;>
    simp [update_sorted_moves, Marray_update, Aux.M12PartB.mupdate_eqn, h]

/- HOL4: !l colors exch invexch sth. (!r. MEM r l ==> r < LENGTH sth.colors) ==>
    find_reg_exchange l exch invexch sth = (M_success (FOLDL (\a b. find_reg_exchange_step sth.colors b a) (exch, invexch) l), sth) -/
theorem find_reg_exchange_FOLDL {α : Type} : ∀ l (_colors : α) exch invexch (sth : linear_scan_hidden_state),
    (∀ r, MEM r l → r < LENGTH sth.colors) →
    find_reg_exchange l exch invexch sth = (M_success (FOLDL (fun a b => find_reg_exchange_step sth.colors b a) (exch, invexch) l), sth) := by
  intro l
  induction l with
  | nil => intro colors exch invexch sth h; rfl
  | cons r l ih =>
    intro colors exch invexch sth h
    have hr := h r (by simp [MEM])
    have ht : ∀ r', MEM r' l → r' < LENGTH sth.colors :=
      fun r' hm => h r' (by simp [MEM] at hm ⊢; exact Or.inr hm)
    simp only [find_reg_exchange, colors_sub_eqn, hr, if_pos, bind, st_ex_bind]
    rw [ih colors _ _ sth ht]
    simp only [HOL.FOLDL, List.foldl_cons, find_reg_exchange_step, lookup_default_id]
    cases sptree.lookup (r / 2) invexch <;>
      cases sptree.lookup (EL r sth.colors) exch <;> rfl

/- HOL4: !s k1 k2 v. lookup_default_id (insert k2 v s) k1 = if k1 = k2 then v else lookup_default_id s k1 -/
theorem lookup_default_id_insert : ∀ s k1 k2 v,
    lookup_default_id (sptree.insert k2 v s) k1 = if k1 = k2 then v else lookup_default_id s k1 := by
  intro s k1 k2 v
  by_cases h : k1 = k2 <;> simp [lookup_default_id, Aux.lookup_insert, h]

/- HOL4: !l colors exch invexch k.
    ALL_DISTINCT (MAP (\r. EL r colors) l) /\ (!r. MEM r l ==> is_phy_var r) /\
    (exch, invexch) = FOLDR (\a b. find_reg_exchange_step colors a b) (LN, LN) l ==>
    ((lookup_default_id exch) o (lookup_default_id invexch) = (\x.x) /\ (lookup_default_id invexch) o (lookup_default_id exch) = (\x.x)) /\
    (!r. MEM r l ==> lookup_default_id exch (EL r colors) = r DIV 2) /\
    ((!r. MEM r l ==> (k <= EL r colors <=> k <= r DIV 2)) ==> (!c. id (k <= c <=> k <= lookup_default_id exch c))) /\
    ((!r. MEM r l ==> r DIV 2 < k) ==> (!c. k <= c /\ (!r. MEM r l ==> c <> EL r colors) ==> k <= lookup_default_id exch c)) /\
    ((!r. MEM r l ==> (k <= EL r colors /\ k <= r DIV 2)) ==> (!c. c < k ==> lookup_default_id exch c = c)) -/
theorem find_reg_exchange_FOLDR_correct : ∀ l colors exch invexch k,
    ALL_DISTINCT (MAP (fun r => EL r colors) l) ∧ (∀ r, MEM r l → is_phy_var r) ∧
    (exch, invexch) = FOLDR (fun a b => find_reg_exchange_step colors a b) (.LN, .LN) l →
    (lookup_default_id exch ∘ lookup_default_id invexch = (fun x => x) ∧ lookup_default_id invexch ∘ lookup_default_id exch = (fun x => x)) ∧
    (∀ r, MEM r l → lookup_default_id exch (EL r colors) = r / 2) ∧
    ((∀ r, MEM r l → (k ≤ EL r colors ↔ k ≤ r / 2)) → ∀ c, id (k ≤ c ↔ k ≤ lookup_default_id exch c)) ∧
    ((∀ r, MEM r l → r / 2 < k) → ∀ c, k ≤ c ∧ (∀ r, MEM r l → c ≠ EL r colors) → k ≤ lookup_default_id exch c) ∧
    ((∀ r, MEM r l → k ≤ EL r colors ∧ k ≤ r / 2) → ∀ c, c < k → lookup_default_id exch c = c) := by
  intro l
  induction l with
  | nil =>
    intro colors ex inv k ⟨hd, hp, h⟩
    simp only [FOLDR, List.foldr_nil, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [lookup_default_id, Aux.lookup_LN, Function.comp_def, id, MEM]
  | cons r l ih =>
    intro colors ex inv k ⟨hd, hp, h⟩
    simp only [MAP, List.map_cons, ALL_DISTINCT] at hd
    rcases ht : FOLDR (fun a b => find_reg_exchange_step colors a b) (.LN, .LN) l with ⟨ex0, inv0⟩
    have hpt : ∀ r', MEM r' l → is_phy_var r' := fun r' hr => hp r' (by simp [MEM, hr])
    have hi := ih colors ex0 inv0 k ⟨hd.2, hpt, ht.symm⟩
    let F := lookup_default_id ex0
    let G := lookup_default_id inv0
    let a := EL r colors
    let b := r / 2
    have hfg : ∀ x, F (G x) = x := fun x => congrFun hi.1.1 x
    have hgf : ∀ x, G (F x) = x := fun x => congrFun hi.1.2 x
    have hne : ∀ r', MEM r' l → EL r' colors ≠ a := by
      intro r' hr heq
      exact hd.1 (List.mem_map.2 ⟨r', hr, heq⟩)
    have htarget : ∀ r', MEM r' l → r' / 2 ≠ b := by
      intro r' hr heq
      have hp1 := hp r (by simp [MEM])
      have hp2 := hpt r' hr
      simp only [is_phy_var] at hp1 hp2
      have heq' : r' = r := by dsimp only [b] at heq; omega
      exact hne r' hr (congrArg (fun x => EL x colors) heq')
    simp only [FOLDR, List.foldr_cons] at h
    have h : (ex, inv) = find_reg_exchange_step colors r (ex0, inv0) :=
      h.trans (congrArg (find_reg_exchange_step colors r) ht)
    simp only [find_reg_exchange_step, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hE : lookup_default_id (sptree.insert a b (sptree.insert (G b) (F a) ex0)) =
        Aux.M12PartB.exchange F G a b := by
      funext x
      simp only [lookup_default_id_insert, Aux.M12PartB.exchange]
      rfl
    have hI : lookup_default_id (sptree.insert b a (sptree.insert (F a) (G b) inv0)) =
        Aux.M12PartB.exchange G F b a := by
      funext x
      simp only [lookup_default_id_insert, Aux.M12PartB.exchange]
      rfl
    rw [hE, hI]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · funext x
      exact Aux.M12PartB.exchange_left_inverse F G a b hfg hgf x
    · funext x
      exact Aux.M12PartB.exchange_left_inverse G F b a hgf hfg x
    · intro r' hr
      rcases List.mem_cons.1 hr with hr | hr
      · subst r'
        simp [Aux.M12PartB.exchange, a, b]
      · have hxg : EL r' colors ≠ G b := by
          intro heq
          have hh : r' / 2 = b := (hi.2.1 r' hr).symm.trans ((congrArg F heq).trans (hfg b))
          exact htarget r' hr hh
        simp only [Aux.M12PartB.exchange, if_neg (hne r' hr), if_neg hxg]
        exact hi.2.1 r' hr
    · intro hk c
      have hkhead : k ≤ a ↔ k ≤ b := hk r (by simp [MEM])
      have hold : ∀ x, k ≤ x ↔ k ≤ F x :=
        hi.2.2.1 (fun r' hr => hk r' (by simp [MEM, hr]))
      change k ≤ c ↔ k ≤ Aux.M12PartB.exchange F G a b c
      by_cases hca : c = a
      · subst c
        simpa only [Aux.M12PartB.exchange, if_pos rfl] using hkhead
      · by_cases hcg : c = G b
        · subst c
          simp only [Aux.M12PartB.exchange, if_neg hca, if_pos rfl]
          have hh := hold (G b)
          rw [hfg] at hh
          exact hh.trans (hkhead.symm.trans (hold a))
        · simpa only [Aux.M12PartB.exchange, if_neg hca, if_neg hcg] using hold c
    · intro hk c ⟨hkc, hnot⟩
      have hca : c ≠ a := hnot r (by simp [MEM])
      have htail := hi.2.2.2.1 (fun r' hr => hk r' (by simp [MEM, hr])) c
        ⟨hkc, fun r' hr => hnot r' (by simp [MEM, hr])⟩
      change k ≤ F c at htail
      have hcg : c ≠ G b := by
        intro heq
        rw [heq, hfg] at htail
        have hh : b < k := hk r (by simp [MEM])
        omega
      simpa only [Aux.M12PartB.exchange, if_neg hca, if_neg hcg] using htail
    · intro hk c hck
      have hh := hk r (by simp [MEM])
      have hca : c ≠ a := by dsimp only [a]; omega
      have htail := hi.2.2.2.2 (fun r' hr => hk r' (by simp [MEM, hr])) c hck
      change F c = c at htail
      have hcg : c ≠ G b := by
        intro heq
        have hc := hfg b
        rw [← heq, htail] at hc
        have hb : k ≤ b := hh.2
        omega
      simpa only [Aux.M12PartB.exchange, if_neg hca, if_neg hcg] using htail

/- HOL4: !l sth k. ALL_DISTINCT (MAP (\r. EL r sth.colors) l) /\
    (!r. MEM r l ==> is_phy_var r) /\ (!r. MEM r l ==> r < LENGTH sth.colors) ==>
    ?exch invexch. find_reg_exchange l LN LN sth = (M_success (exch, invexch), sth) /\
    ((lookup_default_id exch) o (lookup_default_id invexch) = (\x.x) /\ (lookup_default_id invexch) o (lookup_default_id exch) = (\x.x)) /\
    (!r. MEM r l ==> lookup_default_id exch (EL r sth.colors) = r DIV 2) /\
    ((!r. MEM r l ==> (k <= EL r sth.colors <=> k <= r DIV 2)) ==> (!c. id (k <= c <=> k <= lookup_default_id exch c))) /\
    ((!r. MEM r l ==> r DIV 2 < k) ==> (!c. k <= c /\ (!r. MEM r l ==> c <> EL r sth.colors) ==> k <= lookup_default_id exch c)) /\
    ((!r. MEM r l ==> (k <= EL r sth.colors /\ k <= r DIV 2)) ==> (!c. c < k ==> lookup_default_id exch c = c)) -/
theorem find_reg_exchange_correct : ∀ l (sth : linear_scan_hidden_state) k,
    ALL_DISTINCT (MAP (fun r => EL r sth.colors) l) ∧ (∀ r, MEM r l → is_phy_var r) ∧ (∀ r, MEM r l → r < LENGTH sth.colors) →
    ∃ exch invexch, find_reg_exchange l .LN .LN sth = (M_success (exch, invexch), sth) ∧
    (lookup_default_id exch ∘ lookup_default_id invexch = (fun x => x) ∧ lookup_default_id invexch ∘ lookup_default_id exch = (fun x => x)) ∧
    (∀ r, MEM r l → lookup_default_id exch (EL r sth.colors) = r / 2) ∧
    ((∀ r, MEM r l → (k ≤ EL r sth.colors ↔ k ≤ r / 2)) → ∀ c, id (k ≤ c ↔ k ≤ lookup_default_id exch c)) ∧
    ((∀ r, MEM r l → r / 2 < k) → ∀ c, k ≤ c ∧ (∀ r, MEM r l → c ≠ EL r sth.colors) → k ≤ lookup_default_id exch c) ∧
    ((∀ r, MEM r l → k ≤ EL r sth.colors ∧ k ≤ r / 2) → ∀ c, c < k → lookup_default_id exch c = c) := by
  intro l sth k ⟨hd, hp, hb⟩
  let p := FOLDR (fun a b => find_reg_exchange_step sth.colors a b) (.LN, .LN) (REVERSE l)
  have hd' : ALL_DISTINCT (MAP (fun r => EL r sth.colors) (REVERSE l)) := by
    rw [Aux.M12PartB.all_distinct_iff_nodup] at hd ⊢
    simpa only [MAP, REVERSE, List.map_reverse] using Aux.M12PartB.nodup_reverse hd
  have hp' : ∀ r, MEM r (REVERSE l) → is_phy_var r := by simpa only [MEM, REVERSE, List.mem_reverse] using hp
  have hc := find_reg_exchange_FOLDR_correct (REVERSE l) sth.colors p.1 p.2 k ⟨hd', hp', rfl⟩
  refine ⟨p.1, p.2, ?_, ?_⟩
  · rw [find_reg_exchange_FOLDL l () .LN .LN sth hb, Aux.M12PartB.foldl_reverse]
  · simpa only [MEM, REVERSE, List.mem_reverse] using hc

/- HOL4: !sth n f. n <= LENGTH sth.colors ==>
    ?sthout. (M_success (), sthout) = MAP_colors f n sth /\ LENGTH sth.colors = LENGTH sthout.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!n'. n' < n ==> EL n' sthout.colors = f (EL n' sth.colors)) /\
    (!n'. n <= n' ==> EL n' sthout.colors = EL n' sth.colors) -/
theorem MAP_colors_eq_lemma : ∀ (sth : linear_scan_hidden_state) n f, n ≤ LENGTH sth.colors →
    ∃ sthout, (M_success (), sthout) = MAP_colors f n sth ∧ LENGTH sth.colors = LENGTH sthout.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ n', n' < n → EL n' sthout.colors = f (EL n' sth.colors)) ∧
    (∀ n', n ≤ n' → EL n' sthout.colors = EL n' sth.colors) := by
  intro sth n
  induction n generalizing sth with
  | zero =>
    intro f h
    exact ⟨sth, rfl, rfl, rfl, rfl, by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro f h
    have hn : n < LENGTH sth.colors := by omega
    let ss := {sth with colors := LUPDATE (f (EL n sth.colors)) n sth.colors}
    have hl : LENGTH ss.colors = LENGTH sth.colors := Aux.M12PartB.length_update _ _ _
    obtain ⟨stout, hc, hlen, hb, he, hm, hu⟩ := ih ss f (by rw [hl]; omega)
    refine ⟨stout, ?_, hl.symm.trans hlen, hb, he, ?_, ?_⟩
    · simpa only [MAP_colors, colors_sub_eqn, hn, if_pos, bind, st_ex_bind,
        update_colors_eqn] using hc
    · intro i hi
      by_cases hin : i < n
      · rw [hm i hin]
        change f (EL i (LUPDATE (f (EL n sth.colors)) n sth.colors)) = _
        rw [Aux.M12PartB.el_update]
        simp [show i ≠ n by omega]
      · have hie : i = n := by omega
        subst i
        rw [hu n (Nat.le_refl _)]
        change EL n (LUPDATE (f (EL n sth.colors)) n sth.colors) = _
        simp [Aux.M12PartB.el_update, hn]
    · intro i hi
      rw [hu i (by omega)]
      change EL i (LUPDATE (f (EL n sth.colors)) n sth.colors) = _
      simp [Aux.M12PartB.el_update, show i ≠ n by omega]

/- HOL4: !sth f. ?sthout. (M_success (), sthout) = MAP_colors f (LENGTH sth.colors) sth /\
    (!n. n < LENGTH sth.colors ==> EL n sthout.colors = f (EL n sth.colors)) /\
    LENGTH sth.colors = LENGTH sthout.colors /\ sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end -/
theorem MAP_colors_eq : ∀ (sth : linear_scan_hidden_state) f,
    ∃ sthout, (M_success (), sthout) = MAP_colors f (LENGTH sth.colors) sth ∧
    (∀ n, n < LENGTH sth.colors → EL n sthout.colors = f (EL n sth.colors)) ∧
    LENGTH sth.colors = LENGTH sthout.colors ∧ sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end := by
  intro sth f
  obtain ⟨stout, h, hl, hb, he, hm, _⟩ := MAP_colors_eq_lemma sth (LENGTH sth.colors) f (Nat.le_refl _)
  exact ⟨stout, h, hm, hl, hb, he⟩

/- HOL4: !l sth k. ALL_DISTINCT (MAP (\r. EL r sth.colors) l) /\
    (!r. MEM r l ==> is_phy_var r) /\ (!r. MEM r l ==> r < LENGTH sth.colors) ==>
    ?sthout. (M_success (), sthout) = apply_reg_exchange l sth /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r1 r2. r1 < LENGTH sth.colors /\ r2 < LENGTH sth.colors ==> EL r1 sthout.colors = EL r2 sthout.colors ==> EL r1 sth.colors = EL r2 sth.colors) /\
    (!r. MEM r l ==> EL r sthout.colors = r DIV 2) /\
    ((!r. MEM r l ==> (k <= EL r sth.colors <=> k <= r DIV 2)) ==>
      (!r. r < LENGTH sth.colors ==> (k <= EL r sth.colors <=> k <= EL r sthout.colors))) /\
    ((!r. MEM r l ==> r DIV 2 < k) ==>
      (!r. r < LENGTH sth.colors /\ k <= EL r sth.colors /\ (!r'. MEM r' l ==> EL r sth.colors <> EL r' sth.colors) ==> k <= EL r sthout.colors)) /\
    ((!r. MEM r l ==> (k <= EL r sth.colors /\ k <= r DIV 2)) ==>
      (!r. r < LENGTH sth.colors /\ EL r sth.colors < k ==> EL r sthout.colors = EL r sth.colors)) -/
theorem apply_reg_exchange_correct : ∀ l (sth : linear_scan_hidden_state) k,
    ALL_DISTINCT (MAP (fun r => EL r sth.colors) l) ∧ (∀ r, MEM r l → is_phy_var r) ∧ (∀ r, MEM r l → r < LENGTH sth.colors) →
    ∃ sthout, (M_success (), sthout) = apply_reg_exchange l sth ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ r1 r2, r1 < LENGTH sth.colors ∧ r2 < LENGTH sth.colors → EL r1 sthout.colors = EL r2 sthout.colors → EL r1 sth.colors = EL r2 sth.colors) ∧
    (∀ r, MEM r l → EL r sthout.colors = r / 2) ∧
    ((∀ r, MEM r l → (k ≤ EL r sth.colors ↔ k ≤ r / 2)) → ∀ r, r < LENGTH sth.colors → (k ≤ EL r sth.colors ↔ k ≤ EL r sthout.colors)) ∧
    ((∀ r, MEM r l → r / 2 < k) → ∀ r, r < LENGTH sth.colors ∧ k ≤ EL r sth.colors ∧ (∀ r', MEM r' l → EL r sth.colors ≠ EL r' sth.colors) → k ≤ EL r sthout.colors) ∧
    ((∀ r, MEM r l → k ≤ EL r sth.colors ∧ k ≤ r / 2) → ∀ r, r < LENGTH sth.colors ∧ EL r sth.colors < k → EL r sthout.colors = EL r sth.colors) := by
  intro l sth k h
  obtain ⟨ex, inv, hex, hinv, hphy, hbound, haway, hfixed⟩ := find_reg_exchange_correct l sth k h
  obtain ⟨stout, hm, hc, hl, hb, he⟩ := MAP_colors_eq sth (lookup_default_id ex)
  refine ⟨stout, ?_, hl.symm, hb, he, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : (fun c => match sptree.lookup c ex with | none => c | some x => x) = lookup_default_id ex := by
      funext c
      simp only [lookup_default_id]
      cases sptree.lookup c ex <;> rfl
    simp only [apply_reg_exchange, hex, bind, st_ex_bind, colors_length, Marray_length]
    exact hm.trans (congrArg (fun f => MAP_colors f (LENGTH sth.colors) sth) hf.symm)
  · intro r1 r2 ⟨hr1, hr2⟩ heq
    rw [hc r1 hr1, hc r2 hr2] at heq
    have hi := congrFun hinv.2
    have hi1 := hi (EL r1 sth.colors)
    have hi2 := hi (EL r2 sth.colors)
    simp only [Function.comp_apply] at hi1 hi2
    rw [← hi1, ← hi2, heq]
  · intro r hr
    rw [hc r (h.2.2 r hr)]
    exact hphy r hr
  · intro hk r hr
    rw [hc r hr]
    exact hbound hk _
  · intro hk r ⟨hr, hkr, hne⟩
    rw [hc r hr]
    exact haway hk _ ⟨hkr, hne⟩
  · intro hk r ⟨hr, hlt⟩
    rw [hc r hr]
    exact hfixed hk _ hlt

/- HOL4: transitive less_FST -/
theorem transitive_less_FST : transitive (less_FST (α := Nat)) := by
  intro a b c hab hbc
  exact Int.le_trans hab hbc

/- HOL4: !beg st sth l pos forced mincol. good_linear_scan_state st sth l pos forced mincol /\ pos <= beg ==>
    ?stout. (M_success stout, sth) = remove_inactive_intervals beg st sth /\
    good_linear_scan_state stout sth l beg forced mincol /\ stout.colormax = st.colormax -/
theorem remove_inactive_intervals_invariants : ∀ beg st sth l pos forced mincol,
    good_linear_scan_state st sth l pos forced mincol ∧ pos ≤ beg →
    ∃ stout, (M_success stout, sth) = remove_inactive_intervals beg st sth ∧
    good_linear_scan_state stout sth l beg forced mincol ∧ stout.colormax = st.colormax := by
  have hadvance : ∀ st sth l pos beg forced mincol,
      good_linear_scan_state st sth l pos forced mincol → pos ≤ beg →
      (∀ p, MEM p st.active → beg ≤ 1 + p.1) →
      good_linear_scan_state st sth l beg forced mincol := by
    intro st sth l pos beg forced mincol hg hp ha
    simp only [good_linear_scan_state, Aux.M12PartB.every_iff] at hg ⊢
    rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      ?_, ?_, ?_, h16, h17, h18, h19, h20, h21, h22⟩
    · exact fun r hr => Int.le_trans (h13 r hr) hp
    · exact fun r hr hh => h14 r hr ⟨Int.le_trans hp hh.1, hh.2⟩
    · exact fun r hr hh => ha _ hh
  intro beg st sth l pos forced mincol ⟨hg, hp⟩
  have haux : ∀ active : List (Int × Nat), ∀ st pos,
      st.active = active → good_linear_scan_state st sth l pos forced mincol → pos ≤ beg →
      ∃ stout, (M_success stout, sth) = remove_inactive_intervals beg st sth ∧
        good_linear_scan_state stout sth l beg forced mincol ∧ stout.colormax = st.colormax := by
    intro active
    induction active with
    | nil =>
      intro st pos ha hg hp
      refine ⟨st, ?_, hadvance st sth l pos beg forced mincol hg hp ?_, rfl⟩
      · cases st with
        | mk al cp pr cn cm sn =>
          change al = [] at ha
          subst al
          simp only [remove_inactive_intervals, st_ex_return]
      · intro p hm
        rw [ha] at hm
        simp only [MEM, List.not_mem_nil] at hm
    | cons p tail ih =>
      obtain ⟨e, r⟩ := p
      intro st pos ha hg hp
      cases st with
      | mk al cp pr cn cm sn =>
        change al = (e, r) :: tail at ha
        subst al
        have hgood := hg
        simp only [good_linear_scan_state, Aux.M12PartB.every_iff] at hg
        rcases hg with ⟨hlenb, hlene, hdist, hidx, hstack, hphy, hpdist, hpool, hactive,
          hnum, hmax, hregcol, hbeg, hcomplete, hactiveend, hinj, hsort, hends, hmem,
          hforced, hmin, hminimum⟩
        have hrmem : MEM r l := hmem (e, r) (by simp [MEM])
        have hrend : e = EL r sth.int_end := hends (e, r) (by simp [MEM])
        have hrbound := hidx r hrmem
        have hhead : pos ≤ 1 + e := by
          have hh := hactiveend r hrmem (by rw [← hrend]; simp [MEM])
          omega
        have hsorted := Aux.M12PartB.sorted_head_le (e, r) tail hsort
        by_cases he : e < beg
        · let st' : linear_scan_state := ⟨tail, EL r sth.colors :: cp, pr, cn, cm, sn⟩
          have hnew : good_linear_scan_state st' sth l (1 + e) forced mincol := by
            simp only [good_linear_scan_state, Aux.M12PartB.every_iff]
            have hdnew : ALL_DISTINCT ((EL r sth.colors :: cp) ++ MAP (fun p => EL p.2 sth.colors) tail) := by
              apply (Aux.M12PartB.all_distinct_iff_nodup _).2
              have hh := (Aux.M12PartB.all_distinct_iff_nodup _).1 hdist
              exact Aux.M12PartB.distinct_move (EL r sth.colors) cp _ hh
            refine ⟨hlenb, hlene, hdnew, hidx, hstack, hphy, hpdist, ?_, ?_, hnum, hmax,
              hregcol, ?_, ?_, ?_, hinj, Aux.M12PartB.sorted_tail _ _ _ hsort, ?_, ?_, hforced, hmin, ?_⟩
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · exact hactive (e, r) (by simp [MEM])
              · exact hpool c hc
            · exact fun p hp => hactive p (List.mem_cons_of_mem _ hp)
            · exact fun r hr => Int.le_trans (hbeg r hr) hhead
            · intro r' hr' hh
              have hm := hcomplete r' hr' ⟨Int.le_trans hhead hh.1, hh.2⟩
              rcases List.mem_cons.1 hm with hm | hm
              · have hfst := congrArg Prod.fst hm
                simp only at hfst
                omega
              · exact hm
            · intro r' hr' hm
              have hh := hsorted (EL r' sth.int_end, r') (List.mem_cons_of_mem _ hm)
              simp only at hh
              omega
            · exact fun p hp => hends p (List.mem_cons_of_mem _ hp)
            · exact fun p hp => hmem p (List.mem_cons_of_mem _ hp)
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · apply hminimum (EL r sth.colors)
                exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r, hrmem, rfl⟩))
              · exact hminimum c hc
          obtain ⟨stout, hout, hginv, hcm⟩ := ih st' (1 + e) rfl hnew (by omega)
          refine ⟨stout, ?_, hginv, hcm⟩
          simpa only [remove_inactive_intervals, he, if_pos, colors_sub_eqn, hrbound,
            bind, st_ex_bind, st'] using hout
        · refine ⟨⟨(e, r) :: tail, cp, pr, cn, cm, sn⟩, ?_,
            hadvance _ sth l pos beg forced mincol hgood hp ?_, rfl⟩
          · simp only [remove_inactive_intervals, if_neg he, st_ex_return]
          · intro p hm
            have hh := hsorted p hm
            omega
  exact haux st.active st pos rfl hg hp

/- HOL4: !lin x lout. SORTED less_FST lin /\ lout = add_active_interval (e,r) lin ==>
    SORTED less_FST lout /\ ?l1 l2. lin = l1 ++ l2 /\ lout = l1 ++ (e,r)::l2 -/
theorem add_active_interval_output {α : Type} (e : Int) (r : Nat) : ∀ lin (_x : α) lout,
    SORTED less_FST lin ∧ lout = add_active_interval (e, r) lin →
    SORTED less_FST lout ∧ ∃ l1 l2, lin = l1 ++ l2 ∧ lout = l1 ++ (e, r) :: l2 := by
  intro lin
  induction lin with
  | nil =>
    intro x lout ⟨hs, h⟩
    subst lout
    exact ⟨True.intro, [], [], rfl, rfl⟩
  | cons a l ih =>
    intro x lout ⟨hs, h⟩
    subst lout
    by_cases he : e ≤ a.1
    · simp only [add_active_interval, if_pos he]
      exact ⟨⟨he, hs⟩, [], a :: l, rfl, rfl⟩
    · simp only [add_active_interval, if_neg he]
      have ht : SORTED less_FST l := by cases l <;> simp_all [SORTED]
      obtain ⟨hout, l1, l2, hl, ho⟩ := ih x _ ⟨ht, rfl⟩
      refine ⟨?_, a :: l1, l2, by simp [hl], by simp [ho]⟩
      cases l with
      | nil => simp [add_active_interval, SORTED, less_FST]; omega
      | cons b bs =>
        by_cases hb : e ≤ b.1
        · simp only [add_active_interval, if_pos hb, SORTED, less_FST] at hout ⊢
          exact ⟨by omega, hout⟩
        · simp only [add_active_interval, if_neg hb, SORTED] at hout ⊢
          exact ⟨hs.1, hout⟩

/- HOL4: !forbidden col l rest. find_color_in_list l forbidden = SOME (col, rest) ==>
    MEM col l /\ col NOTIN domain forbidden /\ ?l1 l2. rest = l1 ++ l2 /\ l = l1 ++ col::l2 -/
theorem find_color_in_list_output : ∀ forbidden col l rest,
    find_color_in_list l forbidden = some (col, rest) →
    MEM col l ∧ ¬ sptree.domain forbidden col ∧ ∃ l1 l2, rest = l1 ++ l2 ∧ l = l1 ++ col :: l2 := by
  intro forbidden col l
  induction l with
  | nil => simp [find_color_in_list]
  | cons r rs ih =>
    intro rest h
    by_cases hp : sptree.lookup r forbidden = none
    · simp [find_color_in_list, hp] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp, ?_, [], rs, by simp, by simp⟩
      intro hd
      obtain ⟨v, hv⟩ := (Aux.domain_iff forbidden r).mp hd
      rw [hp] at hv
      cases hv
    · simp only [find_color_in_list, hp] at h
      cases hr : find_color_in_list rs forbidden with
      | none => simp [hr] at h
      | some out =>
        simp only [hr] at h
        rcases out with ⟨c, tail⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hm, hnd, l1, l2, htail, hrs⟩ := ih tail hr
        refine ⟨by simp [hm], hnd, r :: l1, l2, ?_, ?_⟩
        · simp [htail]
        · simp [hrs]

/- HOL4: !st forbidden sth l pos forced mincol.
    good_linear_scan_state st sth l pos forced mincol /\ domain forbidden SUBSET {EL r sth.colors | r | MEM r l} /\
    find_color_in_colornum st forbidden = (stout, SOME col) ==>
    good_linear_scan_state (stout with colorpool updated_by (\l. col::l)) sth l pos forced mincol /\
    st.colornum <= col /\ col < stout.colornum /\ st.colornum <= stout.colornum /\ col NOTIN domain forbidden /\
    st = stout with <| colorpool := st.colorpool; colornum := st.colornum |> -/
theorem find_color_in_colornum_invariants (stout : linear_scan_state) (col : Nat) : ∀ st forbidden sth l pos forced mincol,
    good_linear_scan_state st sth l pos forced mincol ∧
    SUBSET (sptree.domain forbidden) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) ∧
    find_color_in_colornum st forbidden = (stout, some col) →
    good_linear_scan_state {stout with colorpool := col :: stout.colorpool} sth l pos forced mincol ∧
    st.colornum ≤ col ∧ col < stout.colornum ∧ st.colornum ≤ stout.colornum ∧ ¬ sptree.domain forbidden col ∧
    st = {stout with colorpool := st.colorpool, colornum := st.colornum} := by
  intro st forbidden sth l pos forced mincol h
  rcases h with ⟨hg, hf, he⟩
  by_cases hn : st.colormax ≤ st.colornum
  · simp [find_color_in_colornum, hn] at he
  · simp only [find_color_in_colornum, if_neg hn, Prod.mk.injEq, Option.some.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    have hp : ∀ c, MEM c (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) st.active) → c < st.colornum := by
      intro c hc
      simp only [MEM, List.mem_append, MAP, List.mem_map] at hc
      rcases hc with hc | ⟨p, hp, rfl⟩
      · exact (Aux.EVERY_iff _ _).mp h8 c hc
      · exact (Aux.EVERY_iff _ _).mp h9 p hp
    have hgood : good_linear_scan_state
        {{st with colornum := st.colornum + 1} with colorpool := st.colornum :: st.colorpool}
        sth l pos forced mincol := by
      refine ⟨h1, h2, ?_, h4, h5, h6, h7, ?_, ?_, by simp; omega, h11,
        ?_, h13, h14, h15, h16, h17, h18, h19, h20, by simp; omega, ?_⟩
      · change ALL_DISTINCT (st.colornum :: (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) st.active))
        exact ⟨fun hm => (Nat.lt_irrefl _ (hp _ hm)), h3⟩
      · apply (Aux.EVERY_iff _ _).mpr
        intro c hc
        simp only [MEM, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp
        · have hh := (Aux.EVERY_iff _ _).mp h8 c hc
          simp only
          omega
      · apply (Aux.EVERY_iff _ _).mpr
        intro p hp
        have hh := (Aux.EVERY_iff _ _).mp h9 p hp
        simp only
        omega
      · apply (Aux.EVERY_iff _ _).mpr
        intro r hr hc
        have hh := (Aux.EVERY_iff _ _).mp h12 r hr hc
        simp only
        omega
      · change EVERY (fun c => mincol ≤ c)
          (st.colornum :: (st.colorpool ++ MAP (fun r => EL r sth.colors) l))
        exact ⟨h21, h22⟩
    refine ⟨hgood, by simp, by simp, by simp, ?_, rfl⟩
    intro hd
    obtain ⟨r, heq, hr⟩ := hf _ hd
    have hc : EL r sth.colors < st.colormax := by omega
    have hh := (Aux.EVERY_iff _ _).mp h12 r hr hc
    omega

/- HOL4: !st forbidden stout col sth l pos forced mincol.
    good_linear_scan_state st sth l pos forced mincol /\ domain forbidden SUBSET {EL r sth.colors | r | MEM r l} /\
    find_color st forbidden = (stout, SOME col) ==>
    good_linear_scan_state (stout with colorpool updated_by (\l. col::l)) sth l pos forced mincol /\
    col < stout.colornum /\ col NOTIN domain forbidden /\
    st = stout with <| colorpool := st.colorpool; colornum := st.colornum |> -/
theorem find_color_invariants : ∀ st forbidden stout col sth l pos forced mincol,
    good_linear_scan_state st sth l pos forced mincol ∧
    SUBSET (sptree.domain forbidden) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) ∧ find_color st forbidden = (stout, some col) →
    good_linear_scan_state {stout with colorpool := col :: stout.colorpool} sth l pos forced mincol ∧
    col < stout.colornum ∧ ¬ sptree.domain forbidden col ∧ st = {stout with colorpool := st.colorpool, colornum := st.colornum} := by
  intro st forbidden stout col sth l pos forced mincol h
  rcases h with ⟨hg, hf, he⟩
  cases hc : find_color_in_list st.colorpool forbidden with
  | none =>
    have he' : find_color_in_colornum st forbidden = (stout, some col) := by
      simpa [find_color, hc] using he
    obtain ⟨hg', h1, h2, h3, h4, h5⟩ :=
      find_color_in_colornum_invariants stout col st forbidden sth l pos forced mincol ⟨hg, hf, he'⟩
    exact ⟨hg', h2, h4, h5⟩
  | some out =>
    rcases out with ⟨c, rest⟩
    simp only [find_color, hc, Prod.mk.injEq, Option.some.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    obtain ⟨hm, hnd, l1, l2, hr, hp⟩ := find_color_in_list_output forbidden c st.colorpool rest hc
    have hperm : st.colorpool.Perm (c :: rest) := by
      rw [hp, hr]
      exact List.perm_middle
    have hwhole := hperm.append_right (MAP (fun p => EL p.2 sth.colors) st.active)
    have hmin := hperm.append_right (MAP (fun r => EL r sth.colors) l)
    rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    refine ⟨?_, (Aux.EVERY_iff _ _).mp h8 c hm, hnd, rfl⟩
    refine ⟨h1, h2, ?_, h4, h5, h6, h7, ?_, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_⟩
    · apply (Aux.ALL_DISTINCT_iff _).mpr
      exact hwhole.nodup_iff.mp ((Aux.ALL_DISTINCT_iff _).mp h3)
    · apply (Aux.EVERY_iff _ _).mpr
      intro x hx
      exact (Aux.EVERY_iff _ _).mp h8 x (hperm.mem_iff.mpr hx)
    · apply (Aux.EVERY_iff _ _).mpr
      intro x hx
      exact (Aux.EVERY_iff _ _).mp h22 x (hmin.mem_iff.mpr hx)

/- HOL4: !e reg active regcol colors.
    MAP (\e,r. EL r (LUPDATE regcol reg colors)) (FILTER (\e,r. r <> reg) active) =
    MAP (\e,r. EL r colors) (FILTER (\e,r. r <> reg) active) -/
theorem update_color_active_colors_same {α β γ : Type} [Nonempty γ] : ∀ (_e : α) reg (active : List (β × Nat)) (regcol : γ) colors,
    MAP (fun p => EL p.2 (LUPDATE regcol reg colors)) (FILTER (fun p => p.2 ≠ reg) active) =
    MAP (fun p => EL p.2 colors) (FILTER (fun p => p.2 ≠ reg) active) := by
  intro _e reg active regcol colors
  have hget : ∀ i j (xs : List γ), i ≠ j → EL i (LUPDATE regcol j xs) = EL i xs := by
    intro i
    induction i with
    | zero =>
      intro j xs hij
      cases j with
      | zero => exact (hij rfl).elim
      | succ j => cases xs <;> rfl
    | succ i ih =>
      intro j xs hij
      cases j with
      | zero => cases xs <;> rfl
      | succ j =>
        cases xs with
        | nil => rfl
        | cons x xs =>
          have hij' : i ≠ j := by
            intro heq
            subst j
            exact hij rfl
          simpa [EL, LUPDATE] using ih j xs hij'
  induction active with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.2 ≠ reg
    · simp [HOL.FILTER, hp, HOL.MAP, hget p.2 reg colors hp, ih]
    · simp [HOL.FILTER, hp, ih]

/- HOL4: !(colors : num list) (stacknum : num) l r2 r1. EVERY (\r. EL r colors < stacknum) l /\
    MEM r2 l /\ r1 < LENGTH colors /\ EL r1 (LUPDATE stacknum r1 colors) = EL r2 (LUPDATE stacknum r1 colors) ==> r1 = r2 -/
theorem forced_update_stack_color_lemma : ∀ (colors : List Nat) (stacknum : Nat) l r2 r1,
    EVERY (fun r => EL r colors < stacknum) l ∧ MEM r2 l ∧ r1 < LENGTH colors ∧
    EL r1 (LUPDATE stacknum r1 colors) = EL r2 (LUPDATE stacknum r1 colors) → r1 = r2 := by
  intro colors stacknum l r2 r1 h
  have hget : ∀ i j (xs : List Nat), i ≠ j → EL i (LUPDATE stacknum j xs) = EL i xs := by
    intro i
    induction i with
    | zero =>
      intro j xs hij
      cases j with
      | zero => exact (hij rfl).elim
      | succ j => cases xs <;> rfl
    | succ i ih =>
      intro j xs hij
      cases j with
      | zero => cases xs <;> rfl
      | succ j =>
        cases xs with
        | nil => rfl
        | cons x xs =>
          have hij' : i ≠ j := by
            intro heq
            subst j
            exact hij rfl
          simpa [EL, LUPDATE] using ih j xs hij'
  rcases h with ⟨hall, hmem, hlen, heq⟩
  have hset : ∀ n (xs : List Nat), n < LENGTH xs → EL n (LUPDATE stacknum n xs) = stacknum := by
    intro n
    induction n with
    | zero =>
      intro xs hn
      cases xs with
      | nil => simp at hn
      | cons x xs => rfl
    | succ r1 ih =>
      intro xs hn
      cases xs with
      | nil => simp at hn
      | cons x xs =>
        have hn' : r1 < LENGTH xs := by simpa [LENGTH] using hn
        simpa [EL, LUPDATE] using ih xs hn'
  have hset' := hset r1 colors hlen
  have hlt : EL r2 colors < stacknum := by
    have hmemprop : ∀ {xs : List Nat}, EVERY (fun r => EL r colors < stacknum) xs →
        ∀ x, MEM x xs → EL x colors < stacknum := by
      intro xs
      induction xs with
      | nil => simp [HOL.EVERY, HOL.MEM]
      | cons a as ih =>
        intro h x hm
        simp only [HOL.EVERY] at h
        simp only [HOL.MEM, List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact h.1
        · exact ih h.2 x hm
    exact hmemprop hall r2 hmem
  by_cases hsame : r1 = r2
  · exact hsame
  · have hother : EL r2 (LUPDATE stacknum r1 colors) = EL r2 colors := hget r2 r1 colors (Ne.symm hsame)
    rw [hset'] at heq
    rw [hother] at heq
    omega

/- HOL4: !l. IS_SPARSE_SUBLIST (FILTER P l) l -/
theorem FILTER_IS_SPARSE_SUBLIST {α : Type} (P : α → Prop) : ∀ l, IS_SPARSE_SUBLIST (FILTER P l) l := by
  have sparse_skip : ∀ (u v : List α) (a : α), IS_SPARSE_SUBLIST u v → IS_SPARSE_SUBLIST u (a :: v) := by
    intro u v
    induction v generalizing u with
    | nil =>
      intro a h
      cases u <;> simp [IS_SPARSE_SUBLIST] at h ⊢
    | cons b v ih =>
      intro a h
      cases u with
      | nil => simp [IS_SPARSE_SUBLIST]
      | cons c u =>
        unfold IS_SPARSE_SUBLIST at h ⊢
        exact Or.inr h
  intro l
  induction l with
  | nil => simp [HOL.FILTER, IS_SPARSE_SUBLIST]
  | cons a l ih =>
    have hf : FILTER P (a :: l) = if P a then a :: FILTER P l else FILTER P l := by
      simp [HOL.FILTER]
    rw [hf]
    by_cases h : P a
    · simp only [if_pos h]
      exact Or.inl ⟨rfl, ih⟩
    · simp only [if_neg h]
      exact sparse_skip _ _ a ih

/- HOL4: !l1 l2 x. IS_SPARSE_SUBLIST l1 l2 /\ MEM x l1 ==> MEM x l2 -/
theorem MEM_SPARSE_SUBLIST {α : Type} : ∀ (l1 l2 : List α) x, IS_SPARSE_SUBLIST l1 l2 ∧ MEM x l1 → MEM x l2 := by
  intro l1 l2 x h
  induction l2 generalizing l1 x with
  | nil =>
    cases l1 with
    | nil => simp [HOL.MEM] at h
    | cons a l1 => simp [IS_SPARSE_SUBLIST] at h
  | cons b l2 ih =>
    cases l1 with
    | nil => exact False.elim (by simpa [HOL.MEM] using h.2)
    | cons a l1 =>
      rcases h with ⟨hsub, hmem⟩
      change (a = b ∧ IS_SPARSE_SUBLIST l1 l2) ∨ IS_SPARSE_SUBLIST (a :: l1) l2 at hsub
      simp only [HOL.MEM, List.mem_cons] at hmem ⊢
      rcases hsub with ⟨hab, htail⟩ | hskip
      · rcases hmem with hxa | hxl
        · exact Or.inl (hab ▸ hxa)
        · exact Or.inr (ih l1 x ⟨htail, hxl⟩)
      · have hmem' : MEM x (a :: l1) := by simpa [HOL.MEM] using hmem
        exact Or.inr (ih (a :: l1) x ⟨hskip, hmem'⟩)

/- HOL4: !l1 l2 l. IS_SPARSE_SUBLIST l1 l2 ==> IS_SPARSE_SUBLIST (l ++ l1) (l ++ l2) -/
theorem IS_SPARSE_SUBLIST_APPEND_LEFT {α : Type} : ∀ (l1 l2 l : List α),
    IS_SPARSE_SUBLIST l1 l2 → IS_SPARSE_SUBLIST (l ++ l1) (l ++ l2) := by
  intro l1 l2 l h
  induction l with
  | nil => simpa using h
  | cons a l ih =>
    have hp : IS_SPARSE_SUBLIST (a :: (l ++ l1)) (a :: (l ++ l2)) :=
      Or.inl ⟨rfl, ih⟩
    simpa [List.cons_append] using hp

/- HOL4: !l1 l2 l. IS_SPARSE_SUBLIST l1 l2 ==> IS_SPARSE_SUBLIST (l1 ++ l) (l2 ++ l) -/
theorem IS_SPARSE_SUBLIST_APPEND_RIGHT {α : Type} : ∀ (l1 l2 l : List α),
    IS_SPARSE_SUBLIST l1 l2 → IS_SPARSE_SUBLIST (l1 ++ l) (l2 ++ l) := by
  have hrefl : ∀ (xs : List α), IS_SPARSE_SUBLIST xs xs := by
    intro xs
    induction xs with
    | nil => trivial
    | cons a xs ih => exact Or.inl ⟨rfl, ih⟩
  have hskip : ∀ (u v : List α) (a : α), IS_SPARSE_SUBLIST u v →
      IS_SPARSE_SUBLIST u (a :: v) := by
    intro u v a hu
    cases u with
    | nil => trivial
    | cons x xs => exact Or.inr hu
  have hskipMany : ∀ (pre tail : List α), IS_SPARSE_SUBLIST tail (pre ++ tail) := by
    intro pre
    induction pre with
    | nil => intro tail; simpa using hrefl tail
    | cons a pre ih =>
      intro tail
      simpa [List.cons_append] using hskip _ _ a (ih tail)
  intro l1 l2 l h
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil => simpa using hrefl l
    | cons a as => simp [IS_SPARSE_SUBLIST] at h
  | cons b bs ih =>
    cases l1 with
    | nil => simpa [List.cons_append] using hskipMany (b :: bs) l
    | cons a as =>
      change (a = b ∧ IS_SPARSE_SUBLIST as bs) ∨ IS_SPARSE_SUBLIST (a :: as) bs at h
      simp only [List.cons_append]
      unfold IS_SPARSE_SUBLIST
      rcases h with ⟨hab, ht⟩ | hs
      · exact Or.inl ⟨hab, ih as ht⟩
      · exact Or.inr (ih (a :: as) hs)

/- HOL4: !l1 l2. IS_SPARSE_SUBLIST l1 l2 ==> IS_SPARSE_SUBLIST (MAP f l1) (MAP f l2) -/
theorem MAP_IS_SPARSE_SUBLIST {α β : Type} (f : α → β) : ∀ l1 l2,
    IS_SPARSE_SUBLIST l1 l2 → IS_SPARSE_SUBLIST (MAP f l1) (MAP f l2) := by
  intro l1 l2 h
  induction l2 generalizing l1 with
  | nil =>
    cases l1 <;> simp [IS_SPARSE_SUBLIST] at h ⊢
  | cons y ys ih =>
    cases l1 with
    | nil => simp [IS_SPARSE_SUBLIST]
    | cons x xs =>
      change (x = y ∧ IS_SPARSE_SUBLIST xs ys) ∨ IS_SPARSE_SUBLIST (x :: xs) ys at h
      simp only [MAP, List.map]
      simp only [IS_SPARSE_SUBLIST]
      rcases h with ⟨hxy, ht⟩ | hs
      · exact Or.inl ⟨congrArg f hxy, ih xs ht⟩
      · exact Or.inr (ih (x :: xs) hs)

/- HOL4: !l1 l2. ALL_DISTINCT l2 /\ IS_SPARSE_SUBLIST l1 l2 ==> ALL_DISTINCT l1 -/
theorem ALL_DISTINCT_IS_SPARSE_SUBLIST {α : Type} : ∀ (l1 l2 : List α),
    ALL_DISTINCT l2 ∧ IS_SPARSE_SUBLIST l1 l2 → ALL_DISTINCT l1 := by
  intro l1 l2 h
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil => trivial
    | cons a as => simp [IS_SPARSE_SUBLIST] at h
  | cons b bs ih =>
    cases l1 with
    | nil => trivial
    | cons a as =>
      rcases h with ⟨hd, hs⟩
      simp only [ALL_DISTINCT] at hd ⊢
      change (a = b ∧ IS_SPARSE_SUBLIST as bs) ∨ IS_SPARSE_SUBLIST (a :: as) bs at hs
      rcases hs with ⟨hab, ht⟩ | hskip
      · constructor
        · intro ha
          have hamem : a ∈ bs := MEM_SPARSE_SUBLIST as bs a ⟨ht, ha⟩
          apply hd.1
          simpa [hab] using hamem
        · exact ih as ⟨hd.2, ht⟩
      · exact ih (a :: as) ⟨hd.2, hskip⟩

/- HOL4: !st sth l pos forced reg mincol. id (~(is_phy_var reg) \/ ~(MEM reg l)) /\
    good_linear_scan_state st sth l pos forced mincol /\ reg < LENGTH sth.colors /\ EL reg sth.int_beg <= pos ==>
    ?stout sthout. (M_success stout, sthout) = spill_register (st with active := FILTER (\e,r. r <> reg) st.active) reg sth /\
    good_linear_scan_state stout sthout (reg::l) pos forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    (!r. r <> reg ==> EL r sth.colors = EL r sthout.colors) /\ stout.colormax = st.colormax /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\ st.colormax <= EL reg sthout.colors -/
theorem spill_register_FILTER_invariants_hidden : ∀ st sth l pos forced reg mincol,
    id (¬ is_phy_var reg ∨ ¬ MEM reg l) ∧ good_linear_scan_state st sth l pos forced mincol ∧
    reg < LENGTH sth.colors ∧ EL reg sth.int_beg ≤ pos →
    ∃ stout sthout, (M_success stout, sthout) = spill_register {st with active := FILTER (fun p => p.2 ≠ reg) st.active} reg sth ∧
    good_linear_scan_state stout sthout (reg :: l) pos forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    (∀ r, r ≠ reg → EL r sth.colors = EL r sthout.colors) ∧ stout.colormax = st.colormax ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ st.colormax ≤ EL reg sthout.colors := by
  rintro st sth l pos forced reg mincol ⟨hphy, hg, hr, hpos⟩
  rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  let cs := LUPDATE st.stacknum reg sth.colors
  let ac := FILTER (fun p : Int × Nat => p.2 ≠ reg) st.active
  have hlen : LENGTH cs = LENGTH sth.colors := by simp [cs, Aux.LUPDATE_eq, LENGTH]
  have hreg : EL reg cs = st.stacknum := by
    simpa [cs] using Aux.M12PartI.el_update st.stacknum sth.colors reg reg hr
  have hother : ∀ r, r ≠ reg → EL r cs = EL r sth.colors := by
    intro r hh; exact Aux.M12PartI.el_update_other _ _ _ _ hh
  have hphysame : ∀ r, MEM r l → is_phy_var r → r ≠ reg := by
    intro r hm hp he
    subst r
    exact hphy.elim (fun hn => hn hp) (fun hn => hn hm)
  have hmap : MAP (fun p => EL p.2 cs) ac = MAP (fun p => EL p.2 sth.colors) ac := by
    exact update_color_active_colors_same () reg st.active st.stacknum sth.colors
  have hphymap : MAP (fun r => EL r cs) (FILTER is_phy_var l) =
      MAP (fun r => EL r sth.colors) (FILTER is_phy_var l) := by
    apply List.map_congr_left
    intro r hm
    rw [Aux.FILTER_eq, List.mem_filter] at hm
    exact hother r (hphysame r hm.1 (of_decide_eq_true hm.2))
  have hfresh : ∀ r, MEM r l → r ≠ reg → EL r cs < st.stacknum := by
    intro r hm hn
    rw [hother r hn]
    exact (Aux.EVERY_iff _ _).mp h5 r hm
  have hactive : ∀ p, MEM p ac → MEM p st.active ∧ p.2 ≠ reg := by
    intro p hp
    simp only [ac, Aux.FILTER_eq, MEM, List.mem_filter] at hp
    exact ⟨hp.1, @of_decide_eq_true (p.2 ≠ reg) (Classical.propDecidable _) hp.2⟩
  refine ⟨{st with active := ac, stacknum := st.stacknum + 1}, {sth with colors := cs}, ?_, ?_, hlen,
    fun r hh => (hother r hh).symm, rfl, rfl, rfl, by simpa only [hreg] using h11⟩
  · simp [spill_register, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, update_colors_eqn, hr, cs, ac]
  · refine ⟨h1.trans hlen.symm, h2.trans hlen.symm, ?_, ?_, ?_, ?_, ?_, h8, ?_, h10, by dsimp; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h21, ?_⟩
    · rw [hmap]
      apply ALL_DISTINCT_IS_SPARSE_SUBLIST _ _
      exact ⟨h3, IS_SPARSE_SUBLIST_APPEND_LEFT _ _ _
        (MAP_IS_SPARSE_SUBLIST _ _ _ (FILTER_IS_SPARSE_SUBLIST _ _))⟩
    · exact ⟨by simpa only [hlen] using hr, by simpa only [hlen] using h4⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm
      rcases List.mem_cons.mp hm with rfl | hm
      · dsimp; rw [hreg]; omega
      · by_cases he : r = reg
        · subst r; dsimp; rw [hreg]; omega
        · have := hfresh r hm he; dsimp; omega
    · rw [h6]
      funext c
      apply propext
      constructor
      · rintro ⟨r, hm, hp, hc, he⟩
        exact ⟨r, List.mem_cons_of_mem reg hm, hp, by simpa only [hother r (hphysame r hm hp)] using hc,
          by simpa only [hother r (hphysame r hm hp)] using he⟩
      · rintro ⟨r, hm, hp, hc, he⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · dsimp at hc; rw [hreg] at hc; omega
        · rw [hother r (hphysame r hm hp)] at hc he
          exact ⟨r, hm, hp, hc, he⟩
    · by_cases hp : is_phy_var reg
      · simp only [FILTER, if_pos hp, MAP, List.map_cons, ALL_DISTINCT, hphymap, hreg]
        refine ⟨?_, h7⟩
        rintro hm
        obtain ⟨r, hm, he⟩ := List.mem_map.mp hm
        rw [Aux.FILTER_eq, List.mem_filter] at hm
        have := (Aux.EVERY_iff _ _).mp h5 r hm.1
        omega
      · simpa only [FILTER, if_neg hp, hphymap] using h7
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp
      dsimp
      rw [hother p.2 (hactive p hp).2]
      exact (Aux.EVERY_iff _ _).mp h9 p (hactive p hp).1
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm hc
      rcases List.mem_cons.mp hm with rfl | hm
      · dsimp at hc; rw [hreg] at hc; omega
      · by_cases he : r = reg
        · subst r; dsimp at hc; rw [hreg] at hc; omega
        · rw [hother r he] at hc ⊢
          exact (Aux.EVERY_iff _ _).mp h12 r hm hc
    · exact ⟨hpos, h13⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm ⟨hp, hc⟩
      have hne : r ≠ reg := by intro he; subst r; dsimp at hc; rw [hreg] at hc; omega
      have hm' : MEM r l := (List.mem_cons.mp hm).resolve_left hne
      have ha := (Aux.EVERY_iff _ _).mp h14 r hm' ⟨hp, by simpa only [hother r hne] using hc⟩
      simpa only [ac, Aux.FILTER_eq, List.mem_filter, decide_eq_true_eq] using ⟨ha, hne⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm ha
      have hh := hactive (EL r sth.int_end, r) ha
      have hm' : MEM r l := (List.mem_cons.mp hm).resolve_left hh.2
      exact (Aux.EVERY_iff _ _).mp h15 r hm' hh.1
    · intro r1 r2 ⟨hm1, hm2, hint, he⟩
      change EL r1 cs = EL r2 cs at he
      by_cases he1 : r1 = reg
      · subst r1
        by_cases he2 : r2 = reg
        · exact he2.symm
        · have hm2' := (List.mem_cons.mp hm2).resolve_left he2
          have := hfresh r2 hm2' he2
          rw [hreg] at he; omega
      · by_cases he2 : r2 = reg
        · subst r2
          have hm1' := (List.mem_cons.mp hm1).resolve_left he1
          have := hfresh r1 hm1' he1
          rw [hreg] at he; omega
        · exact h16 r1 r2 ⟨(List.mem_cons.mp hm1).resolve_left he1,
            (List.mem_cons.mp hm2).resolve_left he2, hint, by simpa only [hother r1 he1, hother r2 he2] using he⟩
    · exact Aux.M12PartI.sorted_filter less_FST (fun _ _ _ h h' => Int.le_trans h h') _ _ h17
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp; exact (Aux.EVERY_iff _ _).mp h18 p (hactive p hp).1
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp; exact List.mem_cons_of_mem reg ((Aux.EVERY_iff _ _).mp h19 p (hactive p hp).1)
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp ⟨hm1, hm2, he⟩
      change EL p.1 cs = EL p.2 cs at he
      by_cases he1 : p.1 = reg
      · by_cases he2 : p.2 = reg
        · exact he1.trans he2.symm
        · have hm2' := (List.mem_cons.mp hm2).resolve_left he2
          have := hfresh p.2 hm2' he2
          rw [he1, hreg] at he; omega
      · by_cases he2 : p.2 = reg
        · have hm1' := (List.mem_cons.mp hm1).resolve_left he1
          have := hfresh p.1 hm1' he1
          rw [he2, hreg] at he; omega
        · exact (Aux.EVERY_iff _ _).mp h20 p hp ⟨(List.mem_cons.mp hm1).resolve_left he1,
            (List.mem_cons.mp hm2).resolve_left he2, by simpa only [hother p.1 he1, hother p.2 he2] using he⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (Aux.EVERY_iff _ _).mp h22 c (List.mem_append_left _ hc)
      · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hc
        by_cases he : r = reg
        · subst r; rw [hreg]; omega
        · rw [hother r he]
          exact (Aux.EVERY_iff _ _).mp h22 _
            (List.mem_append_right _ (List.mem_map.mpr ⟨r, (List.mem_cons.mp hm).resolve_left he, rfl⟩))

/- HOL4: ∀st sth l pos forced reg mincol.
    (¬is_phy_var reg ∨ ¬MEM reg l) ∧ good_linear_scan_state st sth l pos forced mincol ∧ reg < LENGTH sth.colors ∧
    sth.int_beg❲reg❳ ≤ pos ⇒ ∃stout sthout.
    (M_success stout,sthout) = spill_register (st with active := FILTER (λ(e,r). r ≠ reg) st.active) reg sth ∧
    good_linear_scan_state stout sthout (reg::l) pos forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    (∀r. r ≠ reg ⇒ sth.colors❲r❳ = sthout.colors❲r❳) ∧ stout.colormax = st.colormax ∧ sthout.int_beg = sth.int_beg ∧
    sthout.int_end = sth.int_end ∧ st.colormax ≤ sthout.colors❲reg❳ -/
theorem spill_register_FILTER_invariants : ∀ st sth l pos forced reg mincol,
    (¬ is_phy_var reg ∨ ¬ MEM reg l) ∧ good_linear_scan_state st sth l pos forced mincol ∧
    reg < LENGTH sth.colors ∧ EL reg sth.int_beg ≤ pos →
    ∃ stout sthout, (M_success stout, sthout) = spill_register {st with active := FILTER (fun p => p.2 ≠ reg) st.active} reg sth ∧
    good_linear_scan_state stout sthout (reg :: l) pos forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    (∀ r, r ≠ reg → EL r sth.colors = EL r sthout.colors) ∧ stout.colormax = st.colormax ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ st.colormax ≤ EL reg sthout.colors := by
  simpa only [id] using spill_register_FILTER_invariants_hidden

/- HOL4: !(reg:num) l. (!(e:int). ~(MEM (e,reg) l)) ==> FILTER (\e,r. r <> reg) l = l -/
theorem FILTER_MEM_active : ∀ (reg : Nat) l, (∀ (e : Int), ¬ MEM (e, reg) l) → FILTER (fun p => p.2 ≠ reg) l = l := by
  intro reg l h
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp : p.2 ≠ reg := by
      intro he
      cases p with
      | mk e r => exact h e (by simp_all)
    simp [HOL.FILTER, hp, ih (fun e he => h e (by simp [he]))]

/- HOL4: !st sth l pos forced reg mincol. (!e. ~(MEM (e,reg) st.active)) /\
    (~(is_phy_var reg) \/ ~(MEM reg l)) /\ good_linear_scan_state st sth l pos forced mincol /\
    reg < LENGTH sth.colors /\ EL reg sth.int_beg <= pos ==>
    ?stout sthout. (M_success stout, sthout) = spill_register st reg sth /\
    good_linear_scan_state stout sthout (reg::l) pos forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. r <> reg ==> EL r sth.colors = EL r sthout.colors) /\ stout.colormax = st.colormax /\ st.colormax <= EL reg sthout.colors -/
theorem spill_register_invariants : ∀ st sth l pos forced reg mincol,
    (∀ e, ¬ MEM (e, reg) st.active) ∧ (¬ is_phy_var reg ∨ ¬ MEM reg l) ∧ good_linear_scan_state st sth l pos forced mincol ∧
    reg < LENGTH sth.colors ∧ EL reg sth.int_beg ≤ pos →
    ∃ stout sthout, (M_success stout, sthout) = spill_register st reg sth ∧
    good_linear_scan_state stout sthout (reg :: l) pos forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ (∀ r, r ≠ reg → EL r sth.colors = EL r sthout.colors) ∧
    stout.colormax = st.colormax ∧ st.colormax ≤ EL reg sthout.colors := by
  intro st sth l pos forced reg mincol h
  obtain ⟨stout, sthout, he, hg, hl, hc, hm, hb, hend, hstack⟩ :=
    spill_register_FILTER_invariants st sth l pos forced reg mincol h.2
  rw [FILTER_MEM_active reg st.active h.1] at he
  exact ⟨stout, sthout, he, hg, hl, hb, hend, hc, hm, hstack⟩

/- HOL4: !forced sth acc. EVERY (\r1,r2. r1 < LENGTH sth.int_beg /\ r2 < LENGTH sth.int_beg) forced ==>
    edges_to_adjlist forced acc sth = (M_success (FOLDL (\acc pair. edges_to_adjlist_step sth pair acc) acc forced), sth) -/
theorem edges_to_adjlist_FOLDL : ∀ forced (sth : linear_scan_hidden_state) acc,
    EVERY (fun p => p.1 < LENGTH sth.int_beg ∧ p.2 < LENGTH sth.int_beg) forced →
    edges_to_adjlist forced acc sth = (M_success (FOLDL (fun acc pair => edges_to_adjlist_step sth pair acc) acc forced), sth) := by
  intro forced
  induction forced with
  | nil => intros; rfl
  | cons p ps ih =>
    intro sth acc h
    rcases p with ⟨a, b⟩
    by_cases hab : a = b
    · simpa [edges_to_adjlist, edges_to_adjlist_step, hab, FOLDL] using ih sth acc h.2
    · by_cases ho : EL a sth.int_beg < EL b sth.int_beg ∨
          (EL a sth.int_beg = EL b sth.int_beg ∧ a ≤ b)
      all_goals
        cases ha : sptree.lookup a acc <;> cases hb : sptree.lookup b acc <;>
        simpa [edges_to_adjlist, edges_to_adjlist_step, FOLDL, hab,
          Bind.bind, st_ex_bind, int_beg_sub_eqn, h.1.1, h.1.2, ho, ha, hb] using
          ih sth (edges_to_adjlist_step sth (a, b) acc) h.2

/- HOL4: !forced sth. !reg. forbidden_is_from_forced forced sth.int_beg reg
    (the [] (lookup reg (FOLDR (\pair acc. edges_to_adjlist_step sth pair acc) LN forced))) -/
theorem edges_to_adjlist_FOLDR_output : ∀ forced (sth : linear_scan_hidden_state), ∀ reg,
    forbidden_is_from_forced forced sth.int_beg reg
      ((sptree.lookup reg (FOLDR (fun pair acc => edges_to_adjlist_step sth pair acc) .LN forced)).getD []) := by
  intro forced
  induction forced with
  | nil => intro sth reg reg2; simp [forbidden_is_from_forced, FOLDR, sptree.lookup, MEM]
  | cons e es ih =>
    intro sth reg reg2
    rcases e with ⟨a, b⟩
    have hi := ih sth reg reg2
    change (_ ∧ _ ∧ _) ↔ _ at hi
    change (_ ∧ _ ∧ _) ↔ _
    by_cases hab : a = b <;>
      by_cases ho : EL a sth.int_beg < EL b sth.int_beg ∨
        (EL a sth.int_beg = EL b sth.int_beg ∧ a ≤ b)
    all_goals
      simp only [FOLDR, List.foldr_cons, edges_to_adjlist_step, hab, ho,
        ↓reduceIte, Aux.lookup_insert] at hi ⊢
      by_cases hra : reg = a <;> by_cases hrb : reg = b <;>
        by_cases hsa : reg2 = a <;> by_cases hsb : reg2 = b <;>
        simp_all [MEM, intbeg_less, Prod.mk.injEq] <;> (try omega)
      all_goals
        have hr : ¬ (EL b sth.int_beg < EL a sth.int_beg ∨
            EL b sth.int_beg = EL a sth.int_beg ∧ b ≤ a) := by omega
        simpa [hr] using hi

/- HOL4: !forced sth. EVERY (\r1,r2. r1 < LENGTH sth.int_beg /\ r2 < LENGTH sth.int_beg) forced ==>
    ?adjlist. edges_to_adjlist forced LN sth = (M_success adjlist, sth) /\
    !reg. forbidden_is_from_forced forced sth.int_beg reg (the [] (lookup reg adjlist)) -/
theorem edges_to_adjlist_output : ∀ forced (sth : linear_scan_hidden_state),
    EVERY (fun p => p.1 < LENGTH sth.int_beg ∧ p.2 < LENGTH sth.int_beg) forced →
    ∃ adjlist, edges_to_adjlist forced .LN sth = (M_success adjlist, sth) ∧
    ∀ reg, forbidden_is_from_forced forced sth.int_beg reg ((sptree.lookup reg adjlist).getD []) := by
  intro forced sth h
  refine ⟨FOLDL (fun acc pair => edges_to_adjlist_step sth pair acc) .LN forced,
    edges_to_adjlist_FOLDL forced sth .LN h, ?_⟩
  intro reg
  have he : FOLDL (fun acc pair => edges_to_adjlist_step sth pair acc) .LN forced =
      FOLDR (fun pair acc => edges_to_adjlist_step sth pair acc) .LN (REVERSE forced) := by
    simp [FOLDL, FOLDR, REVERSE, List.foldr_reverse]
  rw [he]
  simpa only [forbidden_is_from_forced, MEM, REVERSE, List.mem_reverse] using
    edges_to_adjlist_FOLDR_output (REVERSE forced) sth reg

/- HOL4: !st sth reg l pos forced mincol. MEM reg l /\ good_linear_scan_state st sth (reg::l) pos forced mincol ==>
    good_linear_scan_state st sth l pos forced mincol -/
theorem state_invariants_remove_head : ∀ st sth reg l pos forced mincol,
    MEM reg l ∧ good_linear_scan_state st sth (reg :: l) pos forced mincol → good_linear_scan_state st sth l pos forced mincol := by
  intro st sth reg l pos forced mincol h
  rcases h with ⟨hm, hg⟩
  have hmem : ∀ r, r ∈ (reg :: l) ↔ r ∈ l := by
    intro r
    constructor
    · intro hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hm
      · exact hr
    · exact List.mem_cons_of_mem reg
  have hnd : ALL_DISTINCT (MAP (fun r => EL r sth.colors) (FILTER is_phy_var l)) := by
    have hh := hg.2.2.2.2.2.2.1
    by_cases hp : is_phy_var reg
    · simp only [FILTER, if_pos hp, MAP, List.map_cons, ALL_DISTINCT] at hh
      exact hh.2
    · simpa only [FILTER, if_neg hp] using hh
  simp only [good_linear_scan_state, Aux.EVERY_iff, MEM, hmem] at hg ⊢
  rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  refine ⟨h1, h2, h3, h4, h5, h6, hnd, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_⟩
  intro c hc
  apply h22 c
  simp only [List.mem_append, MAP, List.mem_map] at hc ⊢
  rcases hc with hc | ⟨r, hr, rfl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨r, List.mem_cons_of_mem reg hr, rfl⟩

/- HOL4: !forbidden sth active. EVERY (\e,r. r < LENGTH sth.colors) active ==>
    ?optout. find_last_stealable active forbidden sth = (M_success optout, sth) -/
theorem find_last_stealable_success {α : Type} : ∀ forbidden (sth : linear_scan_hidden_state) (active : List (α × Nat)),
    EVERY (fun p => p.2 < LENGTH sth.colors) active →
    ∃ optout, find_last_stealable active forbidden sth = (M_success optout, sth) := by
  intro forbidden sth active
  induction active with
  | nil => intro h; exact ⟨none, rfl⟩
  | cons p ps ih =>
    intro h
    obtain ⟨optout, hout⟩ := ih h.2
    cases optout with
    | some o =>
      refine ⟨some (o.1, p :: o.2), ?_⟩
      simp [find_last_stealable, Bind.bind, Pure.pure,
        st_ex_bind, st_ex_return, hout]
    | none =>
      by_cases hs : ¬ is_phy_var p.2 ∧ sptree.lookup (EL p.2 sth.colors) forbidden = none
      · refine ⟨some (p, ps), ?_⟩
        simp [find_last_stealable, Bind.bind, st_ex_bind, st_ex_return, hout,
          Pure.pure, colors_sub_eqn, h.1, hs]
      · refine ⟨none, ?_⟩
        simp [find_last_stealable, Bind.bind, st_ex_bind, st_ex_return, hout,
          Pure.pure, colors_sub_eqn, h.1, hs]

/- HOL4: !forbidden sth active steal rest.
    find_last_stealable active forbidden sth = (M_success (SOME (steal, rest)), sth) ==>
    ~is_phy_var (SND steal) /\ lookup (EL (SND steal) sth.colors) forbidden = NONE /\
    ?l1 l2. rest = l1 ++ l2 /\ active = l1 ++ steal::l2 -/
theorem find_last_stealable_output {α : Type} : ∀ forbidden sth (active : List (α × Nat)) steal rest,
    find_last_stealable active forbidden sth = (M_success (some (steal, rest)), sth) →
    ¬ is_phy_var steal.2 ∧ sptree.lookup (EL steal.2 sth.colors) forbidden = none ∧
    ∃ l1 l2, rest = l1 ++ l2 ∧ active = l1 ++ steal :: l2 := by
  have hs : ∀ forbidden (sth : linear_scan_hidden_state) (active : List (α × Nat)),
      ∃ res, find_last_stealable active forbidden sth = (res, sth) := by
    intro forbidden sth active
    induction active with
    | nil => exact ⟨M_success none, rfl⟩
    | cons p ps ih =>
      obtain ⟨res, he⟩ := ih
      cases res with
      | M_failure e =>
        exact ⟨M_failure e, by simp [find_last_stealable, Bind.bind, st_ex_bind, he]⟩
      | M_success opt =>
        cases opt with
        | some out =>
          exact ⟨_, by simp [find_last_stealable, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, he]; rfl⟩
        | none =>
          by_cases hb : p.2 < LENGTH sth.colors
          · by_cases hp : ¬ is_phy_var p.2 ∧ sptree.lookup (EL p.2 sth.colors) forbidden = none <;>
              exact ⟨_, by simp [find_last_stealable, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, he, colors_sub_eqn, hb, hp]; rfl⟩
          · exact ⟨_, by simp [find_last_stealable, Bind.bind, st_ex_bind, he, colors_sub_eqn, hb]; rfl⟩
  intro forbidden sth active
  induction active with
  | nil => intros; simp [find_last_stealable, Pure.pure, st_ex_return] at *
  | cons p ps ih =>
    intro steal rest h
    obtain ⟨res, he⟩ := hs forbidden sth ps
    cases res with
    | M_failure e => simp [find_last_stealable, Bind.bind, st_ex_bind, he] at h
    | M_success opt =>
      cases opt with
      | some out =>
        rcases out with ⟨s, tail⟩
        simp [find_last_stealable, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, he] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hp, hc, l1, l2, ht, ha⟩ := ih s tail he
        exact ⟨hp, hc, p :: l1, l2, by simp [ht], by simp [ha]⟩
      | none =>
        by_cases hb : p.2 < LENGTH sth.colors
        · by_cases hp : ¬ is_phy_var p.2 ∧ sptree.lookup (EL p.2 sth.colors) forbidden = none
          · simp [find_last_stealable, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, he, colors_sub_eqn, hb, hp] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hp.1, hp.2, [], ps, rfl, rfl⟩
          · simp [find_last_stealable, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, he, colors_sub_eqn, hb, hp] at h
        · simp [find_last_stealable, Bind.bind, st_ex_bind, he, colors_sub_eqn, hb] at h

/- HOL4: !st sth l pos forced mincol. good_linear_scan_state st sth l pos forced mincol ==>
    EVERY (\e,r. r < LENGTH sth.colors) st.active -/
theorem good_linear_scan_state_active_length_colors : ∀ st sth l pos forced mincol,
    good_linear_scan_state st sth l pos forced mincol → EVERY (fun p => p.2 < LENGTH sth.colors) st.active := by
  intro st sth l pos forced mincol hg
  unfold good_linear_scan_state at hg
  rcases hg with ⟨h1, h2, h3, hl, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, hactive, h20, h21, h22⟩
  have hbound : ∀ xs, EVERY (fun r => r < LENGTH sth.colors) xs →
      ∀ r, MEM r xs → r < LENGTH sth.colors := by
    intro xs
    induction xs with
    | nil => simp [HOL.EVERY, HOL.MEM]
    | cons a as ih =>
      intro hall r hr
      simp only [HOL.EVERY] at hall
      simp only [HOL.MEM, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hall.1
      · exact ih hall.2 r hr
  have hconv : ∀ (active : List (Int × Nat)), EVERY (fun p => MEM p.2 l) active →
      EVERY (fun p => p.2 < LENGTH sth.colors) active := by
    intro active
    induction active with
    | nil => simp [HOL.EVERY]
    | cons p ps ih =>
      intro hm
      simp only [HOL.EVERY] at hm ⊢
      exact ⟨hbound l hl p.2 hm.1, ih hm.2⟩
  exact hconv st.active hactive

/- HOL4: !st reg col rend. color_register st reg col rend =
    do update_colors reg col; return (st with <| active updated_by add_active_interval (rend, reg);
      phyregs := if is_phy_var reg then (insert col ()) st.phyregs else st.phyregs |>) od -/
theorem color_register_eq : ∀ st reg col rend,
    color_register st reg col rend = st_ex_bind (update_colors reg col) (fun _ => st_ex_return
      {st with active := add_active_interval (rend, reg) st.active, phyregs := if is_phy_var reg then sptree.insert col () st.phyregs else st.phyregs}) := by
  intro st reg col rend
  change st_ex_bind (update_colors reg col) (fun _ =>
      if is_phy_var reg then st_ex_return {st with active := add_active_interval (rend, reg) st.active, phyregs := sptree.insert col () st.phyregs}
      else st_ex_return {st with active := add_active_interval (rend, reg) st.active}) = _
  funext sth
  cases h : update_colors reg col sth <;> by_cases hp : is_phy_var reg <;>
    simp [st_ex_bind, st_ex_return, h, hp]

/- HOL4: !st sth l pos forced reg col forbidden mincol.
    good_linear_scan_state st sth l pos forced mincol /\ forbidden_is_from_map_color_forced forced l sth.colors reg forbidden /\
    col NOTIN domain forbidden /\ (is_phy_var reg ==> domain st.phyregs SUBSET domain forbidden) /\
    ~MEM col (st.colorpool ++ MAP (\(e,r). EL r sth.colors) st.active) /\ EL reg sth.int_beg = pos /\
    EL reg sth.int_beg <= EL reg sth.int_end /\ col < st.colornum /\ mincol <= col /\ reg < LENGTH sth.colors /\ ~MEM reg l ==>
    ?stout sthout. (M_success stout, sthout) = color_register st reg col (EL reg sth.int_end) sth /\
    good_linear_scan_state stout sthout (reg::l) pos forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. r <> reg ==> EL r sth.colors = EL r sthout.colors) /\ stout.colormax = st.colormax -/
theorem color_register_invariants : ∀ st sth l pos forced reg col forbidden mincol,
    good_linear_scan_state st sth l pos forced mincol ∧ forbidden_is_from_map_color_forced forced l sth.colors reg forbidden ∧
    ¬ sptree.domain forbidden col ∧ (is_phy_var reg → SUBSET (sptree.domain st.phyregs) (sptree.domain forbidden)) ∧
    ¬ MEM col (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) st.active) ∧ EL reg sth.int_beg = pos ∧
    EL reg sth.int_beg ≤ EL reg sth.int_end ∧ col < st.colornum ∧ mincol ≤ col ∧ reg < LENGTH sth.colors ∧ ¬ MEM reg l →
    ∃ stout sthout, (M_success stout, sthout) = color_register st reg col (EL reg sth.int_end) sth ∧
    good_linear_scan_state stout sthout (reg :: l) pos forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ (∀ r, r ≠ reg → EL r sth.colors = EL r sthout.colors) ∧
    stout.colormax = st.colormax := by
  rintro st sth l pos forced reg col forbidden mincol
    ⟨hg, hf, hnot, hphys, hfree, hpos, hi, hc, hmin, hr, hn⟩
  rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  let cs := LUPDATE col reg sth.colors
  let ac := add_active_interval (EL reg sth.int_end, reg) st.active
  have hlen : LENGTH cs = LENGTH sth.colors := by simp [cs, Aux.LUPDATE_eq, LENGTH]
  have hreg : EL reg cs = col := by
    simpa [cs] using Aux.M12PartI.el_update col sth.colors reg reg hr
  have hother : ∀ r, r ≠ reg → EL r cs = EL r sth.colors := by
    intro r hh; exact Aux.M12PartI.el_update_other _ _ _ _ hh
  have hold : ∀ r, MEM r l → EL r cs = EL r sth.colors := by
    intro r hm; exact hother r (by intro he; subst r; exact hn hm)
  have hmapl : MAP (fun r => EL r cs) l = MAP (fun r => EL r sth.colors) l :=
    List.map_congr_left hold
  have hmapphy : MAP (fun r => EL r cs) (FILTER is_phy_var l) =
      MAP (fun r => EL r sth.colors) (FILTER is_phy_var l) := by
    apply List.map_congr_left
    intro r hm
    rw [Aux.FILTER_eq] at hm
    exact hold r (List.mem_filter.mp hm).1
  have hmapac : MAP (fun p => EL p.2 cs) st.active = MAP (fun p => EL p.2 sth.colors) st.active := by
    apply List.map_congr_left
    intro p hp
    exact hold p.2 ((Aux.EVERY_iff _ _).mp h19 p hp)
  obtain ⟨hsort, a1, a2, ha, hac⟩ :=
    add_active_interval_output (α := Unit) (EL reg sth.int_end) reg st.active () ac ⟨h17, rfl⟩
  have hmemac : ∀ p, MEM p ac ↔ p = (EL reg sth.int_end, reg) ∨ MEM p st.active := by
    intro p
    rw [hac, ha]
    simp only [MEM, List.mem_append, List.mem_cons]
    simp [or_assoc, or_comm, or_left_comm]
  have hperm : (MAP (fun p => EL p.2 cs) ac).Perm (col :: MAP (fun p => EL p.2 sth.colors) st.active) := by
    rw [hac, MAP, List.map_append, List.map_cons, hreg, ha]
    have hm : MAP (fun p => EL p.2 sth.colors) (a1 ++ a2) = MAP (fun p => EL p.2 cs) (a1 ++ a2) := by
      rw [← ha]; exact hmapac.symm
    rw [hm, MAP, List.map_append]
    exact List.perm_middle
  have hcollide : ∀ r, MEM r l → interval_intersect
      (EL reg sth.int_beg, EL reg sth.int_end) (EL r sth.int_beg, EL r sth.int_end) → EL r sth.colors ≠ col := by
    intro r hm hint he
    have hp : pos ≤ EL r sth.int_end := by simpa only [interval_intersect, hpos] using hint.1
    have hact := (Aux.EVERY_iff _ _).mp h14 r hm ⟨hp, by rw [he]; omega⟩
    exact hfree (List.mem_append_right _ (List.mem_map.mpr ⟨(EL r sth.int_end, r), hact, he⟩))
  refine ⟨{st with active := ac, phyregs := if is_phy_var reg then sptree.insert col () st.phyregs else st.phyregs},
    {sth with colors := cs}, ?_, ?_, hlen, rfl, rfl, fun r hh => (hother r hh).symm, rfl⟩
  · rw [color_register_eq]
    simp [st_ex_bind, st_ex_return, update_colors_eqn, hr, cs, ac]
  · refine ⟨h1.trans hlen.symm, h2.trans hlen.symm, ?_, ?_, ?_, ?_, ?_, h8, ?_, h10, h11,
      ?_, ⟨by simpa only [hpos] using (Int.le_refl pos), h13⟩, ?_, ?_, ?_, hsort, ?_, ?_, ?_, h21, ?_⟩
    · apply (Aux.ALL_DISTINCT_iff _).mpr
      apply (List.Perm.append_left st.colorpool hperm).nodup_iff.mpr
      exact (List.perm_middle).nodup_iff.mpr
        ((List.nodup_cons).mpr ⟨hfree, (Aux.ALL_DISTINCT_iff _).mp h3⟩)
    · exact ⟨by simpa only [hlen] using hr, by simpa only [hlen] using h4⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm
      rcases List.mem_cons.mp hm with rfl | hm
      · dsimp; rw [hreg]; omega
      · dsimp; rw [hold r hm]; exact (Aux.EVERY_iff _ _).mp h5 r hm
    · funext c
      apply propext
      by_cases hp : is_phy_var reg
      · simp only [if_pos hp, Aux.M12PartI.domain_insert_eq, INSERT, h6]
        constructor
        · rintro (rfl | ⟨r, hm, hp', hc', he⟩)
          · exact ⟨reg, List.mem_cons_self, hp, by rw [hreg]; omega, hreg.symm⟩
          · exact ⟨r, List.mem_cons_of_mem reg hm, hp', by simpa only [hold r hm] using hc', by simpa only [hold r hm] using he⟩
        · rintro ⟨r, hm, hp', hc', he⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inl (by simpa only [hreg] using he)
          · exact Or.inr ⟨r, hm, hp', by simpa only [hold r hm] using hc', by simpa only [hold r hm] using he⟩
      · simp only [if_neg hp, h6]
        constructor
        · rintro ⟨r, hm, hp', hc', he⟩
          exact ⟨r, List.mem_cons_of_mem reg hm, hp', by simpa only [hold r hm] using hc', by simpa only [hold r hm] using he⟩
        · rintro ⟨r, hm, hp', hc', he⟩
          have hm' := (List.mem_cons.mp hm).resolve_left (by intro heq; subst r; exact hp hp')
          exact ⟨r, hm', hp', by simpa only [hold r hm'] using hc', by simpa only [hold r hm'] using he⟩
    · by_cases hp : is_phy_var reg
      · simp only [FILTER, if_pos hp, MAP, List.map_cons, ALL_DISTINCT, hmapphy, hreg]
        refine ⟨?_, h7⟩
        intro hm
        obtain ⟨r, hmr, he⟩ := List.mem_map.mp hm
        rw [Aux.FILTER_eq, List.mem_filter] at hmr
        apply hnot
        apply hphys hp
        rw [h6]
        exact ⟨r, hmr.1, of_decide_eq_true hmr.2, by rw [he]; omega, he.symm⟩
      · simpa only [FILTER, if_neg hp, hmapphy] using h7
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp
      rcases (hmemac p).mp hp with rfl | hp
      · dsimp; rw [hreg]; exact hc
      · dsimp; rw [hold p.2 ((Aux.EVERY_iff _ _).mp h19 p hp)]
        exact (Aux.EVERY_iff _ _).mp h9 p hp
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm hh
      rcases List.mem_cons.mp hm with rfl | hm
      · dsimp; rw [hreg]; exact hc
      · dsimp at hh ⊢; rw [hold r hm] at hh ⊢; exact (Aux.EVERY_iff _ _).mp h12 r hm hh
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm hh
      apply (hmemac _).mpr
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ((Aux.EVERY_iff _ _).mp h14 r hm ⟨hh.1, by simpa only [hold r hm] using hh.2⟩)
    · apply (Aux.EVERY_iff _ _).mpr
      intro r hm hh
      rcases (hmemac _).mp hh with hh | hh
      all_goals change pos ≤ 1 + EL r sth.int_end
      · have he := congrArg Prod.snd hh
        dsimp at he
        subst r
        omega
      · rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact (Aux.EVERY_iff _ _).mp h15 r hm hh
    · intro r1 r2 ⟨hm1, hm2, hint, he⟩
      change EL r1 cs = EL r2 cs at he
      rcases List.mem_cons.mp hm1 with he1 | htail1
      · subst r1
        rcases List.mem_cons.mp hm2 with he2 | htail2
        · subst r2; rfl
        · exact False.elim (hcollide r2 htail2 hint (by simpa only [hreg, hold r2 htail2] using he.symm))
      · rcases List.mem_cons.mp hm2 with he2 | htail2
        · subst r2
          exact False.elim (hcollide r1 htail1 ⟨hint.2, hint.1⟩ (by simpa only [hreg, hold r1 htail1] using he))
        · exact h16 r1 r2 ⟨htail1, htail2, hint, by simpa only [hold r1 htail1, hold r2 htail2] using he⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp
      rcases (hmemac p).mp hp with rfl | hp
      · rfl
      · exact (Aux.EVERY_iff _ _).mp h18 p hp
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp
      rcases (hmemac p).mp hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem reg ((Aux.EVERY_iff _ _).mp h19 p hp)
    · apply (Aux.EVERY_iff _ _).mpr
      intro p hp ⟨hm1, hm2, he⟩
      change EL p.1 cs = EL p.2 cs at he
      rcases List.mem_cons.mp hm1 with he1 | hm1
      · rcases List.mem_cons.mp hm2 with he2 | hm2
        · exact he1.trans he2.symm
        · exfalso
          apply hnot
          have hh := hf p.2 ⟨hm2, Or.inr (by simpa only [← he1] using hp)⟩
          have heq : col = EL p.2 sth.colors := by simpa only [he1, hreg, hold p.2 hm2] using he
          rw [heq]; exact hh
      · rcases List.mem_cons.mp hm2 with he2 | hm2
        · exfalso
          apply hnot
          have hh := hf p.1 ⟨hm1, Or.inl (by simpa only [← he2] using hp)⟩
          have heq : EL p.1 sth.colors = col := by simpa only [he2, hreg, hold p.1 hm1] using he
          rw [← heq]; exact hh
        · exact (Aux.EVERY_iff _ _).mp h20 p hp ⟨hm1, hm2, by simpa only [hold p.1 hm1, hold p.2 hm2] using he⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro c hm
      rcases List.mem_append.mp hm with hpool | hregs
      · exact (Aux.EVERY_iff _ _).mp h22 c (List.mem_append_left _ hpool)
      · obtain ⟨r, hmem, heq⟩ := List.mem_map.mp hregs
        change EL r cs = c at heq
        rw [← heq]
        rcases List.mem_cons.mp hmem with heq | htail
        · subst r; rw [hreg]; exact hmin
        · rw [hold r htail]
          exact (Aux.EVERY_iff _ _).mp h22 _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, htail, rfl⟩))

/- HOL4: !st sth l forbidden forced reg force mincol. ~MEM reg l /\
    good_linear_scan_state st sth l (EL reg sth.int_beg) forced mincol /\ reg < LENGTH sth.colors /\
    forbidden_is_from_map_color_forced forced l sth.colors reg forbidden /\
    (is_phy_var reg ==> domain st.phyregs SUBSET domain forbidden) /\ EL reg sth.int_beg <= EL reg sth.int_end ==>
    ?stout sthout. (M_success stout, sthout) = find_spill st forbidden reg (EL reg sth.int_end) force sth /\
    good_linear_scan_state stout sthout (reg::l) (EL reg sth.int_beg) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. ~MEM r (reg::l) ==> EL r sthout.colors = EL r sth.colors) /\
    (!r. MEM r l /\ is_phy_var r ==> EL r sthout.colors = EL r sth.colors) /\ stout.colormax = st.colormax -/
theorem find_spill_invariants : ∀ st sth l forbidden forced reg force mincol,
    ¬ MEM reg l ∧ good_linear_scan_state st sth l (EL reg sth.int_beg) forced mincol ∧ reg < LENGTH sth.colors ∧
    forbidden_is_from_map_color_forced forced l sth.colors reg forbidden ∧
    (is_phy_var reg → SUBSET (sptree.domain st.phyregs) (sptree.domain forbidden)) ∧ EL reg sth.int_beg ≤ EL reg sth.int_end →
    ∃ stout sthout, (M_success stout, sthout) = find_spill st forbidden reg (EL reg sth.int_end) force sth ∧
    good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
    (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧ stout.colormax = st.colormax := by
  rintro st sth l forbidden forced reg force mincol ⟨hn, hg, hr, hf, hphys, hi⟩
  have hspill : ∃ stout sthout, (M_success stout, sthout) = spill_register st reg sth ∧
      good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧
      LENGTH sthout.colors = LENGTH sth.colors ∧ sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
      (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
      (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧ stout.colormax = st.colormax := by
    have hna : ∀ e, ¬ MEM (e, reg) st.active := by
      intro e he
      exact hn ((Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e, reg) he)
    obtain ⟨s, sh, he, hs, hl, hb, hend, hcol, hm, _⟩ :=
      spill_register_invariants st sth l (EL reg sth.int_beg) forced reg mincol ⟨hna, Or.inr hn, hg, hr, Int.le_refl _⟩
    exact ⟨s, sh, he, hs, hl, hb, hend,
      fun r hh => (hcol r (by intro heq; subst r; exact hh (List.mem_cons_self))).symm,
      fun r hh => (hcol r (by intro heq; subst r; exact hn hh.1)).symm, hm⟩
  obtain ⟨opt, hfind⟩ := find_last_stealable_success forbidden sth st.active
    (good_linear_scan_state_active_length_colors st sth l _ forced mincol hg)
  rw [find_spill]
  simp only [Bind.bind, st_ex_bind, hfind]
  cases opt with
  | none => exact hspill
  | some p =>
    rcases p with ⟨⟨e, sreg⟩, rest⟩
    obtain ⟨hnotphy, hlookup, a1, a2, hrest, ha⟩ :=
      find_last_stealable_output forbidden sth st.active (e, sreg) rest hfind
    have hsactive : MEM (e, sreg) st.active := by rw [ha]; simp [MEM]
    have hsmem := (Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e, sreg) hsactive
    have hsbound := (Aux.EVERY_iff _ _).mp hg.2.2.2.1 sreg hsmem
    have hsbeg := (Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.2.2.2.2.2.1 sreg hsmem
    have hscol := (Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.2.1 (e, sreg) hsactive
    have hsmin := (Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (EL sreg sth.colors)
      (by exact List.mem_append_right _ (List.mem_map.mpr ⟨sreg, hsmem, rfl⟩))
    have hnd : ¬ MEM (EL sreg sth.colors) (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) rest) := by
      have hp : (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) st.active).Perm
          (EL sreg sth.colors :: (st.colorpool ++ MAP (fun p => EL p.2 sth.colors) rest)) := by
        rw [ha, hrest]
        simpa only [MAP, List.map_append, List.map_cons, List.append_assoc] using
          (List.perm_middle :
            ((st.colorpool ++ MAP (fun p : Int × Nat => EL p.2 sth.colors) a1) ++ EL sreg sth.colors :: MAP (fun p => EL p.2 sth.colors) a2).Perm
            (EL sreg sth.colors :: ((st.colorpool ++ MAP (fun p : Int × Nat => EL p.2 sth.colors) a1) ++ MAP (fun p => EL p.2 sth.colors) a2)))
      exact (List.nodup_cons.mp (hp.nodup_iff.mp ((Aux.ALL_DISTINCT_iff _).mp hg.2.2.1))).1
    have hrestne : ∀ p, MEM p rest → p.2 ≠ sreg := by
      intro p hp he
      exact hnd (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, by rw [he]⟩))
    have hfilter : FILTER (fun p : Int × Nat => p.2 ≠ sreg) st.active = rest := by
      rw [ha, Aux.M12PartI.filter_append, FILTER, if_neg (by simp)]
      rw [Aux.M12PartI.filter_eq_self _ a1 (by intro p hp; apply hrestne p; rw [hrest]; exact List.mem_append_left _ hp),
        Aux.M12PartI.filter_eq_self _ a2 (by intro p hp; apply hrestne p; rw [hrest]; exact List.mem_append_right _ hp)]
      exact hrest.symm
    by_cases hsteal : force ∨ EL reg sth.int_end < e
    · simp only [if_pos hsteal, colors_sub_eqn, if_pos hsbound, st_ex_bind]
      obtain ⟨s, sh, he, hs, hl, hcols, hmax, hb, hend, _⟩ :=
        spill_register_FILTER_invariants st sth l (EL reg sth.int_beg) forced sreg mincol
          ⟨Or.inl hnotphy, hg, hsbound, hsbeg⟩
      rw [hfilter] at he
      have hshape : s = {st with active := rest, stacknum := st.stacknum + 1} ∧
          sh = {sth with colors := LUPDATE st.stacknum sreg sth.colors} := by
        simpa [spill_register, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, update_colors_eqn, hsbound] using he
      have hs' := state_invariants_remove_head s sh sreg l _ forced mincol ⟨hsmem, hs⟩
      have hf' : forbidden_is_from_map_color_forced forced l sh.colors reg forbidden := by
        intro r hh
        have hne : r ≠ sreg := by
          intro heq; subst r
          have hd := hf sreg hh
          obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hd
          rw [hlookup] at hv; cases hv
        rw [← hcols r hne]
        exact hf r hh
      have hphys' : is_phy_var reg → SUBSET (sptree.domain s.phyregs) (sptree.domain forbidden) := by
        rw [hshape.1]; exact hphys
      have hfree : ¬ MEM (EL sreg sth.colors) (s.colorpool ++ MAP (fun p => EL p.2 sh.colors) s.active) := by
        have hm : MAP (fun p => EL p.2 sh.colors) rest = MAP (fun p => EL p.2 sth.colors) rest := by
          apply List.map_congr_left
          intro p hp; exact (hcols p.2 (hrestne p hp)).symm
        simpa only [hshape.1, hm] using hnd
      have hnot : ¬ sptree.domain forbidden (EL sreg sth.colors) := by
        intro hd; obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hd
        rw [hlookup] at hv; cases hv
      obtain ⟨so, sho, ho, hgo, hlo, hbo, heo, hco, hmo⟩ :=
        color_register_invariants s sh l (EL reg sth.int_beg) forced reg (EL sreg sth.colors) forbidden mincol
          ⟨hs', hf', hnot, hphys', hfree, by rw [hb], by rw [hb, hend]; exact hi,
            by rw [hshape.1]; exact hscol, hsmin, by rw [hl]; exact hr, hn⟩
      refine ⟨so, sho, ?_, hgo, hlo.trans hl, hbo.trans hb, heo.trans hend, ?_, ?_, hmo.trans hmax⟩
      · simpa only [← he, st_ex_bind, hend] using ho
      · intro r hh
        have hrreg : r ≠ reg := by intro heq; subst r; exact hh (List.mem_cons_self)
        have hrsteal : r ≠ sreg := by intro heq; subst r; exact hh (List.mem_cons_of_mem reg hsmem)
        exact (hco r hrreg).symm.trans ((hcols r hrsteal).symm)
      · intro r hh
        have hrreg : r ≠ reg := by intro heq; subst r; exact hn hh.1
        have hrsteal : r ≠ sreg := by intro heq; subst r; exact hnotphy hh.2
        exact (hco r hrreg).symm.trans ((hcols r hrsteal).symm)
    · simpa only [if_neg hsteal] using hspill

/- HOL4: !st sth l preferred (forbidden:num_set) forced reg force mincol. ~MEM reg l /\
    good_linear_scan_state st sth l (EL reg sth.int_beg) forced mincol /\ reg < LENGTH sth.colors /\
    forbidden_is_from_map_color_forced forced l sth.colors reg forbidden /\
    (is_phy_var reg ==> domain st.phyregs SUBSET domain forbidden) /\
    domain forbidden SUBSET {EL r sth.colors | r | MEM r l} /\ EL reg sth.int_beg <= EL reg sth.int_end ==>
    ?stout sthout. (M_success stout, sthout) = linear_reg_alloc_step_aux st forbidden preferred reg (EL reg sth.int_end) force sth /\
    good_linear_scan_state stout sthout (reg::l) (EL reg sth.int_beg) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. ~MEM r (reg::l) ==> EL r sthout.colors = EL r sth.colors) /\
    (!r. MEM r l /\ is_phy_var r ==> EL r sthout.colors = EL r sth.colors) /\ stout.colormax = st.colormax -/
theorem linear_reg_alloc_step_aux_invariants : ∀ st sth l preferred (forbidden : num_set) forced reg force mincol,
    ¬ MEM reg l ∧ good_linear_scan_state st sth l (EL reg sth.int_beg) forced mincol ∧ reg < LENGTH sth.colors ∧
    forbidden_is_from_map_color_forced forced l sth.colors reg forbidden ∧
    (is_phy_var reg → SUBSET (sptree.domain st.phyregs) (sptree.domain forbidden)) ∧
    SUBSET (sptree.domain forbidden) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) ∧ EL reg sth.int_beg ≤ EL reg sth.int_end →
    ∃ stout sthout, (M_success stout, sthout) = linear_reg_alloc_step_aux st forbidden preferred reg (EL reg sth.int_end) force sth ∧
    good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
    (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧ stout.colormax = st.colormax := by
  rintro st sth l preferred forbidden forced reg force mincol ⟨hn, hg, hr, hf, hphy, hsub, hi⟩
  have hchoose : ∀ s c,
      good_linear_scan_state {s with colorpool := c :: s.colorpool} sth l (EL reg sth.int_beg) forced mincol →
      c < s.colornum → ¬ sptree.domain forbidden c → s.colormax = st.colormax → s.phyregs = st.phyregs →
      ∃ stout sthout, (M_success stout, sthout) = color_register s reg c (EL reg sth.int_end) sth ∧
        good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧
        LENGTH sthout.colors = LENGTH sth.colors ∧ sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
        (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
        (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧ stout.colormax = st.colormax := by
    intro s c hs hc hnot hmax hpr
    rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    have hgood : good_linear_scan_state s sth l (EL reg sth.int_beg) forced mincol :=
      ⟨h1, h2, h3.2, h4, h5, h6, h7, h8.2, h9, h10, h11, h12,
        h13, h14, h15, h16, h17, h18, h19, h20, h21, h22.2⟩
    obtain ⟨sout, shout, he, hgo, hl, hb, hend, hcols, hm⟩ :=
      color_register_invariants s sth l (EL reg sth.int_beg) forced reg c forbidden mincol
        ⟨hgood, hf, hnot, by simpa only [hpr] using hphy, h3.1, rfl, hi, hc, h22.1, hr, hn⟩
    refine ⟨sout, shout, he, hgo, hl, hb, hend, ?_, ?_, hm.trans hmax⟩
    · intro r hh
      exact (hcols r (by intro heq; subst r; exact hh (by simp [MEM]))).symm
    · intro r hh
      exact (hcols r (by intro heq; subst r; exact hn hh.1)).symm
  unfold linear_reg_alloc_step_aux
  cases hpref : find_color_in_list (FILTER (fun c => c ∈ st.colorpool) preferred) forbidden with
  | some out =>
    rcases out with ⟨c, rest⟩
    obtain ⟨hc, hnot, _⟩ := find_color_in_list_output forbidden c _ rest hpref
    have hc' : MEM c st.colorpool := Aux.M12PartI.mem_filter_pred (fun x : Nat => x ∈ st.colorpool) preferred c hc
    have hperm := Aux.M12PartI.perm_filter_remove c st.colorpool
      ((List.nodup_append.mp ((Aux.ALL_DISTINCT_iff _).mp hg.2.2.1)).1) hc'
    have hgood : good_linear_scan_state
        {st with colorpool := c :: FILTER (fun x => x ≠ c) st.colorpool} sth l (EL reg sth.int_beg) forced mincol := by
      rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
      refine ⟨h1, h2, ?_, h4, h5, h6, h7, ?_, h9, h10, h11, h12,
        h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_⟩
      · exact (Aux.ALL_DISTINCT_iff _).mpr ((hperm.append_right _).nodup_iff.mp ((Aux.ALL_DISTINCT_iff _).mp h3))
      · exact (Aux.EVERY_iff _ _).mpr (fun x hx => (Aux.EVERY_iff _ _).mp h8 x (hperm.mem_iff.mpr hx))
      · exact (Aux.EVERY_iff _ _).mpr (fun x hx => (Aux.EVERY_iff _ _).mp h22 x ((hperm.append_right _).mem_iff.mpr hx))
    simpa only [hpref] using hchoose {st with colorpool := FILTER (fun x => x ≠ c) st.colorpool} c
      hgood ((Aux.EVERY_iff _ _).mp hg.2.2.2.2.2.2.2.1 c hc') hnot rfl rfl
  | none =>
    cases hfind : find_color st forbidden with
    | mk s opt =>
      have hfields : (find_color st forbidden).1.colormax = st.colormax ∧
          (find_color st forbidden).1.phyregs = st.phyregs := by
        cases hpool : find_color_in_list st.colorpool forbidden with
        | some p => cases p; simp [find_color, hpool]
        | none =>
          simp only [find_color, hpool, find_color_in_colornum]
          split <;> exact ⟨rfl, rfl⟩
      rw [hfind] at hfields
      obtain ⟨hmax, hpr⟩ := hfields
      cases opt with
      | some c =>
        obtain ⟨hs, hc, hnot, _⟩ := find_color_invariants st forbidden s c sth l (EL reg sth.int_beg) forced mincol ⟨hg, hsub, hfind⟩
        simpa only [hpref, hfind] using hchoose s c hs hc hnot hmax hpr
      | none =>
        have heq : s = st := by
          cases hpool : find_color_in_list st.colorpool forbidden with
          | some p => cases p; simp [find_color, hpool] at hfind
          | none =>
            by_cases hbound : st.colormax ≤ st.colornum
            · exact (Prod.mk.inj (by simpa only [find_color, hpool, find_color_in_colornum, if_pos hbound] using hfind)).1.symm
            · simp [find_color, hpool, find_color_in_colornum, hbound] at hfind
        subst s
        simpa only [hpref, hfind] using find_spill_invariants st sth l forbidden forced reg force mincol ⟨hn, hg, hr, hf, hphy, hi⟩

/- HOL4: !l sth. EVERY (\r. r < LENGTH sth.colors) l ==>
    st_ex_MAP colors_sub l sth = (M_success (MAP (\r. EL r sth.colors) l), sth) -/
theorem st_ex_MAP_colors_sub : ∀ l (sth : linear_scan_hidden_state), EVERY (fun r => r < LENGTH sth.colors) l →
    st_ex_MAP colors_sub l sth = (M_success (MAP (fun r => EL r sth.colors) l), sth) := by
  intro l sth
  induction l with
  | nil => intro h; rfl
  | cons r rs ih =>
    intro h
    simp [st_ex_MAP, st_ex_bind, st_ex_return, colors_sub_eqn, h.1, ih h.2, MAP]

/- HOL4: !st sth l moves forced_adj forced reg pos mincol. ~MEM reg l /\
    good_linear_scan_state st sth l pos forced mincol /\ pos <= (EL reg sth.int_beg) /\ reg < LENGTH sth.colors /\
    forbidden_is_from_forced_list forced l reg (the [] (lookup reg forced_adj)) /\
    EVERY (\r. MEM r l) (the [] (lookup reg forced_adj)) /\
    EVERY (\r. r < LENGTH sth.colors) (the [] (lookup reg forced_adj)) /\
    EVERY (\r. r < LENGTH sth.colors) (the [] (lookup reg moves)) /\ EL reg sth.int_beg <= EL reg sth.int_end ==>
    ?stout sthout. (M_success stout, sthout) = linear_reg_alloc_step_pass1 forced_adj moves st reg sth /\
    good_linear_scan_state stout sthout (reg::l) (EL reg sth.int_beg) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. ~MEM r (reg::l) ==> EL r sthout.colors = EL r sth.colors) /\
    (!r. MEM r l /\ is_phy_var r ==> EL r sthout.colors = EL r sth.colors) /\
    (phystack_on_stack l st sth ==> phystack_on_stack (reg::l) stout sthout) /\ stout.colormax = st.colormax -/
theorem linear_reg_alloc_step_pass1_invariants : ∀ st sth l moves forced_adj forced reg pos mincol,
    ¬ MEM reg l ∧ good_linear_scan_state st sth l pos forced mincol ∧ pos ≤ EL reg sth.int_beg ∧ reg < LENGTH sth.colors ∧
    forbidden_is_from_forced_list forced l reg ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => MEM r l) ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => r < LENGTH sth.colors) ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => r < LENGTH sth.colors) ((sptree.lookup reg moves).getD []) ∧ EL reg sth.int_beg ≤ EL reg sth.int_end →
    ∃ stout sthout, (M_success stout, sthout) = linear_reg_alloc_step_pass1 forced_adj moves st reg sth ∧
    good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
    (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧
    (phystack_on_stack l st sth → phystack_on_stack (reg :: l) stout sthout) ∧ stout.colormax = st.colormax := by
  rintro st sth l moves fa forced reg pos mincol ⟨hn, hg, hp, hr, hf, hprev, hfa, hm, hi⟩
  have hbr : reg < LENGTH sth.int_beg := by rw [hg.1]; exact hr
  have her : reg < LENGTH sth.int_end := by rw [hg.2.1]; exact hr
  obtain ⟨st0, hr0, hg0, hmax0⟩ := remove_inactive_intervals_invariants
    (EL reg sth.int_beg) st sth l pos forced mincol ⟨hg, hp⟩
  have hstackpres : ∀ st1 sh1,
      (∀ r, MEM r l ∧ is_phy_var r → EL r sh1.colors = EL r sth.colors) →
      st1.colormax = st.colormax →
      (is_phy_var reg → 2 * st1.colormax ≤ reg → st1.colormax ≤ EL reg sh1.colors) →
      phystack_on_stack l st sth → phystack_on_stack (reg :: l) st1 sh1 := by
    intro st1 sh1 hphy hmax hnew hstack r ⟨hmem, hpr, hge⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hnew hpr hge
    · rw [hphy r ⟨hmem, hpr⟩, hmax]
      exact hstack r ⟨hmem, hpr, by simpa [hmax] using hge⟩
  have hspill : ∃ st1 sh1, (M_success st1, sh1) = spill_register st0 reg sth ∧
      good_linear_scan_state st1 sh1 (reg :: l) (EL reg sth.int_beg) forced mincol ∧
      LENGTH sh1.colors = LENGTH sth.colors ∧ sh1.int_beg = sth.int_beg ∧ sh1.int_end = sth.int_end ∧
      (∀ r, ¬ MEM r (reg :: l) → EL r sh1.colors = EL r sth.colors) ∧
      (∀ r, MEM r l ∧ is_phy_var r → EL r sh1.colors = EL r sth.colors) ∧
      (phystack_on_stack l st sth → phystack_on_stack (reg :: l) st1 sh1) ∧ st1.colormax = st.colormax := by
    have hnotactive : ∀ e, ¬ MEM (e, reg) st0.active := by
      intro e he
      exact hn ((Aux.EVERY_iff _ _).mp hg0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e, reg) he)
    obtain ⟨st1, sh1, he, hg1, hl1, hb1, he1, hc1, hmax1, hcol1⟩ :=
      spill_register_invariants st0 sth l (EL reg sth.int_beg) forced reg mincol
        ⟨hnotactive, Or.inr hn, hg0, hr, Int.le_refl _⟩
    have hphy1 : ∀ r, MEM r l ∧ is_phy_var r → EL r sh1.colors = EL r sth.colors := by
      intro r hh
      exact (hc1 r (by intro heq; subst r; exact hn hh.1)).symm
    refine ⟨st1, sh1, he, hg1, hl1, hb1, he1, ?_, hphy1, ?_, hmax1.trans hmax0⟩
    · intro r hnot
      exact (hc1 r (by intro heq; subst r; exact hnot (by simp [MEM]))).symm
    · apply hstackpres st1 sh1 hphy1 (hmax1.trans hmax0)
      intro _ _
      simpa only [hmax1] using hcol1
  simp only [linear_reg_alloc_step_pass1, Bind.bind, st_ex_bind,
    int_beg_sub_eqn, if_pos hbr, int_end_sub_eqn, if_pos her, ← hr0]
  by_cases hstack : is_stack_var reg
  · simpa only [if_pos hstack] using hspill
  · simp only [if_neg hstack]
    have hfmap := st_ex_MAP_colors_sub _ sth hfa
    have hmmap := st_ex_MAP_colors_sub _ sth hm
    have hopt : ∀ o : Option (List Nat),
        linear_reg_alloc_step_pass1.match_1 (fun _ => List Nat) o (fun _ => []) (fun xs => xs) = o.getD [] := by
      intro o; cases o <;> rfl
    simp only [hopt]
    simp only [st_ex_bind, hfmap]
    by_cases hphy : is_phy_var reg
    · simp only [if_pos hphy]
      by_cases hsmall : reg < 2 * st0.colormax
      · simp only [if_pos hsmall]
        let cols := MAP (fun r => EL r sth.colors) ((sptree.lookup reg fa).getD [])
        let fc := sptree.fromAList (MAP (fun c => (c, ())) cols)
        have hfc : sptree.domain fc = LIST_TO_SET cols := Aux.M12PartI.domain_from_units cols
        have hforced : forbidden_is_from_map_color_forced forced l sth.colors reg (sptree.union st0.phyregs fc) := by
          intro r hh
          rw [Aux.M12PartI.domain_union]
          apply Or.inr
          rw [hfc]
          exact List.mem_map.mpr ⟨r, hf r hh, rfl⟩
        have hsub : SUBSET (sptree.domain (sptree.union st0.phyregs fc))
            (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) := by
          intro c hc
          rw [Aux.M12PartI.domain_union] at hc
          rcases hc with hc | hc
          · rw [hg0.2.2.2.2.2.1] at hc
            obtain ⟨r, hrl, _, _, he⟩ := hc
            exact ⟨r, he, hrl⟩
          · rw [hfc] at hc
            obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hc
            exact ⟨r, rfl, (Aux.EVERY_iff _ _).mp hprev r hr'⟩
        obtain ⟨st1, sh1, he, hg1, hl1, hb1, he1, hc1, hphy1, hmax1⟩ :=
          linear_reg_alloc_step_aux_invariants st0 sth l [] (sptree.union st0.phyregs fc) forced reg True mincol
            ⟨hn, hg0, hr, hforced, by intro _ c hc; rw [Aux.M12PartI.domain_union]; exact Or.inl hc, hsub, hi⟩
        refine ⟨st1, sh1, ?_, hg1, hl1, hb1, he1, hc1, hphy1, ?_, hmax1.trans hmax0⟩
        · simpa [fc, cols, Option.getD] using he
        · apply hstackpres st1 sh1 hphy1 (hmax1.trans hmax0)
          intro _ hge
          rw [hmax1] at hge
          omega
      · simpa only [if_neg hsmall] using hspill
    · simp only [if_neg hphy, st_ex_bind, hmmap]
      let cols := MAP (fun r => EL r sth.colors) ((sptree.lookup reg fa).getD [])
      let fc := sptree.fromAList (MAP (fun c => (c, ())) cols)
      have hfc : sptree.domain fc = LIST_TO_SET cols := Aux.M12PartI.domain_from_units cols
      have hforced : forbidden_is_from_map_color_forced forced l sth.colors reg fc := by
        intro r hh
        rw [hfc]
        exact List.mem_map.mpr ⟨r, hf r hh, rfl⟩
      have hsub : SUBSET (sptree.domain fc) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) := by
        intro c hc
        rw [hfc] at hc
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hc
        exact ⟨r, rfl, (Aux.EVERY_iff _ _).mp hprev r hr'⟩
      obtain ⟨st1, sh1, he, hg1, hl1, hb1, he1, hc1, hphy1, hmax1⟩ :=
        linear_reg_alloc_step_aux_invariants st0 sth l
          (MAP (fun r => EL r sth.colors) ((sptree.lookup reg moves).getD [])) fc forced reg False mincol
          ⟨hn, hg0, hr, hforced, fun h => (hphy h).elim, hsub, hi⟩
      refine ⟨st1, sh1, ?_, hg1, hl1, hb1, he1, hc1, hphy1, ?_, hmax1.trans hmax0⟩
      · simpa [fc, cols, Option.getD] using he
      · exact hstackpres st1 sh1 hphy1 (hmax1.trans hmax0) (fun h => (hphy h).elim)

/- HOL4: !st sth l moves forced_adj forced reg pos mincol. ~MEM reg l /\
    good_linear_scan_state st sth l pos forced mincol /\ pos <= (EL reg sth.int_beg) /\ reg < LENGTH sth.colors /\
    forbidden_is_from_forced_list forced l reg (the [] (lookup reg forced_adj)) /\
    EVERY (\r. MEM r l) (the [] (lookup reg forced_adj)) /\
    EVERY (\r. r < LENGTH sth.colors) (the [] (lookup reg forced_adj)) /\
    EVERY (\r. r < LENGTH sth.colors) (the [] (lookup reg moves)) /\ EL reg sth.int_beg <= EL reg sth.int_end ==>
    ?stout sthout. (M_success stout, sthout) = linear_reg_alloc_step_pass2 forced_adj moves st reg sth /\
    good_linear_scan_state stout sthout (reg::l) (EL reg sth.int_beg) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\
    (!r. ~MEM r (reg::l) ==> EL r sthout.colors = EL r sth.colors) /\
    (!r. MEM r l /\ is_phy_var r ==> EL r sthout.colors = EL r sth.colors) /\ stout.colormax = st.colormax -/
theorem linear_reg_alloc_step_pass2_invariants : ∀ st sth l moves forced_adj forced reg pos mincol,
    ¬ MEM reg l ∧ good_linear_scan_state st sth l pos forced mincol ∧ pos ≤ EL reg sth.int_beg ∧ reg < LENGTH sth.colors ∧
    forbidden_is_from_forced_list forced l reg ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => MEM r l) ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => r < LENGTH sth.colors) ((sptree.lookup reg forced_adj).getD []) ∧
    EVERY (fun r => r < LENGTH sth.colors) ((sptree.lookup reg moves).getD []) ∧ EL reg sth.int_beg ≤ EL reg sth.int_end →
    ∃ stout sthout, (M_success stout, sthout) = linear_reg_alloc_step_pass2 forced_adj moves st reg sth ∧
    good_linear_scan_state stout sthout (reg :: l) (EL reg sth.int_beg) forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧
    (∀ r, ¬ MEM r (reg :: l) → EL r sthout.colors = EL r sth.colors) ∧
    (∀ r, MEM r l ∧ is_phy_var r → EL r sthout.colors = EL r sth.colors) ∧ stout.colormax = st.colormax := by
  rintro st sth l moves fa forced reg pos mincol ⟨hn, hg, hp, hr, hf, hprev, hfa, hm, hi⟩
  have hbr : reg < LENGTH sth.int_beg := by rw [hg.1]; exact hr
  have her : reg < LENGTH sth.int_end := by rw [hg.2.1]; exact hr
  obtain ⟨st0, hr0, hg0, hmax0⟩ := remove_inactive_intervals_invariants
    (EL reg sth.int_beg) st sth l pos forced mincol ⟨hg, hp⟩
  let cols := MAP (fun r => EL r sth.colors) ((sptree.lookup reg fa).getD [])
  let fc := sptree.fromAList (MAP (fun c => (c, ())) cols)
  have hfc : sptree.domain fc = LIST_TO_SET cols := Aux.M12PartI.domain_from_units cols
  have hfcforced : forbidden_is_from_map_color_forced forced l sth.colors reg fc := by
    intro r hh
    rw [hfc]
    exact List.mem_map.mpr ⟨r, hf r hh, rfl⟩
  have hfcsub : SUBSET (sptree.domain fc) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) := by
    intro c hc
    rw [hfc] at hc
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hc
    exact ⟨r, rfl, (Aux.EVERY_iff _ _).mp hprev r hr'⟩
  have hphysub : SUBSET (sptree.domain st0.phyregs) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) := by
    intro c hc
    rw [hg0.2.2.2.2.2.1] at hc
    obtain ⟨r, hrl, _, _, he⟩ := hc
    exact ⟨r, he, hrl⟩
  let forb := if is_phy_var reg then sptree.union st0.phyregs fc else fc
  have hforb : forbidden_is_from_map_color_forced forced l sth.colors reg forb := by
    intro r hh
    by_cases hphy : is_phy_var reg
    · rw [show forb = sptree.union st0.phyregs fc by simp [forb, hphy], Aux.M12PartI.domain_union]
      exact Or.inr (hfcforced r hh)
    · simpa [forb, hphy] using hfcforced r hh
  have hphys : is_phy_var reg → SUBSET (sptree.domain st0.phyregs) (sptree.domain forb) := by
    intro hphy c hc
    rw [show forb = sptree.union st0.phyregs fc by simp [forb, hphy], Aux.M12PartI.domain_union]
    exact Or.inl hc
  have hsub : SUBSET (sptree.domain forb) (fun c => ∃ r, c = EL r sth.colors ∧ MEM r l) := by
    intro c hc
    by_cases hphy : is_phy_var reg
    · rw [show forb = sptree.union st0.phyregs fc by simp [forb, hphy], Aux.M12PartI.domain_union] at hc
      exact hc.elim (hphysub c) (hfcsub c)
    · exact hfcsub c (by simpa [forb, hphy] using hc)
  obtain ⟨stout, sout, hout, hgout, hl, hb, he, hc, hphyout, hmax⟩ :=
    linear_reg_alloc_step_aux_invariants st0 sth l
      (if is_phy_var reg then [] else MAP (fun r => EL r sth.colors) ((sptree.lookup reg moves).getD []))
      forb forced reg False mincol ⟨hn, hg0, hr, hforb, hphys, hsub, hi⟩
  refine ⟨stout, sout, ?_, hgout, hl, hb, he, hc, hphyout, hmax.trans hmax0⟩
  have hfmap := st_ex_MAP_colors_sub _ sth hfa
  have hmmap := st_ex_MAP_colors_sub _ sth hm
  unfold linear_reg_alloc_step_pass2
  have hopt : ∀ o : Option (List Nat),
      linear_reg_alloc_step_pass1.match_1 (fun _ => List Nat) o (fun _ => []) (fun xs => xs) = o.getD [] := by
    intro o; cases o <;> rfl
  simp only [hopt]
  by_cases hphy : is_phy_var reg <;>
    simpa [linear_reg_alloc_step_pass2, Bind.bind, st_ex_bind, int_beg_sub_eqn, int_end_sub_eqn,
      hbr, her, ← hr0, hfmap, hmmap, hphy, forb, fc, cols] using hout

/- HOL4: !int_beg. transitive (intbeg_less int_beg) -/
theorem intbeg_less_transitive : ∀ int_beg, transitive (intbeg_less int_beg) := by
  intro int_beg a b c hab hbc
  unfold intbeg_less at hab hbc ⊢
  rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hbc with hbc | ⟨hbc, hbc'⟩
  · exact Or.inl (Int.lt_trans hab hbc)
  · exact Or.inl (lt_of_lt_of_eq hab hbc)
  · exact Or.inl (lt_of_eq_of_lt hab hbc)
  · exact Or.inr ⟨hab.trans hbc, Nat.le_trans hab' hbc'⟩

/- HOL4: !int_beg. total (intbeg_less int_beg) -/
theorem intbeg_less_total : ∀ int_beg, total (intbeg_less int_beg) := by
  intro int_beg a b
  unfold intbeg_less
  by_cases h : EL a int_beg < EL b int_beg
  · exact Or.inl (Or.inl h)
  · by_cases he : EL a int_beg = EL b int_beg
    · by_cases hab : a ≤ b
      · exact Or.inl (Or.inr ⟨he, hab⟩)
      · exact Or.inr (Or.inr ⟨he.symm, Nat.le_of_not_ge hab⟩)
    · exact Or.inr (Or.inl (Int.lt_of_not_ge (fun hge => he (Int.le_antisymm hge (Int.le_of_not_gt h)))))

/- HOL4: !regl st sth l pos b moves forced_adj forced mincol.
    SORTED (intbeg_less sth.int_beg) regl /\ (!r1 r2. MEM r1 l /\ MEM r2 regl ==> intbeg_less sth.int_beg r1 r2) /\
    ALL_DISTINCT regl /\ EVERY (\r. ~MEM r regl) l /\ good_linear_scan_state st sth l pos forced mincol /\
    EVERY (\r. pos <= (EL r sth.int_beg)) regl /\ EVERY (\r. r < LENGTH sth.colors) regl /\
    (!r. forbidden_is_from_forced_sublist (l++regl) forced sth.int_beg r (the [] (lookup r forced_adj))) /\
    EVERY (\r1,r2. MEM r1 (l ++ regl) /\ MEM r2 (l ++ regl)) forced /\
    (!r1. EVERY (\r2. r2 < LENGTH sth.colors) (the [] (lookup r1 forced_adj))) /\
    (!r1. EVERY (\r2. r2 < LENGTH sth.colors) (the [] (lookup r1 moves))) /\
    EVERY (\r. EL r sth.int_beg <= EL r sth.int_end) regl ==>
    ?stout sthout posout. (M_success stout, sthout) = st_ex_FOLDL ((if b then linear_reg_alloc_step_pass1 else linear_reg_alloc_step_pass2) forced_adj moves) st regl sth /\
    good_linear_scan_state stout sthout ((REVERSE regl) ++ l) (posout) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\ (!r. ~MEM r (l++regl) ==> EL r sthout.colors = EL r sth.colors) /\
    (b ==> (phystack_on_stack l st sth ==> phystack_on_stack ((REVERSE regl) ++ l) stout sthout)) /\ stout.colormax = st.colormax -/
theorem st_ex_FOLDL_linear_reg_alloc_step_passn_invariants_lemma : ∀ regl st sth l pos (b : Prop) moves forced_adj forced mincol,
    SORTED (intbeg_less sth.int_beg) regl ∧ (∀ r1 r2, MEM r1 l ∧ MEM r2 regl → intbeg_less sth.int_beg r1 r2) ∧
    ALL_DISTINCT regl ∧ EVERY (fun r => ¬ MEM r regl) l ∧ good_linear_scan_state st sth l pos forced mincol ∧
    EVERY (fun r => pos ≤ EL r sth.int_beg) regl ∧ EVERY (fun r => r < LENGTH sth.colors) regl ∧
    (∀ r, forbidden_is_from_forced_sublist (l ++ regl) forced sth.int_beg r ((sptree.lookup r forced_adj).getD [])) ∧
    EVERY (fun p => MEM p.1 (l ++ regl) ∧ MEM p.2 (l ++ regl)) forced ∧
    (∀ r1, EVERY (fun r2 => r2 < LENGTH sth.colors) ((sptree.lookup r1 forced_adj).getD [])) ∧
    (∀ r1, EVERY (fun r2 => r2 < LENGTH sth.colors) ((sptree.lookup r1 moves).getD [])) ∧
    EVERY (fun r => EL r sth.int_beg ≤ EL r sth.int_end) regl →
    ∃ stout sthout posout,
    (M_success stout, sthout) = st_ex_FOLDL ((if b then linear_reg_alloc_step_pass1 else linear_reg_alloc_step_pass2) forced_adj moves) st regl sth ∧
    good_linear_scan_state stout sthout (REVERSE regl ++ l) posout forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ (∀ r, ¬ MEM r (l ++ regl) → EL r sthout.colors = EL r sth.colors) ∧
    (b → phystack_on_stack l st sth → phystack_on_stack (REVERSE regl ++ l) stout sthout) ∧ stout.colormax = st.colormax := by
  intro regl
  induction regl with
  | nil =>
    rintro st sth l pos b moves fa forced mincol
      ⟨_, _, _, _, hg, _, _, _, _, _, _, _⟩
    exact ⟨st, sth, pos, rfl, hg, rfl, rfl, rfl, by intros; rfl, by intros; assumption, rfl⟩
  | cons reg rs ih =>
    rintro st sth l pos b moves fa forced mincol
      ⟨hsort, hbefore, hdistinct, hdisjoint, hg, hpos, hbound, hf, hforced, hfa, hmoves, hints⟩
    have hhead := Aux.M12PartI.sorted_head _ (intbeg_less_transitive sth.int_beg) reg rs hsort
    have htail := Aux.M12PartI.sorted_tail _ reg rs hsort
    have hnot : ¬ MEM reg l := by
      intro hr
      exact (Aux.EVERY_iff _ _).mp hdisjoint reg hr (by simp [MEM])
    have hflist : forbidden_is_from_forced_list forced l reg ((sptree.lookup reg fa).getD []) := by
      intro r ⟨hr, he⟩
      exact ((hf reg r).mp ⟨by intro hh; subst r; exact hnot hr,
        he, hbefore r reg ⟨hr, by simp [MEM]⟩⟩).1
    have hfprev : EVERY (fun r => MEM r l) ((sptree.lookup reg fa).getD []) := by
      apply (Aux.EVERY_iff _ _).mpr
      intro r hr
      have hh := (hf reg r).mpr ⟨hr, by simp [MEM]⟩
      have hrall : MEM r (l ++ reg :: rs) := by
        rcases hh.2.1 with he | he
        · exact ((Aux.EVERY_iff _ _).mp hforced (r, reg) he).1
        · exact ((Aux.EVERY_iff _ _).mp hforced (reg, r) he).2
      simp only [MEM, List.mem_append, List.mem_cons] at hrall
      rcases hrall with hr | rfl | hr
      · exact hr
      · exact False.elim (hh.1 rfl)
      · have hforward := (Aux.EVERY_iff _ _).mp hhead r hr
        have hneq := hh.1
        have hback := hh.2.2
        unfold intbeg_less at hforward hback
        exact False.elim (hneq (by omega))
    have hstep : ∃ st1 sh1,
        (M_success st1, sh1) =
          (if b then linear_reg_alloc_step_pass1 else linear_reg_alloc_step_pass2) fa moves st reg sth ∧
        good_linear_scan_state st1 sh1 (reg :: l) (EL reg sth.int_beg) forced mincol ∧
        LENGTH sh1.colors = LENGTH sth.colors ∧ sh1.int_beg = sth.int_beg ∧ sh1.int_end = sth.int_end ∧
        (∀ r, ¬ MEM r (reg :: l) → EL r sh1.colors = EL r sth.colors) ∧
        (b → phystack_on_stack l st sth → phystack_on_stack (reg :: l) st1 sh1) ∧ st1.colormax = st.colormax := by
      by_cases hb : b
      · obtain ⟨st1, sh1, he, hg1, hl1, hb1, he1, hc1, _, hst1, hmax1⟩ :=
          linear_reg_alloc_step_pass1_invariants st sth l moves fa forced reg pos mincol
            ⟨hnot, hg, hpos.1, hbound.1, hflist, hfprev, hfa reg, hmoves reg, hints.1⟩
        exact ⟨st1, sh1, by simpa [hb] using he, hg1, hl1, hb1, he1, hc1, fun _ => hst1, hmax1⟩
      · obtain ⟨st1, sh1, he, hg1, hl1, hb1, he1, hc1, _, hmax1⟩ :=
          linear_reg_alloc_step_pass2_invariants st sth l moves fa forced reg pos mincol
            ⟨hnot, hg, hpos.1, hbound.1, hflist, hfprev, hfa reg, hmoves reg, hints.1⟩
        exact ⟨st1, sh1, by simpa [hb] using he, hg1, hl1, hb1, he1, hc1,
          fun h => (hb h).elim, hmax1⟩
    obtain ⟨st1, sh1, hstep, hg1, hl1, hb1, he1, hc1, hst1, hmax1⟩ := hstep
    have hmemswap : ∀ r, MEM r ((reg :: l) ++ rs) ↔ MEM r (l ++ reg :: rs) := by
      intro r
      simp [MEM, or_assoc, or_left_comm]
    have hbefore1 : ∀ r1 r2, MEM r1 (reg :: l) ∧ MEM r2 rs → intbeg_less sh1.int_beg r1 r2 := by
      intro r1 r2 ⟨hr1, hr2⟩
      rw [hb1]
      rcases List.mem_cons.mp hr1 with rfl | hr1
      · exact (Aux.EVERY_iff _ _).mp hhead r2 hr2
      · exact hbefore r1 r2 ⟨hr1, List.mem_cons_of_mem _ hr2⟩
    have hdisjoint1 : EVERY (fun r => ¬ MEM r rs) (reg :: l) := by
      refine ⟨hdistinct.1, ?_⟩
      apply (Aux.EVERY_iff _ _).mpr
      intro r hr hh
      exact (Aux.EVERY_iff _ _).mp hdisjoint r hr (List.mem_cons_of_mem _ hh)
    have hpos1 : EVERY (fun r => EL reg sth.int_beg ≤ EL r sh1.int_beg) rs := by
      apply (Aux.EVERY_iff _ _).mpr
      intro r hr
      rw [hb1]
      have hh := (Aux.EVERY_iff _ _).mp hhead r hr
      unfold intbeg_less at hh
      omega
    obtain ⟨st2, sh2, pos2, hfold, hg2, hl2, hb2, he2, hc2, hst2, hmax2⟩ :=
      ih st1 sh1 (reg :: l) (EL reg sth.int_beg) b moves fa forced mincol
        ⟨by simpa [hb1] using htail, hbefore1, hdistinct.2, hdisjoint1, hg1, hpos1,
          by simpa [hl1] using hbound.2,
          by intro r r2; simpa only [hb1, hmemswap] using hf r r2,
          by simpa only [Aux.EVERY_iff, hmemswap] using hforced,
          by simpa only [hl1] using hfa, by simpa only [hl1] using hmoves,
          by simpa only [hb1, he1] using hints.2⟩
    refine ⟨st2, sh2, pos2, ?_, ?_, hl2.trans hl1, hb2.trans hb1, he2.trans he1, ?_, ?_, hmax2.trans hmax1⟩
    · simp only [st_ex_FOLDL, st_ex_bind, ← hstep]
      exact hfold
    · simpa only [REVERSE, List.reverse_cons, List.append_assoc, List.singleton_append] using hg2
    · intro r hr
      have hr' : ¬ MEM r ((reg :: l) ++ rs) := by simpa only [hmemswap] using hr
      rw [hc2 r hr']
      exact hc1 r (fun hh => hr' (List.mem_append_left _ hh))
    · intro hb hs
      have hh := hst2 hb (hst1 hb hs)
      simpa only [REVERSE, List.reverse_cons, List.append_assoc, List.singleton_append] using hh

/- HOL4: !regl st sth pos b moves forced_adj forced mincol. SORTED (intbeg_less sth.int_beg) regl /\
    ALL_DISTINCT regl /\ good_linear_scan_state st sth [] pos forced mincol /\
    EVERY (\r. pos <= (EL r sth.int_beg)) regl /\ EVERY (\r. r < LENGTH sth.colors) regl /\
    (!r. forbidden_is_from_forced_sublist regl forced sth.int_beg r (the [] (lookup r forced_adj))) /\
    EVERY (\r1,r2. MEM r1 regl /\ MEM r2 regl) forced /\
    (!r1. EVERY (\r2. r2 < LENGTH sth.colors) (the [] (lookup r1 forced_adj))) /\
    (!r1. EVERY (\r2. r2 < LENGTH sth.colors) (the [] (lookup r1 moves))) /\
    EVERY (\r. EL r sth.int_beg <= EL r sth.int_end) regl ==>
    ?stout sthout posout. (M_success stout, sthout) = st_ex_FOLDL ((if b then linear_reg_alloc_step_pass1 else linear_reg_alloc_step_pass2) forced_adj moves) st regl sth /\
    good_linear_scan_state stout sthout (REVERSE regl) (posout) forced mincol /\ LENGTH sthout.colors = LENGTH sth.colors /\
    sthout.int_beg = sth.int_beg /\ sthout.int_end = sth.int_end /\ (!r. ~MEM r regl ==> EL r sthout.colors = EL r sth.colors) /\
    (b ==> phystack_on_stack (REVERSE regl) stout sthout) /\ stout.colormax = st.colormax -/
theorem st_ex_FOLDL_linear_reg_alloc_step_passn_invariants : ∀ regl st sth pos (b : Prop) moves forced_adj forced mincol,
    SORTED (intbeg_less sth.int_beg) regl ∧ ALL_DISTINCT regl ∧ good_linear_scan_state st sth [] pos forced mincol ∧
    EVERY (fun r => pos ≤ EL r sth.int_beg) regl ∧ EVERY (fun r => r < LENGTH sth.colors) regl ∧
    (∀ r, forbidden_is_from_forced_sublist regl forced sth.int_beg r ((sptree.lookup r forced_adj).getD [])) ∧
    EVERY (fun p => MEM p.1 regl ∧ MEM p.2 regl) forced ∧
    (∀ r1, EVERY (fun r2 => r2 < LENGTH sth.colors) ((sptree.lookup r1 forced_adj).getD [])) ∧
    (∀ r1, EVERY (fun r2 => r2 < LENGTH sth.colors) ((sptree.lookup r1 moves).getD [])) ∧
    EVERY (fun r => EL r sth.int_beg ≤ EL r sth.int_end) regl →
    ∃ stout sthout posout,
    (M_success stout, sthout) = st_ex_FOLDL ((if b then linear_reg_alloc_step_pass1 else linear_reg_alloc_step_pass2) forced_adj moves) st regl sth ∧
    good_linear_scan_state stout sthout (REVERSE regl) posout forced mincol ∧ LENGTH sthout.colors = LENGTH sth.colors ∧
    sthout.int_beg = sth.int_beg ∧ sthout.int_end = sth.int_end ∧ (∀ r, ¬ MEM r regl → EL r sthout.colors = EL r sth.colors) ∧
    (b → phystack_on_stack (REVERSE regl) stout sthout) ∧ stout.colormax = st.colormax := by
  rintro regl st sth pos b moves forced_adj forced mincol
    ⟨hs, hd, hg, hp, hb, hf, hforced, ha, hm, hi⟩
  obtain ⟨stout, sthout, posout, he, hg', hl, hbeg, hend, hc, hstack, hmax⟩ :=
    st_ex_FOLDL_linear_reg_alloc_step_passn_invariants_lemma regl st sth [] pos b moves forced_adj forced mincol
      ⟨hs, by simp [MEM], hd, trivial, hg, hp, hb, by simpa using hf,
        by simpa using hforced, ha, hm, hi⟩
  refine ⟨stout, sthout, posout, he, ?_, hl, hbeg, hend, ?_, ?_, hmax⟩
  · simpa using hg'
  · simpa using hc
  · intro h
    simpa using hstack h (by simp [phystack_on_stack, MEM])

/- HOL4: !sth i1 i2. i1 < LENGTH sth.sorted_regs /\ i2 < LENGTH sth.sorted_regs ==>
    ?sthout. swap_regs i1 i2 sth = (M_success (), sthout) /\
    sthout = sth with sorted_regs := LUPDATE (EL i1 sth.sorted_regs) i2 (LUPDATE (EL i2 sth.sorted_regs) i1 sth.sorted_regs) -/
theorem swap_regs_eq : ∀ (sth : linear_scan_hidden_state) i1 i2,
    i1 < LENGTH sth.sorted_regs ∧ i2 < LENGTH sth.sorted_regs →
    ∃ sthout, swap_regs i1 i2 sth = (M_success (), sthout) ∧
    sthout = {sth with sorted_regs := LUPDATE (EL i1 sth.sorted_regs) i2 (LUPDATE (EL i2 sth.sorted_regs) i1 sth.sorted_regs)} := by
  intro sth i1 i2 h
  refine ⟨{sth with sorted_regs := LUPDATE (EL i1 sth.sorted_regs) i2 (LUPDATE (EL i2 sth.sorted_regs) i1 sth.sorted_regs)}, ?_, rfl⟩
  have hlen : ∀ (e : Nat) (n : Nat) (xs : List Nat), LENGTH (LUPDATE e n xs) = LENGTH xs := by
    intro e n xs
    induction xs generalizing n <;> cases n <;> simp [LUPDATE, *]
  simp [swap_regs, Bind.bind, st_ex_bind, sorted_regs_sub_eqn,
    update_sorted_regs_eqn, h.1, h.2] <;>
    (have hlen : LENGTH (LUPDATE (EL i2 sth.sorted_regs) i1 sth.sorted_regs) = LENGTH sth.sorted_regs := by
        exact hlen _ _ _
     rw [hlen]
     exact h.2)

/- HOL4: !b x y z. (if b then x else y) = z <=> ((b /\ x = z) \/ (~b /\ y=z)) -/
theorem if_thm {α : Type} : ∀ (b : Prop) (x y z : α), ((if b then x else y) = z) ↔ ((b ∧ x = z) ∨ (¬ b ∧ y = z)) := by
  intro b x y z
  by_cases h : b <;> simp [h]

/- HOL4: !l i. i < LENGTH l ==> ?l1 x l2. l = l1 ++ [x] ++ l2 /\ LENGTH l1 = i -/
theorem split_at_indice_sing {α : Type} : ∀ (l : List α) i, i < LENGTH l → ∃ l1 x l2, l = l1 ++ [x] ++ l2 ∧ LENGTH l1 = i := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => exact ⟨[], a, l, by simp, by simp⟩
    | succ i =>
      have hi' : i < LENGTH l := by simpa using hi
      obtain ⟨l1, x, l2, heq, hlen⟩ := ih i hi'
      refine ⟨a :: l1, x, l2, ?_, ?_⟩
      · simp [heq, List.cons_append]
      · simp [hlen]

/- HOL4: !l i. i <= LENGTH l ==> ?l1 l2. l = l1 ++ l2 /\ LENGTH l1 = i -/
theorem split_at_indice {α : Type} : ∀ (l : List α) i, i ≤ LENGTH l → ∃ l1 l2, l = l1 ++ l2 ∧ LENGTH l1 = i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi; subst i; exact ⟨[], [], by simp, by simp⟩
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => exact ⟨[], a :: l, by simp, by simp⟩
    | succ i =>
      have hi' : i ≤ LENGTH l := by simpa using hi
      obtain ⟨l1, l2, heq, hlen⟩ := ih i hi'
      exact ⟨a :: l1, l2, by simp [heq, List.cons_append], by simp [hlen]⟩

/- HOL4: !l i1 i2. i1 < LENGTH l /\ i2 < LENGTH l ==> PERM l (LUPDATE (EL i1 l) i2 (LUPDATE (EL i2 l) i1 l)) -/
theorem swap_perm_lemma {α : Type} [Nonempty α] : ∀ (l : List α) i1 i2, i1 < LENGTH l ∧ i2 < LENGTH l →
    PERM l (LUPDATE (EL i1 l) i2 (LUPDATE (EL i2 l) i1 l)) := by
  have hs : ∀ (xs : List α) j (a : α), j < LENGTH xs →
      List.Perm (a :: xs) (EL j xs :: LUPDATE a j xs) := by
    intro xs
    induction xs with
    | nil => intros; simp_all
    | cons b xs ih =>
      intro j a hj
      cases j with
      | zero => exact List.Perm.swap _ _ _
      | succ j =>
        have hp := ih j a (by simpa [LENGTH] using hj)
        exact (List.Perm.swap b a xs).trans
          ((List.Perm.cons b hp).trans (List.Perm.swap _ _ _))
  intro l
  induction l with
  | nil => intros; simp_all
  | cons a xs ih =>
    intro i j h
    rw [Aux.PERM_iff]
    cases i with
    | zero =>
      cases j with
      | zero => exact List.Perm.refl _
      | succ j => exact hs xs j a (by simpa [LENGTH] using h.2)
    | succ i =>
      cases j with
      | zero => exact hs xs i a (by simpa [LENGTH] using h.1)
      | succ j =>
        exact List.Perm.cons a ((Aux.PERM_iff _ _).mp (ih i j (by simpa [LENGTH] using h)))

/- HOL4: !n x y l. x < n /\ n <= LENGTH l ==> TAKE n (LUPDATE y x l) = LUPDATE y x (TAKE n l) -/
theorem LUPDATE_TAKE {α : Type} : ∀ n x (y : α) l, x < n ∧ n ≤ LENGTH l → TAKE n (LUPDATE y x l) = LUPDATE y x (TAKE n l) := by
  intro n
  induction n with
  | zero => simp
  | succ n ihn =>
    intro x y l h
    cases l with
    | nil => simp at h
    | cons a l =>
      cases x with
      | zero => simp [HOL.TAKE, HOL.LUPDATE]
      | succ x =>
        simp only [HOL.TAKE, HOL.LUPDATE]
        have h' : x < n ∧ n ≤ LENGTH l := by
          simp [HOL.LENGTH] at h
          omega
        simpa [HOL.TAKE, HOL.LUPDATE] using congrArg (fun z => a :: z) (ihn x y l h')

/- HOL4: !sth i1 i2 sthout. swap_regs i1 i2 sth = (M_success (), sthout) ==>
    (!n. i1 < n /\ i2 < n /\ n <= LENGTH sth.sorted_regs ==> PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs)) -/
theorem swap_regs_perm : ∀ sth i1 i2 sthout, swap_regs i1 i2 sth = (M_success (), sthout) →
    ∀ n, i1 < n ∧ i2 < n ∧ n ≤ LENGTH sth.sorted_regs → PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs) := by
  intro sth i j sthout he n h
  obtain ⟨s, hs, hout⟩ := swap_regs_eq sth i j ⟨by omega, by omega⟩
  have heq : sthout = s := by rw [he] at hs; exact (Prod.mk.inj hs).2
  subst sthout
  subst s
  have hlen : ∀ (xs : List Nat) k a, LENGTH (LUPDATE a k xs) = LENGTH xs := by
    intro xs
    induction xs with
    | nil => intro k a; cases k <;> rfl
    | cons a xs ih => intro k b; cases k <;> simp [LUPDATE, LENGTH, ih]
  simp only
  rw [LUPDATE_TAKE n j _ _ ⟨h.2.1, by rw [hlen]; exact h.2.2⟩,
    LUPDATE_TAKE n i _ _ ⟨h.1, h.2.2⟩]
  have hi : EL i (TAKE n sth.sorted_regs) = EL i sth.sorted_regs := by
    have hb : i < sth.sorted_regs.length := by simpa [LENGTH] using Nat.lt_of_lt_of_le h.1 h.2.2
    have ht : i < (TAKE n sth.sorted_regs).length := by simp only [TAKE, List.length_take]; omega
    rw [Aux.EL_eq _ _ ht, Aux.EL_eq _ _ hb]
    simp [TAKE]
  have hj : EL j (TAKE n sth.sorted_regs) = EL j sth.sorted_regs := by
    have hb : j < sth.sorted_regs.length := by simpa [LENGTH] using Nat.lt_of_lt_of_le h.2.1 h.2.2
    have ht : j < (TAKE n sth.sorted_regs).length := by simp only [TAKE, List.length_take]; omega
    rw [Aux.EL_eq _ _ ht, Aux.EL_eq _ _ hb]
    simp [TAKE]
  rw [← hi, ← hj]
  apply swap_perm_lemma
  simpa [TAKE, LENGTH, List.length_take] using
    (show i < min n sth.sorted_regs.length ∧ j < min n sth.sorted_regs.length by
      simp [LENGTH] at h; omega)

/- HOL4: !l rpiv begrpiv r sth.
    (!i. l <= i /\ i < r ==> EL i sth.sorted_regs < LENGTH sth.int_beg) /\ l <= LENGTH sth.sorted_regs /\ r <= LENGTH sth.sorted_regs ==>
    ?mid sthout. partition_regs l rpiv begrpiv r sth = (M_success mid, sthout) /\
    sthout = sth with sorted_regs := sthout.sorted_regs /\ LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs /\
    (l <= r ==> l <= mid /\ mid <= r) /\
    (!n. l <= n /\ r <= n /\ n <= LENGTH sth.sorted_regs ==> PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs)) /\
    (!ind. ind < l \/ r <= ind ==> EL ind sthout.sorted_regs = EL ind sth.sorted_regs) /\
    (!ind. l <= ind /\ ind < mid ==> let reg = EL ind sthout.sorted_regs in ($< LEX $<=) (EL reg sth.int_beg, reg) (begrpiv, rpiv)) /\
    (!ind. mid <= ind /\ ind < r ==> let reg = EL ind sthout.sorted_regs in ($< LEX $<=) (begrpiv, rpiv) (EL reg sth.int_beg, reg)) -/
theorem partition_regs_correct : ∀ l rpiv begrpiv r (sth : linear_scan_hidden_state),
    (∀ i, l ≤ i ∧ i < r → EL i sth.sorted_regs < LENGTH sth.int_beg) ∧ l ≤ LENGTH sth.sorted_regs ∧ r ≤ LENGTH sth.sorted_regs →
    ∃ mid sthout, partition_regs l rpiv begrpiv r sth = (M_success mid, sthout) ∧
    sthout = {sth with sorted_regs := sthout.sorted_regs} ∧ LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs ∧
    (l ≤ r → l ≤ mid ∧ mid ≤ r) ∧
    (∀ n, l ≤ n ∧ r ≤ n ∧ n ≤ LENGTH sth.sorted_regs → PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs)) ∧
    (∀ ind, ind < l ∨ r ≤ ind → EL ind sthout.sorted_regs = EL ind sth.sorted_regs) ∧
    (∀ ind, l ≤ ind ∧ ind < mid → let reg := EL ind sthout.sorted_regs
      LEX (fun (a b : Int) => a < b) (fun (a b : Nat) => a ≤ b) (EL reg sth.int_beg, reg) (begrpiv, rpiv)) ∧
    (∀ ind, mid ≤ ind ∧ ind < r → let reg := EL ind sthout.sorted_regs
      LEX (fun (a b : Int) => a < b) (fun (a b : Nat) => a ≤ b) (begrpiv, rpiv) (EL reg sth.int_beg, reg)) := by
  intro l rpiv bp r sth h
  by_cases hrl : r ≤ l
  · refine ⟨l, sth, ?_, rfl, rfl, by omega, ?_, by intros; rfl, ?_, ?_⟩
    · simp [partition_regs, hrl, Pure.pure, st_ex_return]
    · intro n _; exact (Aux.PERM_iff _ _).mpr (List.Perm.refl _)
    · intro i hi; omega
    · intro i hi; omega
  · have hl : l < LENGTH sth.sorted_regs := by omega
    have hreg := h.1 l ⟨Nat.le_refl _, by omega⟩
    by_cases hp : EL (EL l sth.sorted_regs) sth.int_beg < bp ∨
        (EL (EL l sth.sorted_regs) sth.int_beg = bp ∧ EL l sth.sorted_regs ≤ rpiv)
    · obtain ⟨m, sout, he, hs, hlen, hm, hperm, hsame, hleft, hright⟩ :=
        partition_regs_correct (l + 1) rpiv bp r sth
          ⟨fun i hi => h.1 i ⟨by omega, hi.2⟩, by omega, h.2.2⟩
      refine ⟨m, sout, ?_, hs, hlen, ?_, ?_, ?_, ?_, hright⟩
      · rw [partition_regs]
        simpa only [if_neg hrl, Bind.bind, st_ex_bind, sorted_regs_sub_eqn, if_pos hl,
          int_beg_sub_eqn, if_pos hreg, if_pos hp] using he
      · intro _; have := hm (by omega); omega
      · intro n hn
        exact hperm n ⟨by omega, hn.2⟩
      · intro i hi
        apply hsame i
        omega
      · intro i hi
        by_cases hil : i = l
        · subst i
          rw [hsame l (Or.inl (by omega))]
          exact hp
        · exact hleft i ⟨by omega, hi.2⟩
    · have hj : r - 1 < LENGTH sth.sorted_regs := by omega
      obtain ⟨s, hswap, hs⟩ := swap_regs_eq sth l (r - 1) ⟨hl, hj⟩
      have hlen : LENGTH s.sorted_regs = LENGTH sth.sorted_regs := by
        rw [hs]
        simp [Aux.LUPDATE_eq, LENGTH]
      have hbeg : s.int_beg = sth.int_beg := by rw [hs]
      have hvals : ∀ i, EL i s.sorted_regs =
          if i = r - 1 then EL l sth.sorted_regs else if i = l then EL (r - 1) sth.sorted_regs else EL i sth.sorted_regs := by
        intro i
        rw [hs]
        exact Aux.M12PartI.swap_el _ _ _ _ hl hj
      have hb : ∀ i, l ≤ i ∧ i < r - 1 → EL i s.sorted_regs < LENGTH s.int_beg := by
        intro i hi
        rw [hbeg, hvals i, if_neg (by omega)]
        split
        · exact h.1 (r - 1) ⟨by omega, by omega⟩
        · exact h.1 i ⟨hi.1, by omega⟩
      obtain ⟨m, sout, he, hout, hlen', hm, hperm, hsame, hleft, hright⟩ :=
        partition_regs_correct l rpiv bp (r - 1) s
          ⟨hb, by rw [hlen]; exact h.2.1, by rw [hlen]; omega⟩
      refine ⟨m, sout, ?_, ?_, hlen'.trans hlen, ?_, ?_, ?_, ?_, ?_⟩
      · rw [partition_regs]
        simpa only [if_neg hrl, Bind.bind, st_ex_bind, sorted_regs_sub_eqn, if_pos hl,
          int_beg_sub_eqn, if_pos hreg, if_neg hp, hswap] using he
      · rw [hout, hs]
      · intro _; have := hm (by omega); omega
      · intro n hn
        have hp1 := (Aux.PERM_iff _ _).mp (swap_regs_perm sth l (r - 1) s hswap n ⟨by omega, by omega, hn.2.2⟩)
        have hp2 := (Aux.PERM_iff _ _).mp (hperm n ⟨hn.1, by omega, by rw [hlen]; exact hn.2.2⟩)
        exact (Aux.PERM_iff _ _).mpr (hp1.trans hp2)
      · intro i hi
        rw [hsame i (by omega), hvals i, if_neg (by omega), if_neg (by omega)]
      · intro i hi
        simpa only [hbeg] using hleft i hi
      · intro i hi
        by_cases hij : i < r - 1
        · simpa only [hbeg] using hright i ⟨hi.1, hij⟩
        · have heq : i = r - 1 := by omega
          subst i
          rw [hsame (r - 1) (Or.inr (Nat.le_refl _)), hvals, if_pos rfl]
          unfold LEX
          dsimp only
          rcases Int.lt_trichotomy bp (EL (EL l sth.sorted_regs) sth.int_beg) with hh | hh | hh
          · exact Or.inl hh
          · exact Or.inr ⟨hh, by omega⟩
          · exact False.elim (hp (Or.inl hh))
termination_by l rpiv bp r => r - l

/- HOL4: !P l1 l2. PERM l1 l2 ==> (EVERY P l1 <=> EVERY P l2) -/
theorem PERM_EVERY_EQ {α : Type} : ∀ (P : α → Prop) l1 l2, PERM l1 l2 → (EVERY P l1 ↔ EVERY P l2) := by
  intro P l1 l2 hp
  rw [Aux.PERM_iff] at hp
  induction hp with
  | nil => simp [HOL.EVERY]
  | cons a hp ih =>
    simp only [HOL.EVERY] at ⊢
    constructor
    · intro h
      exact ⟨h.1, ih.mp h.2⟩
    · intro h
      exact ⟨h.1, ih.mpr h.2⟩
  | swap a b l => simp [HOL.EVERY, and_left_comm, and_comm, and_assoc]
  | trans hp hq ihp ihq => exact ihp.trans ihq

/- HOL4: !(P : num -> bool) l1 l2 l r. l <= LENGTH l1 /\ r <= LENGTH l1 /\
    (!ind. ind < l \/ r <= ind ==> EL ind l2 = EL ind l1) /\
    (!ind. l <= ind /\ ind < r ==> P (EL ind l1)) /\ PERM l1 l2 ==> (!ind. l <= ind /\ ind < r ==> P (EL ind l2)) -/
theorem sort_regs_prop_lemma : ∀ (P : Nat → Prop) l1 l2 l r,
    l ≤ LENGTH l1 ∧ r ≤ LENGTH l1 ∧ (∀ ind, ind < l ∨ r ≤ ind → EL ind l2 = EL ind l1) ∧
    (∀ ind, l ≤ ind ∧ ind < r → P (EL ind l1)) ∧ PERM l1 l2 → ∀ ind, l ≤ ind ∧ ind < r → P (EL ind l2) := by
  intro P l1 l2 l r h
  exact Aux.M12PartI.interval_property P l1 l2 l r h.1 h.2.1 h.2.2.1
    h.2.2.2.1 ((Aux.PERM_iff _ _).mp h.2.2.2.2)

/- HOL4: !l r sth. (!i. l <= i /\ i < r ==> EL i sth.sorted_regs < LENGTH sth.int_beg) /\
    l <= LENGTH sth.sorted_regs /\ r <= LENGTH sth.sorted_regs ==>
    ?sthout. sort_regs l r sth = (M_success (), sthout) /\ sthout = sth with sorted_regs := sthout.sorted_regs /\
    LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs /\
    (!n. l <= n /\ r <= n /\ n <= LENGTH sth.sorted_regs ==> PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs)) /\
    (!ind. ind < l \/ r <= ind ==> EL ind sthout.sorted_regs = EL ind sth.sorted_regs) /\
    (!i1 i2. l <= i1 /\ i1 <= i2 /\ i2 < r ==> let reg1 = EL i1 sthout.sorted_regs in
      let reg2 = EL i2 sthout.sorted_regs in ($< LEX $<=) (EL reg1 sth.int_beg, reg1) (EL reg2 sth.int_beg, reg2)) -/
theorem sort_regs_correct : ∀ l r (sth : linear_scan_hidden_state),
    (∀ i, l ≤ i ∧ i < r → EL i sth.sorted_regs < LENGTH sth.int_beg) ∧ l ≤ LENGTH sth.sorted_regs ∧ r ≤ LENGTH sth.sorted_regs →
    ∃ sthout, sort_regs l r sth = (M_success (), sthout) ∧ sthout = {sth with sorted_regs := sthout.sorted_regs} ∧
    LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs ∧
    (∀ n, l ≤ n ∧ r ≤ n ∧ n ≤ LENGTH sth.sorted_regs → PERM (TAKE n sth.sorted_regs) (TAKE n sthout.sorted_regs)) ∧
    (∀ ind, ind < l ∨ r ≤ ind → EL ind sthout.sorted_regs = EL ind sth.sorted_regs) ∧
    (∀ i1 i2, l ≤ i1 ∧ i1 ≤ i2 ∧ i2 < r → let reg1 := EL i1 sthout.sorted_regs
      let reg2 := EL i2 sthout.sorted_regs
      LEX (fun (a b : Int) => a < b) (fun (a b : Nat) => a ≤ b) (EL reg1 sth.int_beg, reg1) (EL reg2 sth.int_beg, reg2)) := by
  intro l r sth h
  by_cases hr : r ≤ l + 1
  · refine ⟨sth, ?_, rfl, rfl, ?_, by intros; rfl, ?_⟩
    · rw [sort_regs]; simp [hr, Pure.pure, st_ex_return]
    · intro n _; exact (Aux.PERM_iff _ _).mpr (List.Perm.refl _)
    · intro i j hij
      have he : i = j := by omega
      subst j
      exact Or.inr ⟨rfl, Nat.le_refl _⟩
  · have hl : l < LENGTH sth.sorted_regs := by omega
    have hb := h.1 l ⟨Nat.le_refl _, by omega⟩
    let piv := EL l sth.sorted_regs
    obtain ⟨m, s1, he1, hs1, hn1, hm1, hp1, hc1, hleft1, hright1⟩ :=
      partition_regs_correct (l + 1) piv (EL piv sth.int_beg) r sth
        ⟨fun i hi => h.1 i ⟨by omega, hi.2⟩, by omega, h.2.2⟩
    have hm := hm1 (by omega)
    have hj : m - 1 < LENGTH s1.sorted_regs := by rw [hn1]; omega
    obtain ⟨s2, he2, hs2⟩ := swap_regs_eq s1 l (m - 1) ⟨by rw [hn1]; exact hl, hj⟩
    have hn2 : LENGTH s2.sorted_regs = LENGTH s1.sorted_regs := by rw [hs2]; simp [Aux.LUPDATE_eq, LENGTH]
    have hb1 : s1.int_beg = sth.int_beg := by rw [hs1]
    have hb2 : s2.int_beg = sth.int_beg := by rw [hs2, hb1]
    have hv : ∀ i, EL i s2.sorted_regs = if i = m - 1 then EL l s1.sorted_regs
        else if i = l then EL (m - 1) s1.sorted_regs else EL i s1.sorted_regs := by
      intro i; rw [hs2]; exact Aux.M12PartI.swap_el _ _ _ _ (by rw [hn1]; exact hl) hj
    have hcp : EL l s1.sorted_regs = piv := hc1 l (Or.inl (by omega))
    have hcp2 : EL (m - 1) s2.sorted_regs = piv := by rw [hv, if_pos rfl, hcp]
    have hc2 : ∀ i, i < l ∨ r ≤ i → EL i s2.sorted_regs = EL i sth.sorted_regs := by
      intro i hi
      rw [hv, if_neg (by omega), if_neg (by omega), hc1 i (by omega)]
    have hp2 : ∀ n, l ≤ n ∧ r ≤ n ∧ n ≤ LENGTH sth.sorted_regs →
        PERM (TAKE n sth.sorted_regs) (TAKE n s2.sorted_regs) := by
      intro n hn
      exact (Aux.PERM_iff _ _).mpr (((Aux.PERM_iff _ _).mp (hp1 n ⟨by omega, hn.2⟩)).trans
        ((Aux.PERM_iff _ _).mp (swap_regs_perm s1 l (m - 1) s2 he2 n ⟨by omega, by omega, by rw [hn1]; exact hn.2.2⟩)))
    have hp2full : PERM sth.sorted_regs s2.sorted_regs := by
      have hh := hp2 (LENGTH sth.sorted_regs) ⟨h.2.1, h.2.2, Nat.le_refl _⟩
      simp only [TAKE, List.take_length] at hh
      simpa only [TAKE, ← hn1, ← hn2, List.take_length] using hh
    have hbound2 := sort_regs_prop_lemma (fun x => x < LENGTH sth.int_beg) sth.sorted_regs s2.sorted_regs l r
      ⟨h.2.1, h.2.2, hc2, h.1, hp2full⟩
    have hleft2 : ∀ i, l ≤ i ∧ i < m - 1 → intbeg_less sth.int_beg (EL i s2.sorted_regs) piv := by
      intro i hi
      rw [hv, if_neg (by omega)]
      by_cases hil : i = l
      · rw [if_pos hil]
        exact hleft1 (m - 1) ⟨by omega, by omega⟩
      · rw [if_neg hil]
        exact hleft1 i ⟨by omega, by omega⟩
    have hright2 : ∀ i, m ≤ i ∧ i < r → intbeg_less sth.int_beg piv (EL i s2.sorted_regs) := by
      intro i hi
      rw [hv, if_neg (by omega), if_neg (by omega)]
      exact hright1 i hi
    obtain ⟨s3, he3, hs3, hn3, hp3, hc3, hsort3⟩ := sort_regs_correct l (m - 1) s2
      ⟨fun i hi => by rw [hb2]; exact hbound2 i ⟨hi.1, by omega⟩,
        by rw [hn2, hn1]; exact h.2.1, by rw [hn2, hn1]; omega⟩
    have hb3 : s3.int_beg = sth.int_beg := by rw [hs3, hb2]
    have hp3full : PERM s2.sorted_regs s3.sorted_regs := by
      have hh := hp3 (LENGTH s2.sorted_regs) ⟨by rw [hn2, hn1]; exact h.2.1, by rw [hn2, hn1]; omega, Nat.le_refl _⟩
      simp only [TAKE, List.take_length] at hh
      simpa only [TAKE, ← hn3, List.take_length] using hh
    have hleft3 := sort_regs_prop_lemma (fun x => intbeg_less sth.int_beg x piv) s2.sorted_regs s3.sorted_regs l (m - 1)
      ⟨by rw [hn2, hn1]; exact h.2.1, by rw [hn2, hn1]; omega, hc3, hleft2, hp3full⟩
    have hright3 : ∀ i, m ≤ i ∧ i < r → intbeg_less sth.int_beg piv (EL i s3.sorted_regs) := by
      intro i hi; rw [hc3 i (Or.inr (by omega))]; exact hright2 i hi
    obtain ⟨s4, he4, hs4, hn4, hp4, hc4, hsort4⟩ := sort_regs_correct m r s3
      ⟨fun i hi => by rw [hb3, hc3 i (Or.inr (by omega))]; exact hbound2 i ⟨by omega, hi.2⟩,
        by rw [hn3, hn2, hn1]; omega, by rw [hn3, hn2, hn1]; exact h.2.2⟩
    have hp4full : PERM s3.sorted_regs s4.sorted_regs := by
      have hh := hp4 (LENGTH s3.sorted_regs) ⟨by rw [hn3, hn2, hn1]; omega,
        by rw [hn3, hn2, hn1]; exact h.2.2, Nat.le_refl _⟩
      simp only [TAKE, List.take_length] at hh
      simpa only [TAKE, ← hn4, List.take_length] using hh
    have hright4 := sort_regs_prop_lemma (fun x => intbeg_less sth.int_beg piv x) s3.sorted_regs s4.sorted_regs m r
      ⟨by rw [hn3, hn2, hn1]; omega, by rw [hn3, hn2, hn1]; exact h.2.2, hc4, hright3, hp4full⟩
    have hcp4 : EL (m - 1) s4.sorted_regs = piv := by
      rw [hc4 _ (Or.inl (by omega)), hc3 _ (Or.inr (Nat.le_refl _)), hcp2]
    have hleft4 : ∀ i, l ≤ i ∧ i < m - 1 → intbeg_less sth.int_beg (EL i s4.sorted_regs) piv := by
      intro i hi; rw [hc4 i (Or.inl (by omega))]; exact hleft3 i hi
    refine ⟨s4, ?_, ?_, hn4.trans (hn3.trans (hn2.trans hn1)), ?_, ?_, ?_⟩
    · rw [sort_regs]
      simp only [if_neg hr, Bind.bind, st_ex_bind, sorted_regs_sub_eqn, if_pos hl,
        int_beg_sub_eqn, if_pos hb, piv, he1, he2, if_neg (show ¬ (m ≤ l ∨ r < m) by omega), he3, he4]
    · rw [hs4, hs3, hs2, hs1]
    · intro n hn
      exact (Aux.PERM_iff _ _).mpr (((Aux.PERM_iff _ _).mp (hp2 n hn)).trans
        (((Aux.PERM_iff _ _).mp (hp3 n ⟨hn.1, by omega, by rw [hn2, hn1]; exact hn.2.2⟩)).trans
        ((Aux.PERM_iff _ _).mp (hp4 n ⟨by omega, hn.2.1, by rw [hn3, hn2, hn1]; exact hn.2.2⟩))))
    · intro i hi
      rw [hc4 i (by omega), hc3 i (by omega), hc2 i hi]
    · intro i j hij
      change intbeg_less sth.int_beg (EL i s4.sorted_regs) (EL j s4.sorted_regs)
      by_cases hjl : j < m - 1
      · rw [hc4 i (Or.inl (by omega)), hc4 j (Or.inl (by omega))]
        simpa only [hb2] using hsort3 i j ⟨hij.1, hij.2.1, hjl⟩
      · by_cases hir : m ≤ i
        · simpa only [hb3] using hsort4 i j ⟨hir, hij.2⟩
        · have hile : intbeg_less sth.int_beg (EL i s4.sorted_regs) piv := by
            by_cases hil : i < m - 1
            · exact hleft4 i ⟨hij.1, hil⟩
            · have heq : i = m - 1 := by omega
              rw [heq, hcp4]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
          have hjge : intbeg_less sth.int_beg piv (EL j s4.sorted_regs) := by
            by_cases hjr : m ≤ j
            · exact hright4 j ⟨hjr, hij.2.2⟩
            · have heq : j = m - 1 := by omega
              rw [heq, hcp4]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
          exact intbeg_less_transitive _ _ _ _ hile hjge
termination_by l r => r - l

/- HOL4: !sth i1 i2. i1 < LENGTH sth.sorted_moves /\ i2 < LENGTH sth.sorted_moves ==>
    ?sthout. swap_moves i1 i2 sth = (M_success (), sthout) /\
    sthout = sth with sorted_moves := LUPDATE (EL i1 sth.sorted_moves) i2 (LUPDATE (EL i2 sth.sorted_moves) i1 sth.sorted_moves) -/
theorem swap_moves_eq : ∀ (sth : linear_scan_hidden_state) i1 i2,
    i1 < LENGTH sth.sorted_moves ∧ i2 < LENGTH sth.sorted_moves →
    ∃ sthout, swap_moves i1 i2 sth = (M_success (), sthout) ∧
    sthout = {sth with sorted_moves := LUPDATE (EL i1 sth.sorted_moves) i2 (LUPDATE (EL i2 sth.sorted_moves) i1 sth.sorted_moves)} := by
  intro sth i1 i2 h
  refine ⟨{sth with sorted_moves := LUPDATE (EL i1 sth.sorted_moves) i2 (LUPDATE (EL i2 sth.sorted_moves) i1 sth.sorted_moves)}, ?_, rfl⟩
  have hlen : ∀ (e : Nat × Nat × Nat) (n : Nat) (xs : List (Nat × Nat × Nat)), LENGTH (LUPDATE e n xs) = LENGTH xs := by
    intro e n xs
    induction xs generalizing n <;> cases n <;> simp [LUPDATE, *]
  simp [swap_moves, Bind.bind, st_ex_bind, sorted_moves_sub_eqn,
    update_sorted_moves_eqn, h.1, h.2] <;>
    (have hlen : LENGTH (LUPDATE (EL i2 sth.sorted_moves) i1 sth.sorted_moves) = LENGTH sth.sorted_moves := by
        exact hlen _ _ _
     rw [hlen]
     exact h.2)

/- HOL4: !sth i1 i2. i1 < LENGTH sth.sorted_moves /\ i2 < LENGTH sth.sorted_moves ==>
    ?sthout. swap_moves i1 i2 sth = (M_success (), sthout) /\ sthout = sth with sorted_moves := sthout.sorted_moves /\
    LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves /\
    (!n. i1 < n /\ i2 < n /\ n <= LENGTH sth.sorted_moves ==> PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves)) -/
theorem swap_moves_correct : ∀ (sth : linear_scan_hidden_state) i1 i2,
    i1 < LENGTH sth.sorted_moves ∧ i2 < LENGTH sth.sorted_moves →
    ∃ sthout, swap_moves i1 i2 sth = (M_success (), sthout) ∧ sthout = {sth with sorted_moves := sthout.sorted_moves} ∧
    LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves ∧
    ∀ n, i1 < n ∧ i2 < n ∧ n ≤ LENGTH sth.sorted_moves → PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves) := by
  intro sth i j h
  obtain ⟨s, hs, hout⟩ := swap_moves_eq sth i j h
  subst s
  have hlen : ∀ (xs : List (Nat × Nat × Nat)) k a, LENGTH (LUPDATE a k xs) = LENGTH xs := by
    intro xs
    induction xs with
    | nil => intro k a; cases k <;> rfl
    | cons a xs ih => intro k b; cases k <;> simp [LUPDATE, LENGTH, ih]
  refine ⟨_, hs, rfl, by simp [hlen], ?_⟩
  intro n hn
  simp only
  rw [LUPDATE_TAKE n j _ _ ⟨hn.2.1, by rw [hlen]; exact hn.2.2⟩,
    LUPDATE_TAKE n i _ _ ⟨hn.1, hn.2.2⟩]
  have ht : ∀ k, k < n → EL k (TAKE n sth.sorted_moves) = EL k sth.sorted_moves := by
    intro k hk
    have hb : k < sth.sorted_moves.length := by simpa [LENGTH] using Nat.lt_of_lt_of_le hk hn.2.2
    have ht : k < (TAKE n sth.sorted_moves).length := by simp only [TAKE, List.length_take]; omega
    rw [Aux.EL_eq _ _ ht, Aux.EL_eq _ _ hb]
    simp [TAKE]
  rw [← ht i hn.1, ← ht j hn.2.1]
  apply swap_perm_lemma
  simp [TAKE, LENGTH] at hn ⊢
  omega

/- HOL4: !l ppiv r sth. l <= LENGTH sth.sorted_moves /\ r <= LENGTH sth.sorted_moves ==>
    ?mid sthout. partition_moves l ppiv r sth = (M_success mid, sthout) /\ (l <= r ==> l <= mid /\ mid <= r) /\
    sthout = sth with sorted_moves := sthout.sorted_moves /\ LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves /\
    (!n. l <= n /\ r <= n /\ n <= LENGTH sth.sorted_moves ==> PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves)) -/
theorem partition_moves_correct : ∀ l ppiv r (sth : linear_scan_hidden_state),
    l ≤ LENGTH sth.sorted_moves ∧ r ≤ LENGTH sth.sorted_moves →
    ∃ mid sthout, partition_moves l ppiv r sth = (M_success mid, sthout) ∧ (l ≤ r → l ≤ mid ∧ mid ≤ r) ∧
    sthout = {sth with sorted_moves := sthout.sorted_moves} ∧ LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves ∧
    ∀ n, l ≤ n ∧ r ≤ n ∧ n ≤ LENGTH sth.sorted_moves → PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves) := by
  intro l ppiv r sth h
  by_cases hr : r ≤ l
  · refine ⟨l, sth, ?_, by omega, rfl, rfl, ?_⟩
    · simp [partition_moves, hr, Pure.pure, st_ex_return]
    · intro n hn
      exact (Aux.PERM_iff _ _).mpr (List.Perm.refl _)
  · have hl : l < LENGTH sth.sorted_moves := by omega
    by_cases hp : (EL l sth.sorted_moves).1 < ppiv
    · obtain ⟨mid, sout, he, hm, hs, hlen, hperm⟩ :=
        partition_moves_correct (l + 1) ppiv r sth ⟨by omega, h.2⟩
      refine ⟨mid, sout, ?_, ?_, hs, hlen, ?_⟩
      · rw [partition_moves]
        simpa only [if_neg hr, Bind.bind, st_ex_bind, sorted_moves_sub_eqn, if_pos hl, if_pos hp] using he
      · intro hle
        have hh := hm (by omega)
        omega
      · intro n hn
        exact hperm n ⟨by omega, hn.2⟩
    · have hj : r - 1 < LENGTH sth.sorted_moves := by omega
      obtain ⟨s, hswap, hs, hlen, hperm⟩ := swap_moves_correct sth l (r - 1) ⟨hl, hj⟩
      obtain ⟨mid, sout, he, hm, hout, hlen', hperm'⟩ :=
        partition_moves_correct l ppiv (r - 1) s ⟨by rw [hlen]; exact h.1, by rw [hlen]; omega⟩
      refine ⟨mid, sout, ?_, ?_, ?_, hlen'.trans hlen, ?_⟩
      · rw [partition_moves]
        simpa only [if_neg hr, Bind.bind, st_ex_bind, sorted_moves_sub_eqn, if_pos hl, if_neg hp, hswap] using he
      · intro hle
        have hh := hm (by omega)
        omega
      · rw [hout, hs]
      · intro n hn
        have h1 := (Aux.PERM_iff _ _).mp (hperm n ⟨by omega, by omega, hn.2.2⟩)
        have h2 := (Aux.PERM_iff _ _).mp (hperm' n ⟨hn.1, by omega, by rw [hlen]; exact hn.2.2⟩)
        exact (Aux.PERM_iff _ _).mpr (h1.trans h2)
termination_by l ppiv r => r - l

/- HOL4: !l r sth. l <= LENGTH sth.sorted_moves /\ r <= LENGTH sth.sorted_moves ==>
    ?sthout. sort_moves l r sth = (M_success (), sthout) /\ sthout = sth with sorted_moves := sthout.sorted_moves /\
    LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves /\
    (!n. l <= n /\ r <= n /\ n <= LENGTH sth.sorted_moves ==> PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves)) -/
theorem sort_moves_correct : ∀ l r (sth : linear_scan_hidden_state), l ≤ LENGTH sth.sorted_moves ∧ r ≤ LENGTH sth.sorted_moves →
    ∃ sthout, sort_moves l r sth = (M_success (), sthout) ∧ sthout = {sth with sorted_moves := sthout.sorted_moves} ∧
    LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves ∧
    ∀ n, l ≤ n ∧ r ≤ n ∧ n ≤ LENGTH sth.sorted_moves → PERM (TAKE n sth.sorted_moves) (TAKE n sthout.sorted_moves) := by
  intro l r sth h
  by_cases hr : r ≤ l + 1
  · refine ⟨sth, ?_, rfl, rfl, ?_⟩
    · rw [linear_scan.sort_moves]
      simp [hr, Pure.pure, st_ex_return]
    · intro n hn; exact (Aux.PERM_iff _ _).mpr (List.Perm.refl _)
  · have hl : l < LENGTH sth.sorted_moves := by omega
    obtain ⟨m, s1, he1, hm, hs1, hn1, hp1⟩ :=
      partition_moves_correct (l + 1) (EL l sth.sorted_moves).1 r sth ⟨by omega, h.2⟩
    have hmm := hm (by omega)
    have hj : m - 1 < LENGTH s1.sorted_moves := by rw [hn1]; omega
    obtain ⟨s2, he2, hs2, hn2, hp2⟩ := swap_moves_correct s1 l (m - 1) ⟨by rw [hn1]; exact hl, hj⟩
    have hbad : ¬ (m ≤ l ∨ r < m) := by omega
    obtain ⟨s3, he3, hs3, hn3, hp3⟩ := sort_moves_correct l (m - 1) s2
      ⟨by rw [hn2, hn1]; exact h.1, by rw [hn2, hn1]; omega⟩
    obtain ⟨s4, he4, hs4, hn4, hp4⟩ := sort_moves_correct m r s3
      ⟨by rw [hn3, hn2, hn1]; omega, by rw [hn3, hn2, hn1]; exact h.2⟩
    refine ⟨s4, ?_, ?_, hn4.trans (hn3.trans (hn2.trans hn1)), ?_⟩
    · rw [linear_scan.sort_moves]
      simp only [if_neg hr, Bind.bind, Pure.pure, st_ex_bind, st_ex_return,
        sorted_moves_sub_eqn, if_pos hl, he1, he2, if_neg hbad, he3, he4]
    · rw [hs4, hs3, hs2, hs1]
    · intro n hn
      have hh1 := (Aux.PERM_iff _ _).mp (hp1 n ⟨by omega, hn.2⟩)
      have hh2 := (Aux.PERM_iff _ _).mp (hp2 n ⟨by omega, by omega, by rw [hn1]; exact hn.2.2⟩)
      have hh3 := (Aux.PERM_iff _ _).mp (hp3 n ⟨hn.1, by omega, by rw [hn2, hn1]; exact hn.2.2⟩)
      have hh4 := (Aux.PERM_iff _ _).mp (hp4 n ⟨by omega, hn.2.1, by rw [hn3, hn2, hn1]; exact hn.2.2⟩)
      exact (Aux.PERM_iff _ _).mpr (hh1.trans (hh2.trans (hh3.trans hh4)))
termination_by l r => r - l

/- HOL4: !f (l:num list). ?(x:int). EVERY (\y. x <= f y) l -/
theorem list_minimum : ∀ (f : Nat → Int) (l : List Nat), ∃ (x : Int), EVERY (fun y => x ≤ f y) l := by
  intro f l
  have mono : ∀ a b (xs : List Nat), a ≤ b → EVERY (fun y => b ≤ f y) xs →
      EVERY (fun y => a ≤ f y) xs := by
    intro a b xs hab
    induction xs with
    | nil => simp [EVERY]
    | cons z zs ih =>
      intro h
      simp only [EVERY] at h ⊢
      exact ⟨Int.le_trans hab h.1, ih h.2⟩
  induction l with
  | nil => exact ⟨0, trivial⟩
  | cons y ys ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨min (f y) x, ?_⟩
    simp only [EVERY]
    exact ⟨Int.min_le_left _ _, mono _ _ ys (Int.min_le_right _ _) hx⟩

/- HOL4: !sth reglist forced k st. LENGTH sth.int_beg = LENGTH sth.colors /\ LENGTH sth.int_end = LENGTH sth.colors ==>
    ?pos. good_linear_scan_state (linear_reg_alloc_pass1_initial_state k) sth [] pos forced 0 /\
    EVERY (\r. pos <= EL r sth.int_beg) reglist -/
theorem linear_reg_alloc_pass1_initial_state_invariants {α : Type} : ∀ (sth : linear_scan_hidden_state) reglist forced k (_st : α),
    LENGTH sth.int_beg = LENGTH sth.colors ∧ LENGTH sth.int_end = LENGTH sth.colors →
    ∃ pos, good_linear_scan_state (linear_reg_alloc_pass1_initial_state k) sth [] pos forced 0 ∧ EVERY (fun r => pos ≤ EL r sth.int_beg) reglist := by
  intro sth reglist forced k _st h
  obtain ⟨pos, hp⟩ := list_minimum (fun r => EL r sth.int_beg) reglist
  refine ⟨pos, ?_, hp⟩
  simp [good_linear_scan_state, linear_reg_alloc_pass1_initial_state,
    h.1, h.2, Aux.EVERY_iff, MEM, MAP, FILTER, ALL_DISTINCT, SORTED,
    sptree.domain, HOL.EMPTY] <;> rfl

/- HOL4: !sth reglist forced k nreg st. LENGTH sth.int_beg = LENGTH sth.colors /\ LENGTH sth.int_end = LENGTH sth.colors ==>
    ?pos. good_linear_scan_state (linear_reg_alloc_pass2_initial_state k nreg) sth [] pos forced k /\
    EVERY (\r. pos <= EL r sth.int_beg) reglist -/
theorem linear_reg_alloc_pass2_initial_state_invariants {α : Type} : ∀ (sth : linear_scan_hidden_state) reglist forced k nreg (_st : α),
    LENGTH sth.int_beg = LENGTH sth.colors ∧ LENGTH sth.int_end = LENGTH sth.colors →
    ∃ pos, good_linear_scan_state (linear_reg_alloc_pass2_initial_state k nreg) sth [] pos forced k ∧ EVERY (fun r => pos ≤ EL r sth.int_beg) reglist := by
  intro sth reglist forced k nreg _st h
  obtain ⟨pos, hp⟩ := list_minimum (fun r => EL r sth.int_beg) reglist
  refine ⟨pos, ?_, hp⟩
  simp [good_linear_scan_state, linear_reg_alloc_pass2_initial_state,
    h.1, h.2, Aux.EVERY_iff, MEM, MAP, FILTER, ALL_DISTINCT, SORTED,
    sptree.domain, HOL.EMPTY] <;> rfl

/- HOL4: !reglist sth k. EVERY (\r. r < LENGTH sth.colors) reglist ==>
    st_ex_FILTER_good (\r. do col <- colors_sub r; return (is_stack_var r \/ k <= col); od) reglist sth =
    (M_success (FILTER (\r. is_stack_var r \/ k <= EL r sth.colors) reglist), sth) -/
theorem st_ex_FILTER_good_stack : ∀ reglist (sth : linear_scan_hidden_state) k,
    EVERY (fun r => r < LENGTH sth.colors) reglist →
    st_ex_FILTER_good (fun r => st_ex_bind (colors_sub r) (fun col => st_ex_return (is_stack_var r ∨ k ≤ col))) reglist sth =
    (M_success (FILTER (fun r => is_stack_var r ∨ k ≤ EL r sth.colors) reglist), sth) := by
  intro reglist sth k
  induction reglist with
  | nil => intro h; rfl
  | cons r rs ih =>
    intro h
    by_cases hp : is_stack_var r ∨ k ≤ EL r sth.colors <;>
      simp [st_ex_FILTER_good, st_ex_bind, st_ex_return, colors_sub_eqn,
        h.1, ih h.2, FILTER, hp]

/- HOL4: !r l. lookup r (fromAList (MAP (\r. (r,())) l)) <> NONE <=> MEM r l -/
theorem lookup_fromAList_MAP_not_NONE : ∀ r l,
    sptree.lookup r (sptree.fromAList (MAP (fun r => (r, ())) l)) ≠ none ↔ MEM r l := by
  intro r l
  induction l with
  | nil => simp [MAP, sptree.fromAList, sptree.lookup, MEM]
  | cons a l ih =>
    simp only [MAP, List.map_cons, sptree.fromAList, Aux.lookup_insert]
    by_cases h : r = a <;> simp [h, ih, MEM]

/- HOL4: !P l. PERM l ((FILTER (\x. P x) l) ++ (FILTER (\x. ~P x) l)) -/
theorem PERM_PARTITION {α : Type} : ∀ (P : α → Prop) l, PERM l (FILTER P l ++ FILTER (fun x => ¬ P x) l) := by
  intro P l
  rw [Aux.PERM_iff]
  induction l with
  | nil => simp [HOL.FILTER]
  | cons a l ih =>
    by_cases h : P a
    · rw [show FILTER P (a::l) = a :: FILTER P l by simp [HOL.FILTER,h],
          show FILTER (fun x => ¬ P x) (a::l) = FILTER (fun x => ¬ P x) l by simp [HOL.FILTER,h]]
      exact List.Perm.cons a ih
    · rw [show FILTER P (a::l) = FILTER P l by simp [HOL.FILTER,h],
          show FILTER (fun x => ¬ P x) (a::l) = a :: FILTER (fun x => ¬ P x) l by simp [HOL.FILTER,h]]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm

/- HOL4: EVERY (\r1,r2. MEM r1 l /\ MEM r2 l) forced /\
    (!r. forbidden_is_from_forced forced int_beg r (the [] (lookup r forced_adj))) ==>
    (!r. forbidden_is_from_forced_sublist l forced int_beg r (the [] (lookup r forced_adj))) -/
theorem forbidden_is_from_forced_take_sublist (l : List Nat) (forced : List (Nat × Nat)) (int_beg : List Int) (forced_adj : spt (List Nat)) :
    EVERY (fun p => MEM p.1 l ∧ MEM p.2 l) forced ∧
    (∀ r, forbidden_is_from_forced forced int_beg r ((sptree.lookup r forced_adj).getD [])) →
    ∀ r, forbidden_is_from_forced_sublist l forced int_beg r ((sptree.lookup r forced_adj).getD []) := by
  rintro ⟨hf, ha⟩ r r2
  have hi := ha r r2
  constructor
  · intro h
    refine ⟨hi.mp h, ?_⟩
    rcases h.2.1 with hm | hm
    · exact ((Aux.EVERY_iff _ _).mp hf (r2, r) hm).2
    · exact ((Aux.EVERY_iff _ _).mp hf (r, r2) hm).1
  · intro h
    exact hi.mpr h.1

/- HOL4: !st sth l pos forced mincol. good_linear_scan_state st sth (REVERSE l) pos forced mincol <=>
    good_linear_scan_state st sth l pos forced mincol -/
theorem good_linear_scan_state_REVERSE : ∀ st sth l pos forced mincol,
    good_linear_scan_state st sth (REVERSE l) pos forced mincol ↔ good_linear_scan_state st sth l pos forced mincol := by
  intros
  have hr : ∀ xs : List Nat, xs.reverse.Nodup ↔ xs.Nodup := fun xs =>
    (List.reverse_perm xs).nodup_iff
  simp [good_linear_scan_state, Aux.EVERY_iff, MEM, MAP, REVERSE,
    Aux.FILTER_eq, Aux.ALL_DISTINCT_iff, List.filter_reverse, List.map_reverse,
    hr]

/- HOL4: !l st sth. phystack_on_stack (REVERSE l) st sth <=> phystack_on_stack l st sth -/
theorem phystack_on_stack_REVERSE : ∀ l st sth, phystack_on_stack (REVERSE l) st sth ↔ phystack_on_stack l st sth := by
  intro l st sth
  simp [phystack_on_stack, HOL.MEM]

/- HOL4: !P l. FILTER (\x. P x /\ MEM x l) l = FILTER (\x. P x) l -/
theorem FILTER_remove_MEM_l {α : Type} : ∀ (P : α → Prop) l, FILTER (fun x => P x ∧ MEM x l) l = FILTER P l := by
  intro P l
  rw [Aux.FILTER_eq, Aux.FILTER_eq]
  apply List.filter_congr
  intro x hx
  simp [HOL.MEM, hx]

/- HOL4: !k r. k <= r DIV 2 <=> 2*k <= r -/
theorem le_div_2 : ∀ (k r : Nat), k ≤ r / 2 ↔ 2 * k ≤ r := by
  intro k r
  omega

/- HOL4: !k r. r DIV 2 < k <=> r < 2*k -/
theorem lt_div_2 : ∀ (k r : Nat), r / 2 < k ↔ r < 2 * k := by
  intro k r
  omega

/- HOL4: !l n sth. n + LENGTH l <= LENGTH sth.sorted_regs ==>
    ?sthout. (M_success (), sthout) = list_to_sorted_regs l n sth /\ LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs /\
    sthout = sth with sorted_regs := sthout.sorted_regs /\ TAKE n sthout.sorted_regs = TAKE n sth.sorted_regs /\
    TAKE (LENGTH l) (DROP n sthout.sorted_regs) = l -/
theorem list_to_sorted_regs_correct : ∀ l n (sth : linear_scan_hidden_state), n + LENGTH l ≤ LENGTH sth.sorted_regs →
    ∃ sthout, (M_success (), sthout) = list_to_sorted_regs l n sth ∧ LENGTH sthout.sorted_regs = LENGTH sth.sorted_regs ∧
    sthout = {sth with sorted_regs := sthout.sorted_regs} ∧ TAKE n sthout.sorted_regs = TAKE n sth.sorted_regs ∧
    TAKE (LENGTH l) (DROP n sthout.sorted_regs) = l := by
  have he : ∀ l n (sth : linear_scan_hidden_state), n + LENGTH l ≤ LENGTH sth.sorted_regs →
      list_to_sorted_regs l n sth = (M_success (),
        {sth with sorted_regs := Aux.M12PartI.overwrite l n sth.sorted_regs}) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a as ih =>
      intro n sth h
      have hn : n < LENGTH sth.sorted_regs := by simp [LENGTH] at h ⊢; omega
      have ht : n + 1 + LENGTH as ≤ LENGTH (LUPDATE a n sth.sorted_regs) := by
        simp [Aux.LUPDATE_eq, LENGTH] at h ⊢
        omega
      have hh := ih (n + 1) {sth with sorted_regs := LUPDATE a n sth.sorted_regs} ht
      simpa [list_to_sorted_regs, Bind.bind, st_ex_bind, update_sorted_regs_eqn,
        hn, Aux.M12PartI.overwrite] using hh
  intro l n sth h
  obtain ⟨hp, hs⟩ := Aux.M12PartI.overwrite_properties l n sth.sorted_regs h
  exact ⟨_, (he l n sth h).symm, Aux.M12PartI.overwrite_length l n sth.sorted_regs, rfl, hp, hs⟩

/- HOL4: !n last sth. last <= LENGTH sth.sorted_regs ==>
    sorted_regs_to_list n last sth = (M_success (TAKE (last-n) (DROP n sth.sorted_regs)), sth) -/
theorem sorted_regs_to_list_correct : ∀ n last (sth : linear_scan_hidden_state), last ≤ LENGTH sth.sorted_regs →
    sorted_regs_to_list n last sth = (M_success (TAKE (last - n) (DROP n sth.sorted_regs)), sth) := by
  intro n last sth h
  by_cases hn : last ≤ n
  · simp [sorted_regs_to_list, hn, Nat.sub_eq_zero_of_le hn, TAKE, Pure.pure, st_ex_return]
  · have hb : n < LENGTH sth.sorted_regs := by omega
    have hd : ∀ n (xs : List Nat), n < LENGTH xs → DROP n xs = EL n xs :: DROP (n + 1) xs := by
      intro n
      induction n with
      | zero => intro xs hx; cases xs <;> simp_all [LENGTH, DROP, EL, HD]
      | succ n ih =>
        intro xs hx
        cases xs with
        | nil => simp at hx
        | cons x xs => simpa [DROP, EL, TL] using ih xs (by simpa [LENGTH] using hx)
    have hm : last - n = (last - (n + 1)) + 1 := by omega
    rw [sorted_regs_to_list]
    simp [hn, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, sorted_regs_sub_eqn,
      hb, sorted_regs_to_list_correct (n + 1) last sth h]
    simp only [DROP] at hd
    rw [hd n sth.sorted_regs hb, hm]
    rfl
termination_by n last => last - n

/- HOL4: !l n sth. n + LENGTH l <= LENGTH sth.sorted_moves ==>
    ?sthout. (M_success (), sthout) = list_to_sorted_moves l n sth /\ LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves /\
    sthout = sth with sorted_moves := sthout.sorted_moves /\ TAKE n sthout.sorted_moves = TAKE n sth.sorted_moves /\
    TAKE (LENGTH l) (DROP n sthout.sorted_moves) = l -/
theorem list_to_sorted_moves_correct : ∀ l n (sth : linear_scan_hidden_state), n + LENGTH l ≤ LENGTH sth.sorted_moves →
    ∃ sthout, (M_success (), sthout) = list_to_sorted_moves l n sth ∧ LENGTH sthout.sorted_moves = LENGTH sth.sorted_moves ∧
    sthout = {sth with sorted_moves := sthout.sorted_moves} ∧ TAKE n sthout.sorted_moves = TAKE n sth.sorted_moves ∧
    TAKE (LENGTH l) (DROP n sthout.sorted_moves) = l := by
  have he : ∀ l n (sth : linear_scan_hidden_state), n + LENGTH l ≤ LENGTH sth.sorted_moves →
      list_to_sorted_moves l n sth = (M_success (),
        {sth with sorted_moves := Aux.M12PartI.overwrite l n sth.sorted_moves}) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a as ih =>
      intro n sth h
      have hn : n < LENGTH sth.sorted_moves := by simp [LENGTH] at h ⊢; omega
      have ht : n + 1 + LENGTH as ≤ LENGTH (LUPDATE a n sth.sorted_moves) := by
        simp [Aux.LUPDATE_eq, LENGTH] at h ⊢
        omega
      have hh := ih (n + 1) {sth with sorted_moves := LUPDATE a n sth.sorted_moves} ht
      simpa [list_to_sorted_moves, Bind.bind, st_ex_bind, update_sorted_moves_eqn,
        hn, Aux.M12PartI.overwrite] using hh
  intro l n sth h
  obtain ⟨hp, hs⟩ := Aux.M12PartI.overwrite_properties l n sth.sorted_moves h
  exact ⟨_, (he l n sth h).symm, Aux.M12PartI.overwrite_length l n sth.sorted_moves, rfl, hp, hs⟩

/- HOL4: !n last sth. last <= LENGTH sth.sorted_moves ==>
    sorted_moves_to_list n last sth = (M_success (TAKE (last-n) (DROP n sth.sorted_moves)), sth) -/
theorem sorted_moves_to_list_correct : ∀ n last (sth : linear_scan_hidden_state), last ≤ LENGTH sth.sorted_moves →
    sorted_moves_to_list n last sth = (M_success (TAKE (last - n) (DROP n sth.sorted_moves)), sth) := by
  intro n last sth h
  by_cases hn : last ≤ n
  · simp [sorted_moves_to_list, hn, Nat.sub_eq_zero_of_le hn, TAKE, Pure.pure, st_ex_return]
  · have hb : n < LENGTH sth.sorted_moves := by omega
    have hd : ∀ n (xs : List (Nat × Nat × Nat)), n < LENGTH xs → DROP n xs = EL n xs :: DROP (n + 1) xs := by
      intro n
      induction n with
      | zero => intro xs hx; cases xs <;> simp_all [LENGTH, DROP, EL, HD]
      | succ n ih =>
        intro xs hx
        cases xs with
        | nil => simp at hx
        | cons x xs => simpa [DROP, EL, TL] using ih xs (by simpa [LENGTH] using hx)
    have hm : last - n = (last - (n + 1)) + 1 := by omega
    rw [sorted_moves_to_list]
    simp [hn, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, sorted_moves_sub_eqn,
      hb, sorted_moves_to_list_correct (n + 1) last sth h]
    simp only [DROP] at hd
    rw [hd n sth.sorted_moves hb, hm]
    rfl
termination_by n last => last - n

/- HOL4: !k forced moves reglist_unsorted sth.
    EVERY (\r1,r2. MEM r1 reglist_unsorted /\ MEM r2 reglist_unsorted) forced /\
    EVERY (\r1,r2. r1 < LENGTH sth.colors /\ r2 < LENGTH sth.colors) (MAP SND moves) /\
    EVERY (\r. r < LENGTH sth.colors) reglist_unsorted /\ EVERY (\r. EL r sth.int_beg <= EL r sth.int_end) reglist_unsorted /\
    ALL_DISTINCT reglist_unsorted /\ EVERY (\r. r < LENGTH sth.int_beg) reglist_unsorted /\
    LENGTH sth.colors = LENGTH sth.int_beg /\ LENGTH sth.int_end = LENGTH sth.int_beg /\
    LENGTH reglist_unsorted <= LENGTH sth.sorted_regs /\ LENGTH moves <= LENGTH sth.sorted_moves ==>
    ?sthout. linear_reg_alloc_intervals k forced moves reglist_unsorted sth = (M_success (), sthout) /\
    (!r1 r2. MEM r1 reglist_unsorted /\ MEM r2 reglist_unsorted /\
        interval_intersect (EL r1 sth.int_beg, EL r1 sth.int_end) (EL r2 sth.int_beg, EL r2 sth.int_end) /\
        EL r1 sthout.colors = EL r2 sthout.colors ==> r1 = r2) /\
    EVERY (\r. if is_phy_var r then EL r sthout.colors = r DIV 2 else if is_stack_var r then k <= EL r sthout.colors else T) reglist_unsorted /\
    EVERY (\r1,r2. EL r1 sthout.colors = EL r2 sthout.colors ==> r1 = r2) forced /\ LENGTH sthout.colors = LENGTH sth.colors -/
theorem linear_reg_alloc_intervals_correct : ∀ k forced moves reglist_unsorted (sth : linear_scan_hidden_state),
    EVERY (fun p => MEM p.1 reglist_unsorted ∧ MEM p.2 reglist_unsorted) forced ∧
    EVERY (fun p => p.1 < LENGTH sth.colors ∧ p.2 < LENGTH sth.colors) (MAP Prod.snd moves) ∧
    EVERY (fun r => r < LENGTH sth.colors) reglist_unsorted ∧ EVERY (fun r => EL r sth.int_beg ≤ EL r sth.int_end) reglist_unsorted ∧
    ALL_DISTINCT reglist_unsorted ∧ EVERY (fun r => r < LENGTH sth.int_beg) reglist_unsorted ∧
    LENGTH sth.colors = LENGTH sth.int_beg ∧ LENGTH sth.int_end = LENGTH sth.int_beg ∧
    LENGTH reglist_unsorted ≤ LENGTH sth.sorted_regs ∧ LENGTH moves ≤ LENGTH sth.sorted_moves →
    ∃ sthout, linear_reg_alloc_intervals k forced moves reglist_unsorted sth = (M_success (), sthout) ∧
    (∀ r1 r2, MEM r1 reglist_unsorted ∧ MEM r2 reglist_unsorted ∧
      interval_intersect (EL r1 sth.int_beg, EL r1 sth.int_end) (EL r2 sth.int_beg, EL r2 sth.int_end) ∧ EL r1 sthout.colors = EL r2 sthout.colors → r1 = r2) ∧
    EVERY (fun r => if is_phy_var r then EL r sthout.colors = r / 2 else if is_stack_var r then k ≤ EL r sthout.colors else True) reglist_unsorted ∧
    EVERY (fun p => EL p.1 sthout.colors = EL p.2 sthout.colors → p.1 = p.2) forced ∧ LENGTH sthout.colors = LENGTH sth.colors := by
  rintro k forced moves unsorted sth ⟨hf, hm, hr, hint, hd, hb, hcb, heb, hnr, hnm⟩
  have hmemtake : ∀ (xs : List Nat) n i, n ≤ LENGTH xs → i < n → MEM (EL i xs) (TAKE n xs) := by
    intro xs n i hn hi
    rw [← Aux.M12PartI.el_take xs n i hi]
    apply Aux.M12PartI.el_mem
    simpa [LENGTH, TAKE, Nat.min_eq_left hn] using hi
  obtain ⟨s1, he1, hn1, hs1, _, hp1⟩ := list_to_sorted_regs_correct unsorted 0 sth (by simpa using hnr)
  have hp1 : TAKE (LENGTH unsorted) s1.sorted_regs = unsorted := by simpa [DROP] using hp1
  have hb1 : s1.int_beg = sth.int_beg := by rw [hs1]
  obtain ⟨s2, he2, hs2, hn2, hp2, _, ho2⟩ := sort_regs_correct 0 (LENGTH unsorted) s1
    ⟨by
        intro i hi
        rw [hb1]
        apply (Aux.EVERY_iff _ _).mp hb
        rw [← hp1]
        exact hmemtake _ _ _ (by rw [hn1]; exact hnr) hi.2,
      by omega, by rw [hn1]; exact hnr⟩
  let regs := TAKE (LENGTH unsorted) s2.sorted_regs
  have hperm : PERM unsorted regs := by
    have hh := hp2 (LENGTH unsorted) ⟨by omega, by omega, by rw [hn1]; exact hnr⟩
    simpa only [hp1] using hh
  have hmem : ∀ r, MEM r regs ↔ MEM r unsorted := fun r =>
    ((Aux.PERM_iff _ _).mp hperm).mem_iff.symm
  have hregs : EVERY (fun r => r < LENGTH sth.colors) regs := (PERM_EVERY_EQ _ _ _ hperm).mp hr
  have hbegs : EVERY (fun r => r < LENGTH sth.int_beg) regs := (PERM_EVERY_EQ _ _ _ hperm).mp hb
  have hints : EVERY (fun r => EL r sth.int_beg ≤ EL r sth.int_end) regs := (PERM_EVERY_EQ _ _ _ hperm).mp hint
  have hdistinct : ALL_DISTINCT regs := (Aux.ALL_DISTINCT_iff _).mpr
    (((Aux.PERM_iff _ _).mp hperm).nodup_iff.mp ((Aux.ALL_DISTINCT_iff _).mp hd))
  have hforced : EVERY (fun p => MEM p.1 regs ∧ MEM p.2 regs) forced := by
    apply (Aux.EVERY_iff _ _).mpr
    intro p hp
    have hh := (Aux.EVERY_iff _ _).mp hf p hp
    exact ⟨(hmem _).mpr hh.1, (hmem _).mpr hh.2⟩
  have hsort : SORTED (intbeg_less sth.int_beg) regs := by
    apply Aux.M12PartI.sorted_of_indices
    intro i j hij hj
    have hj' : j < LENGTH unsorted := by
      have hh := (Aux.PERM_iff _ _).mp hperm |>.length_eq
      simpa [LENGTH] using Nat.lt_of_lt_of_eq hj hh.symm
    rw [Aux.M12PartI.el_take _ _ _ (by omega), Aux.M12PartI.el_take _ _ _ hj']
    simpa only [hb1, LEX, intbeg_less] using ho2 i j ⟨by omega, hij, hj'⟩
  have hreadregs : sorted_regs_to_list 0 (LENGTH unsorted) s2 = (M_success regs, s2) := by
    simpa [regs, DROP] using sorted_regs_to_list_correct 0 (LENGTH unsorted) s2 (by rw [hn2, hn1]; exact hnr)
  obtain ⟨s3, he3, hn3, hs3, _, hp3⟩ := list_to_sorted_moves_correct moves 0 s2 (by
    have he : s2.sorted_moves = sth.sorted_moves := by rw [hs2, hs1]
    simpa only [he, Nat.zero_add] using hnm)
  have hp3 : TAKE (LENGTH moves) s3.sorted_moves = moves := by simpa [DROP] using hp3
  obtain ⟨s4, he4, hs4, hn4, hp4⟩ := linear_scanProof.sort_moves_correct 0 (LENGTH moves) s3
    ⟨by omega, by
      rw [hn3]
      have he : s2.sorted_moves = sth.sorted_moves := by rw [hs2, hs1]
      rw [he]; exact hnm⟩
  let smoves := TAKE (LENGTH moves) s4.sorted_moves
  have hpmoves : PERM moves smoves := by
    have hh := hp4 (LENGTH moves) ⟨by omega, by omega, by
      rw [hn3]
      have he : s2.sorted_moves = sth.sorted_moves := by rw [hs2, hs1]
      rw [he]; exact hnm⟩
    simpa only [hp3] using hh
  have hreadmoves : sorted_moves_to_list 0 (LENGTH moves) s4 = (M_success smoves, s4) := by
    simpa [smoves, DROP] using sorted_moves_to_list_correct 0 (LENGTH moves) s4 (by
      rw [hn4, hn3]
      have he : s2.sorted_moves = sth.sorted_moves := by rw [hs2, hs1]
      rw [he]; exact hnm)
  have hc4 : s4.colors = sth.colors := by rw [hs4, hs3, hs2, hs1]
  have hb4 : s4.int_beg = sth.int_beg := by rw [hs4, hs3, hs2, hs1]
  have he4int : s4.int_end = sth.int_end := by rw [hs4, hs3, hs2, hs1]
  have hm4 : EVERY (fun p => p.1 < LENGTH s4.int_beg ∧ p.2 < LENGTH s4.int_beg) (MAP Prod.snd smoves) := by
    rw [hb4, ← hcb]
    exact (PERM_EVERY_EQ _ _ _ ((Aux.PERM_iff _ _).mpr (((Aux.PERM_iff _ _).mp hpmoves).map Prod.snd))).mp hm
  have hf4 : EVERY (fun p => p.1 < LENGTH s4.int_beg ∧ p.2 < LENGTH s4.int_beg) forced := by
    apply (Aux.EVERY_iff _ _).mpr
    intro p hp
    have hh := (Aux.EVERY_iff _ _).mp hf p hp
    rw [hb4]
    exact ⟨(Aux.EVERY_iff _ _).mp hb _ hh.1, (Aux.EVERY_iff _ _).mp hb _ hh.2⟩
  obtain ⟨ma, hma, hmaout⟩ := edges_to_adjlist_output (MAP Prod.snd smoves) s4 hm4
  obtain ⟨fa, hfa, hfaout⟩ := edges_to_adjlist_output forced s4 hf4
  have hadj : ∀ (es : List (Nat × Nat)) a,
      EVERY (fun p => p.1 < LENGTH sth.colors ∧ p.2 < LENGTH sth.colors) es →
      (∀ r, forbidden_is_from_forced es s4.int_beg r ((sptree.lookup r a).getD [])) →
      ∀ r, EVERY (fun r' => r' < LENGTH sth.colors) ((sptree.lookup r a).getD []) := by
    intro es a he ha r
    apply (Aux.EVERY_iff _ _).mpr
    intro r' hr'
    have hh := ((ha r r').mpr hr').2.1
    rcases hh with hh | hh
    · exact ((Aux.EVERY_iff _ _).mp he (r', r) hh).1
    · exact ((Aux.EVERY_iff _ _).mp he (r, r') hh).2
  have hfabound : ∀ r, EVERY (fun r' => r' < LENGTH sth.colors) ((sptree.lookup r fa).getD []) :=
    hadj forced fa (by simpa only [hb4, ← hcb] using hf4) hfaout
  have hmabound : ∀ r, EVERY (fun r' => r' < LENGTH sth.colors) ((sptree.lookup r ma).getD []) :=
    hadj (MAP Prod.snd smoves) ma (by simpa only [hb4, ← hcb] using hm4) hmaout
  obtain ⟨pos1, hginit1, hpos1⟩ := linear_reg_alloc_pass1_initial_state_invariants s4 regs forced k ()
    ⟨by rw [hb4, hc4, hcb], by rw [he4int, hc4, heb, hcb]⟩
  obtain ⟨st5, s5, pos5, he5, hg5, hn5, hb5, hend5, _, hstack5, hmax5⟩ :=
    st_ex_FOLDL_linear_reg_alloc_step_passn_invariants regs (linear_reg_alloc_pass1_initial_state k)
      s4 pos1 True ma fa forced 0
      ⟨by simpa only [hb4] using hsort, hdistinct, hginit1, hpos1,
        by simpa only [hc4] using hregs,
        forbidden_is_from_forced_take_sublist regs forced s4.int_beg fa ⟨hforced, hfaout⟩,
        hforced, by simpa only [hc4] using hfabound, by simpa only [hc4] using hmabound,
        by simpa only [hb4, he4int] using hints⟩
  have hg5 := (good_linear_scan_state_REVERSE _ _ _ _ _ _).mp hg5
  have hstack5 := (phystack_on_stack_REVERSE _ _ _).mp (hstack5 trivial)
  have hmax5 : st5.colormax = k := hmax5
  obtain ⟨_, _, _, _, _, _, hphy5, _, _, _, _, _, _, _, _, hover5, _, _, _, hforce5, _, _⟩ := hg5
  let phys := FILTER is_phy_var regs
  let pp := FILTER (fun r => r < 2 * k) phys
  let sp := FILTER (fun r => 2 * k ≤ r) phys
  have hpp : ∀ r, MEM r pp ↔ MEM r regs ∧ is_phy_var r ∧ r < 2 * k := by
    intro r
    simp only [pp, phys, Aux.M12PartI.mem_filter_iff, and_assoc]
  have hsp : ∀ r, MEM r sp ↔ MEM r regs ∧ is_phy_var r ∧ 2 * k ≤ r := by
    intro r
    simp only [sp, phys, Aux.M12PartI.mem_filter_iff, and_assoc]
  have hlen5 : LENGTH s5.colors = LENGTH sth.colors := hn5.trans (congrArg LENGTH hc4)
  have hbound5 : ∀ r, MEM r regs → r < LENGTH s5.colors := by
    intro r hr
    rw [hlen5]
    exact (Aux.EVERY_iff _ _).mp hregs r hr
  have hphyinj5 := (ALL_DISTINCT_INJ_MAP (fun r => EL r s5.colors) phys hphy5).2
  obtain ⟨s6, he6, hn6, hb6, hend6, hinj6, hphy6, _, hstack6, _⟩ :=
    apply_reg_exchange_correct pp s5 k
      ⟨(Aux.ALL_DISTINCT_iff _).mpr (Aux.M12PartI.nodup_map_filter _ _ _ ((Aux.ALL_DISTINCT_iff _).mp hphy5)),
        fun r hr => ((hpp r).mp hr).2.1, fun r hr => hbound5 r ((hpp r).mp hr).1⟩
  have hsmall : ∀ r, MEM r pp → r / 2 < k := fun r hr => by
    have hh := ((hpp r).mp hr).2.2
    omega
  have hsp6 : ∀ r, MEM r sp → k ≤ EL r s6.colors := by
    intro r hr
    have hh := (hsp r).mp hr
    apply hstack6 hsmall r
    refine ⟨hbound5 r hh.1, ?_, ?_⟩
    · have hx := hstack5 r ⟨hh.1, hh.2.1, by rw [hmax5]; exact hh.2.2⟩
      simpa only [hmax5] using hx
    · intro r' hr' heq
      have hh' := (hpp r').mp hr'
      have heqr := hphyinj5 r r'
        ((Aux.M12PartI.mem_filter_iff _ _ _).mpr ⟨hh.1, hh.2.1⟩)
        ((Aux.M12PartI.mem_filter_iff _ _ _).mpr ⟨hh'.1, hh'.2.1⟩) heq
      subst r'
      omega
  let stacks := FILTER (fun r => is_stack_var r ∨ k ≤ EL r s6.colors) regs
  have hstacks : ∀ r, MEM r stacks ↔ MEM r regs ∧ (is_stack_var r ∨ k ≤ EL r s6.colors) := by
    intro r
    exact Aux.M12PartI.mem_filter_iff _ _ _
  have hstacksub : ∀ r, MEM r stacks → MEM r regs := fun r hr => ((hstacks r).mp hr).1
  have hppnot : ∀ r, MEM r pp → ¬ MEM r stacks := by
    intro r hr hs
    have hpr := ((hpp r).mp hr).2.1
    have hnp : ¬ is_stack_var r := by
      unfold is_phy_var at hpr
      unfold is_stack_var
      omega
    rcases ((hstacks r).mp hs).2 with hh | hh
    · exact hnp hh
    · rw [hphy6 r hr] at hh
      have hx := hsmall r hr
      omega
  have hspstack : ∀ r, MEM r sp → MEM r stacks := fun r hr =>
    (hstacks r).mpr ⟨((hsp r).mp hr).1, Or.inr (hsp6 r hr)⟩
  have hlen6 : LENGTH s6.colors = LENGTH sth.colors := hn6.trans hlen5
  have hb6orig : s6.int_beg = sth.int_beg := hb6.trans (hb5.trans hb4)
  have he6orig : s6.int_end = sth.int_end := hend6.trans (hend5.trans he4int)
  have hbounds6 : EVERY (fun r => r < LENGTH s6.colors) regs := by simpa only [hlen6] using hregs
  have hfilter : st_ex_FILTER_good
      (fun r => st_ex_bind (colors_sub r) (fun col => st_ex_return (is_stack_var r ∨ k ≤ col)))
      regs s6 = (M_success stacks, s6) := st_ex_FILTER_good_stack regs s6 k hbounds6
  let forced2 := FILTER (fun p => MEM p.1 stacks ∧ MEM p.2 stacks) forced
  let stackset := sptree.fromAList (MAP (fun r => (r, ())) stacks)
  let keep := fun r => sptree.lookup r stackset ≠ none
  let fa2 := sptree.map (fun xs => FILTER keep xs) fa
  let ma2 := sptree.map (fun xs => FILTER keep xs) ma
  have hkeep : ∀ r, keep r ↔ MEM r stacks := fun r => lookup_fromAList_MAP_not_NONE r stacks
  have hlook : ∀ a r, (sptree.lookup r (sptree.map (fun xs => FILTER keep xs) a)).getD [] =
      FILTER keep ((sptree.lookup r a).getD []) := by
    intro a r
    rw [Aux.lookup_map]
    cases sptree.lookup r a <;> rfl
  have hf2 : EVERY (fun p => MEM p.1 stacks ∧ MEM p.2 stacks) forced2 := by
    apply (Aux.EVERY_iff _ _).mpr
    intro p hp
    exact ((Aux.M12PartI.mem_filter_iff _ _ _).mp hp).2
  have hfa2 : ∀ r, forbidden_is_from_forced_sublist stacks forced2 s6.int_beg r
      ((sptree.lookup r fa2).getD []) := by
    intro r r'
    change (_ ∧ _ ∧ _) ↔ _
    rw [hlook]
    simp only [Aux.M12PartI.mem_filter_iff, hkeep, hb6orig]
    have hh := hfaout r r'
    rw [hb4] at hh
    constructor
    · rintro ⟨hne, hp, ho⟩
      rcases hp with hp | hp
      · have hp' := (Aux.M12PartI.mem_filter_iff _ _ _).mp hp
        exact ⟨⟨hh.mp ⟨hne, Or.inl hp'.1, ho⟩, hp'.2.1⟩, hp'.2.2⟩
      · have hp' := (Aux.M12PartI.mem_filter_iff _ _ _).mp hp
        exact ⟨⟨hh.mp ⟨hne, Or.inr hp'.1, ho⟩, hp'.2.2⟩, hp'.2.1⟩
    · rintro ⟨⟨hm, hs'⟩, hs⟩
      obtain ⟨hne, hp, ho⟩ := hh.mpr hm
      refine ⟨hne, ?_, ho⟩
      rcases hp with hp | hp
      · exact Or.inl ((Aux.M12PartI.mem_filter_iff _ _ _).mpr ⟨hp, hs', hs⟩)
      · exact Or.inr ((Aux.M12PartI.mem_filter_iff _ _ _).mpr ⟨hp, hs, hs'⟩)
  have habound2 : ∀ a,
      (∀ r, EVERY (fun r' => r' < LENGTH sth.colors) ((sptree.lookup r a).getD [])) →
      ∀ r, EVERY (fun r' => r' < LENGTH s6.colors)
        ((sptree.lookup r (sptree.map (fun xs => FILTER keep xs) a)).getD []) := by
    intro a ha r
    rw [hlook]
    apply (Aux.EVERY_iff _ _).mpr
    intro r' hr'
    rw [hlen6]
    exact (Aux.EVERY_iff _ _).mp (ha r) r' ((Aux.M12PartI.mem_filter_iff _ _ _).mp hr').1
  obtain ⟨pos2, hginit2, hpos2⟩ := linear_reg_alloc_pass2_initial_state_invariants
    s6 stacks forced2 k (LENGTH stacks) ()
    ⟨by rw [hb6orig, hlen6, hcb], by rw [he6orig, hlen6, heb, hcb]⟩
  have hsort2 : SORTED (intbeg_less s6.int_beg) stacks := by
    rw [hb6orig]
    exact Aux.M12PartI.sorted_filter _ (intbeg_less_transitive _) _ _ hsort
  have hd2 : ALL_DISTINCT stacks := by
    apply (Aux.ALL_DISTINCT_iff stacks).mpr
    exact Aux.M12PartI.nodup_filter _ regs ((Aux.ALL_DISTINCT_iff regs).mp hdistinct)
  obtain ⟨st7, s7, pos7, he7, hg7, hn7, hb7, hend7, hunchanged7, _, hmax7⟩ :=
    st_ex_FOLDL_linear_reg_alloc_step_passn_invariants stacks
      (linear_reg_alloc_pass2_initial_state k (LENGTH stacks)) s6 pos2 False ma2 fa2 forced2 k
      ⟨hsort2, hd2, hginit2, hpos2,
        (Aux.EVERY_iff _ _).mpr (fun r hr => (Aux.EVERY_iff _ _).mp hbounds6 r (hstacksub r hr)),
        hfa2, hf2, habound2 fa hfabound, habound2 ma hmabound,
        (Aux.EVERY_iff _ _).mpr (by
          intro r hr
          rw [hb6orig, he6orig]
          exact (Aux.EVERY_iff _ _).mp hints r (hstacksub r hr))⟩
  have hg7 := (good_linear_scan_state_REVERSE _ _ _ _ _ _).mp hg7
  obtain ⟨_, _, _, _, _, _, hphy7, _, _, _, _, _, _, _, _, hover7, _, _, _, hforce7, _, hmin7⟩ := hg7
  have hmin7 : ∀ r, MEM r stacks → k ≤ EL r s7.colors := by
    intro r hr
    apply (Aux.EVERY_iff _ _).mp hmin7
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have hphylist : FILTER is_phy_var stacks = sp := by
    rw [show stacks = FILTER (fun r => is_stack_var r ∨ k ≤ EL r s6.colors) regs from rfl,
      Aux.M12PartI.filter_filter]
    change _ = FILTER (fun r => 2 * k ≤ r) (FILTER is_phy_var regs)
    rw [Aux.M12PartI.filter_filter]
    apply Aux.M12PartI.filter_congr
    intro r hr
    constructor
    · rintro ⟨hs, hp⟩
      refine ⟨hp, ?_⟩
      by_cases hn : 2 * k ≤ r
      · exact hn
      · have hppmem := (hpp r).mpr ⟨hr, hp, by omega⟩
        exact (hppnot r hppmem ((hstacks r).mpr ⟨hr, hs⟩)).elim
    · rintro ⟨hp, hn⟩
      exact ⟨((hstacks r).mp (hspstack r ((hsp r).mpr ⟨hr, hp, hn⟩))).2, hp⟩
  have hlen7 : LENGTH s7.colors = LENGTH sth.colors := hn7.trans hlen6
  have hbound7 : ∀ r, MEM r regs → r < LENGTH s7.colors := by
    intro r hr
    rw [hlen7]
    exact (Aux.EVERY_iff _ _).mp hregs r hr
  obtain ⟨s8, he8, hn8, _, _, hinj8, hphy8, hthreshold8, _, hfix8⟩ :=
    apply_reg_exchange_correct sp s7 k
      ⟨by simpa only [hphylist] using hphy7,
        fun r hr => ((hsp r).mp hr).2.1, fun r hr => hbound7 r ((hsp r).mp hr).1⟩
  have hspex : ∀ r, MEM r sp → k ≤ EL r s7.colors ∧ k ≤ r / 2 := by
    intro r hr
    refine ⟨hmin7 r (hspstack r hr), ?_⟩
    have hh := ((hsp r).mp hr).2.2
    omega
  have hthreshold8 : ∀ r, r < LENGTH s7.colors → (k ≤ EL r s7.colors ↔ k ≤ EL r s8.colors) :=
    hthreshold8 (fun r hr => iff_of_true (hspex r hr).1 (hspex r hr).2)
  have hfix8 : ∀ r, r < LENGTH s7.colors ∧ EL r s7.colors < k → EL r s8.colors = EL r s7.colors :=
    hfix8 hspex
  have houtkeep : ∀ r, MEM r regs → ¬ MEM r stacks → EL r s7.colors = EL r s6.colors := by
    intro r _ hn
    exact hunchanged7 r hn
  have houtlow : ∀ r, MEM r regs → ¬ MEM r stacks → EL r s7.colors < k := by
    intro r hr hn
    rw [houtkeep r hr hn]
    have hh : ¬ (is_stack_var r ∨ k ≤ EL r s6.colors) := fun hh => hn ((hstacks r).mpr ⟨hr, hh⟩)
    omega
  have hb7orig : s7.int_beg = sth.int_beg := hb7.trans hb6orig
  have he7orig : s7.int_end = sth.int_end := hend7.trans he6orig
  have hnonoverlap7 : ∀ r1 r2, MEM r1 regs ∧ MEM r2 regs ∧
      interval_intersect (EL r1 sth.int_beg, EL r1 sth.int_end)
        (EL r2 sth.int_beg, EL r2 sth.int_end) ∧ EL r1 s7.colors = EL r2 s7.colors → r1 = r2 := by
    rintro r1 r2 ⟨hr1, hr2, hi, he⟩
    by_cases hs1 : MEM r1 stacks <;> by_cases hs2 : MEM r2 stacks
    · exact hover7 r1 r2 ⟨hs1, hs2, by simpa only [hb7orig, he7orig] using hi, he⟩
    · have hh1 := hmin7 r1 hs1
      have hh2 := houtlow r2 hr2 hs2
      omega
    · have hh1 := houtlow r1 hr1 hs1
      have hh2 := hmin7 r2 hs2
      omega
    · rw [houtkeep r1 hr1 hs1, houtkeep r2 hr2 hs2] at he
      apply hover5 r1 r2
      refine ⟨hr1, hr2, ?_, hinj6 r1 r2 ⟨hbound5 r1 hr1, hbound5 r2 hr2⟩ he⟩
      simpa only [hb5, hend5, hb4, he4int] using hi
  have hforced7 : EVERY (fun p => EL p.1 s7.colors = EL p.2 s7.colors → p.1 = p.2) forced := by
    apply (Aux.EVERY_iff _ _).mpr
    intro p hp he
    have hh := (Aux.EVERY_iff _ _).mp hforced p hp
    by_cases hs1 : MEM p.1 stacks <;> by_cases hs2 : MEM p.2 stacks
    · exact (Aux.EVERY_iff _ _).mp hforce7 p
        ((Aux.M12PartI.mem_filter_iff _ _ _).mpr ⟨hp, hs1, hs2⟩) ⟨hs1, hs2, he⟩
    · have hh1 := hmin7 p.1 hs1
      have hh2 := houtlow p.2 hh.2 hs2
      omega
    · have hh1 := houtlow p.1 hh.1 hs1
      have hh2 := hmin7 p.2 hs2
      omega
    · rw [houtkeep p.1 hh.1 hs1, houtkeep p.2 hh.2 hs2] at he
      exact (Aux.EVERY_iff _ _).mp hforce5 p hp
        ⟨hh.1, hh.2, hinj6 p.1 p.2 ⟨hbound5 p.1 hh.1, hbound5 p.2 hh.2⟩ he⟩
  refine ⟨s8, ?_, ?_, ?_, ?_, hn8.trans hlen7⟩
  · have hp5 : st_ex_FOLDL (linear_reg_alloc_step_pass1 fa ma)
        (linear_reg_alloc_pass1_initial_state k) regs s4 = (M_success st5, s5) := by
      simpa only [if_pos True.intro] using he5.symm
    have hp7 : st_ex_FOLDL (linear_reg_alloc_step_pass2 fa2 ma2)
        (linear_reg_alloc_pass2_initial_state k (LENGTH stacks)) stacks s6 = (M_success st7, s7) := by
      simpa only [if_neg (show ¬ False from fun h => h)] using he7.symm
    simp only [linear_reg_alloc_intervals, Bind.bind, st_ex_bind, ← he1, he2, hreadregs,
      ← he3, he4, hreadmoves, hma, hfa, hp5]
    rw [← he6]
    simp only [Pure.pure, hfilter]
    rw [hp7]
    exact he8.symm
  · rintro r1 r2 ⟨hr1, hr2, hi, he⟩
    have hr1 := (hmem r1).mpr hr1
    have hr2 := (hmem r2).mpr hr2
    exact hnonoverlap7 r1 r2 ⟨hr1, hr2, hi,
      hinj8 r1 r2 ⟨hbound7 r1 hr1, hbound7 r2 hr2⟩ he⟩
  · apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    have hr := (hmem r).mpr hr
    by_cases hp : is_phy_var r
    · simp only [if_pos hp]
      by_cases hn : r < 2 * k
      · have hppmem := (hpp r).mpr ⟨hr, hp, hn⟩
        rw [hfix8 r ⟨hbound7 r hr, houtlow r hr (hppnot r hppmem)⟩,
          houtkeep r hr (hppnot r hppmem), hphy6 r hppmem]
      · exact hphy8 r ((hsp r).mpr ⟨hr, hp, by omega⟩)
    · simp only [if_neg hp]
      split
      · next hs =>
          exact (hthreshold8 r (hbound7 r hr)).mp
            (hmin7 r ((hstacks r).mpr ⟨hr, Or.inl hs⟩))
      · trivial
  · apply (Aux.EVERY_iff _ _).mpr
    intro p hp he
    have hh := (Aux.EVERY_iff _ _).mp hforced p hp
    exact (Aux.EVERY_iff _ _).mp hforced7 p hp
      (hinj8 p.1 p.2 ⟨hbound7 p.1 hh.1, hbound7 p.2 hh.2⟩ he)

/- HOL4: !r. (is_phy_var r /\ ~is_stack_var r /\ ~is_alloc_var r) \/
    (~is_phy_var r /\ is_stack_var r /\ ~is_alloc_var r) \/ (~is_phy_var r /\ ~is_stack_var r /\ is_alloc_var r) -/
theorem convention_partitions_or : ∀ r, (is_phy_var r ∧ ¬ is_stack_var r ∧ ¬ is_alloc_var r) ∨
    (¬ is_phy_var r ∧ is_stack_var r ∧ ¬ is_alloc_var r) ∨ (¬ is_phy_var r ∧ ¬ is_stack_var r ∧ is_alloc_var r) := by
  intro r
  unfold is_phy_var is_stack_var is_alloc_var
  omega

/- HOL4: !st r regset. good_bijection_state st regset ==>
    good_bijection_state (find_bijection_step st r) (r INSERT regset) -/
theorem find_bijection_invariants : ∀ st r regset, good_bijection_state st regset →
    good_bijection_state (find_bijection_step st r) (INSERT r regset) := by
  intro st r regset h
  rcases h with ⟨hdom, hbi, hib, hclasses, hstack, halloc, hns, hna, hmax⟩
  by_cases hfound : sptree.lookup r st.bij ≠ none
  · have hr : regset r := by
      rw [hdom, Aux.domain_iff]
      cases he : sptree.lookup r st.bij with
      | none => exact (hfound he).elim
      | some v => exact ⟨v, rfl⟩
    have hs : INSERT r regset = regset := by
      funext x
      apply propext
      constructor
      · rintro (rfl | hx)
        · exact hr
        · exact hx
      · exact Or.inr
    simp only [find_bijection_step, if_pos hfound, hs]
    exact ⟨hdom, hbi, hib, hclasses, hstack, halloc, hns, hna, hmax⟩
  · have hf : sptree.lookup r st.bij = none := by simpa using hfound
    have extend : ∀ v ns na,
        sptree.lookup v st.invbij = none →
        (is_stack_var r ↔ is_stack_var v) →
        (is_alloc_var r ↔ is_alloc_var v) →
        (is_phy_var r → r = v) →
        st.nstack ≤ ns → st.nalloc ≤ na →
        (is_stack_var v → v < ns) → (is_alloc_var v → v < na) →
        is_stack_var ns → is_alloc_var na →
        good_bijection_state
          {bij := sptree.insert r v st.bij, invbij := sptree.insert v r st.invbij,
           nmax := MAX v st.nmax, nstack := ns, nalloc := na} (INSERT r regset) := by
      intro v ns na hv hs ha hp hns' hna' hvns hvna hcns hcna
      refine ⟨?_, Aux.M12PartI.inverts_insert _ _ _ _ hbi hv,
        Aux.M12PartI.inverts_insert _ _ _ _ hib hf, ?_, ?_, ?_, hcns, hcna, ?_⟩
      · simp only [Aux.M12PartI.domain_insert_eq, hdom]
      · intro q hq
        change q = r ∨ regset q at hq
        change (is_stack_var q ↔ is_stack_var ((sptree.lookup q (sptree.insert r v st.bij)).getD 0)) ∧
          (is_alloc_var q ↔ is_alloc_var ((sptree.lookup q (sptree.insert r v st.bij)).getD 0)) ∧
          (is_phy_var q → q = (sptree.lookup q (sptree.insert r v st.bij)).getD 0)
        by_cases hqr : q = r
        · subst q
          simpa only [Aux.lookup_insert_same, Option.getD_some] using And.intro hs (And.intro ha hp)
        · rcases hq with hq | hq
          · exact (hqr hq).elim
          · simpa only [Aux.lookup_insert_ne _ _ _ _ hqr] using hclasses q hq
      · rintro q ⟨hq, hqstack⟩
        change sptree.domain (sptree.insert v r st.invbij) q at hq
        rw [Aux.M12PartI.domain_insert_eq] at hq
        rcases hq with rfl | hq
        · exact hvns hqstack
        · exact Nat.lt_of_lt_of_le (hstack q ⟨hq, hqstack⟩) hns'
      · rintro q ⟨hq, hqalloc⟩
        change sptree.domain (sptree.insert v r st.invbij) q at hq
        rw [Aux.M12PartI.domain_insert_eq] at hq
        rcases hq with rfl | hq
        · exact hvna hqalloc
        · exact Nat.lt_of_lt_of_le (halloc q ⟨hq, hqalloc⟩) hna'
      · intro q
        change (sptree.lookup q (sptree.insert r v st.bij)).getD 0 ≤ MAX v st.nmax
        rw [Aux.lookup_insert]
        by_cases he : q = r
        · simp only [if_pos he, Option.getD_some]
          unfold MAX
          split <;> omega
        · have hh := hmax q
          simp only [if_neg he]
          unfold MAX
          split <;> omega
    by_cases hphy : is_phy_var r
    · have hv : sptree.lookup r st.invbij = none := by
        cases he : sptree.lookup r st.invbij with
        | none => rfl
        | some q =>
          have hq := hib r q he
          have hqd : regset q := by rw [hdom]; exact (Aux.domain_iff _ _).mpr ⟨r, hq⟩
          obtain ⟨hqs, hqa, hqp⟩ := hclasses q hqd
          simp only [hq, Option.getD_some] at hqs hqa hqp
          have hqphy : is_phy_var q := by
            have hc := convention_partitions_or q
            simp only [is_phy_var, is_stack_var, is_alloc_var] at hc hqs hqa hphy ⊢
            omega
          have hqr := hqp hqphy
          subst q
          rw [hf] at hq
          contradiction
      have hout := extend r st.nstack st.nalloc hv Iff.rfl Iff.rfl (fun _ => rfl)
        (by omega) (by omega)
        (by intro hs; unfold is_stack_var is_phy_var at *; omega)
        (by intro ha; unfold is_alloc_var is_phy_var at *; omega) hns hna
      simpa only [find_bijection_step, if_neg hfound, if_pos hphy] using hout
    · by_cases hs : is_stack_var r
      · have hv : sptree.lookup st.nstack st.invbij = none := by
          cases he : sptree.lookup st.nstack st.invbij with
          | none => rfl
          | some q =>
            have hh := hstack st.nstack ⟨(Aux.domain_iff _ _).mpr ⟨q, he⟩, hns⟩
            omega
        have hclass : is_alloc_var r ↔ is_alloc_var st.nstack := by
          unfold is_alloc_var is_stack_var at *
          omega
        have hout := extend st.nstack (st.nstack + 4) st.nalloc hv
          (iff_of_true hs hns) hclass (fun hp => (hphy hp).elim)
          (by omega) (by omega) (by intro; omega)
          (by intro ha; unfold is_alloc_var is_stack_var at *; omega)
          (by unfold is_stack_var at *; omega) hna
        simpa only [find_bijection_step, if_neg hfound, if_neg hphy, if_pos hs] using hout
      · have ha : is_alloc_var r := by
          have hc := convention_partitions_or r
          rcases hc with hc | hc | hc
          · exact (hphy hc.1).elim
          · exact (hs hc.2.1).elim
          · exact hc.2.2
        have hv : sptree.lookup st.nalloc st.invbij = none := by
          cases he : sptree.lookup st.nalloc st.invbij with
          | none => rfl
          | some q =>
            have hh := halloc st.nalloc ⟨(Aux.domain_iff _ _).mpr ⟨q, he⟩, hna⟩
            omega
        have hclass : is_stack_var r ↔ is_stack_var st.nalloc := by
          unfold is_alloc_var is_stack_var at *
          omega
        have hout := extend st.nalloc st.nstack (st.nalloc + 4) hv
          hclass (iff_of_true ha hna) (fun hp => (hphy hp).elim)
          (by omega) (by omega)
          (by intro h; unfold is_alloc_var is_stack_var at *; omega)
          (by intro; omega) hns (by unfold is_alloc_var at *; omega)
        simpa only [find_bijection_step, if_neg hfound, if_neg hphy, if_neg hs] using hout

/- HOL4: !st l regset. good_bijection_state st regset ==>
    good_bijection_state (FOLDL find_bijection_step st l) (set l UNION regset) -/
theorem FOLDL_find_bijection_invariants : ∀ st l regset, good_bijection_state st regset →
    good_bijection_state (FOLDL find_bijection_step st l) (UNION (LIST_TO_SET l) regset) := by
  intro st l
  induction l generalizing st with
  | nil =>
    intro regset h
    have hs : UNION (LIST_TO_SET []) regset = regset := by funext x; simp [UNION, LIST_TO_SET]
    rw [hs]
    exact h
  | cons r rs ih =>
    intro regset h
    have hout := ih (find_bijection_step st r) (INSERT r regset)
      (find_bijection_invariants st r regset h)
    have hs : UNION (LIST_TO_SET (r :: rs)) regset = UNION (LIST_TO_SET rs) (INSERT r regset) := by
      funext x
      simp [UNION, LIST_TO_SET, INSERT, MEM, or_assoc, or_left_comm, or_comm]
    rw [hs]
    exact hout

/- HOL4: !st s regset. good_bijection_state st regset ==>
    good_bijection_state (foldi (\r v acc. find_bijection_step acc r) 0 st s) (domain s UNION regset) -/
theorem foldi_find_bijection_invariants {α : Type} : ∀ st (s : spt α) regset, good_bijection_state st regset →
    good_bijection_state (sptree.foldi (fun r _ acc => find_bijection_step acc r) 0 st s) (UNION (sptree.domain s) regset) := by
  intro st s regset h
  rw [Aux.M12PartI.foldi_eq_foldl_keys]
  have hs : LIST_TO_SET (REVERSE (MAP Prod.fst (sptree.toAList s))) = sptree.domain s := by
    funext r
    apply propext
    simpa [LIST_TO_SET, REVERSE, MEM] using misc.toAList_domain s r
  have hout := FOLDL_find_bijection_invariants st (REVERSE (MAP Prod.fst (sptree.toAList s))) regset h
  rw [hs] at hout
  exact hout

/- HOL4: (!w r. in_clash_tree (Delta w r) = set w UNION set r) /\
    (!names. in_clash_tree (Set names) = domain names) /\
    (!name_opt t1 t2. in_clash_tree (Branch name_opt t1 t2) = case name_opt of
      SOME names => domain names UNION in_clash_tree t1 UNION in_clash_tree t2 | NONE => in_clash_tree t1 UNION in_clash_tree t2) /\
    (!t1 t2. in_clash_tree (Seq t1 t2) = in_clash_tree t1 UNION in_clash_tree t2) -/
theorem in_clash_tree_set_eq :
    (∀ w r, in_clash_tree (Delta w r) = UNION (LIST_TO_SET w) (LIST_TO_SET r)) ∧
    (∀ names, in_clash_tree (Set names) = sptree.domain names) ∧
    (∀ name_opt t1 t2, in_clash_tree (Branch name_opt t1 t2) = match name_opt with
      | some names => UNION (UNION (sptree.domain names) (in_clash_tree t1)) (in_clash_tree t2)
      | none => UNION (in_clash_tree t1) (in_clash_tree t2)) ∧
    (∀ t1 t2, in_clash_tree (Seq t1 t2) = UNION (in_clash_tree t1) (in_clash_tree t2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intro names t1 t2
    cases names with
    | none => funext x; simp [in_clash_tree, UNION]
    | some names =>
      funext x
      change (_ ∨ _ ∨ sptree.domain names x) = ((sptree.domain names x ∨ _) ∨ _)
      simp [or_assoc, or_left_comm, or_comm]
  · intros; rfl

/- HOL4: !st ct regset. good_bijection_state st regset ==>
    good_bijection_state (find_bijection_clash_tree st ct) (in_clash_tree ct UNION regset) -/
theorem find_bijection_clash_tree_invariants : ∀ st ct regset, good_bijection_state st regset →
    good_bijection_state (find_bijection_clash_tree st ct) (UNION (in_clash_tree ct) regset) := by
  intro st ct
  induction ct generalizing st with
  | Delta w r =>
    intro regset h
    have hout := FOLDL_find_bijection_invariants
      (FOLDL find_bijection_step st r) w (UNION (LIST_TO_SET r) regset)
      (FOLDL_find_bijection_invariants st r regset h)
    have hs : UNION (LIST_TO_SET w) (UNION (LIST_TO_SET r) regset) =
        UNION (in_clash_tree (Delta w r)) regset := by
      funext x
      simp [UNION, LIST_TO_SET, in_clash_tree, MEM, or_assoc, or_comm, or_left_comm]
    rw [hs] at hout
    exact hout
  | Set names =>
    intro regset h
    exact foldi_find_bijection_invariants st names regset h
  | Seq t1 t2 ih1 ih2 =>
    intro regset h
    have hout := ih2 (find_bijection_clash_tree st t1)
      (UNION (in_clash_tree t1) regset) (ih1 st regset h)
    have hs : UNION (in_clash_tree t2) (UNION (in_clash_tree t1) regset) =
        UNION (in_clash_tree (Seq t1 t2)) regset := by
      funext x
      simp [UNION, in_clash_tree, or_assoc, or_comm, or_left_comm]
    rw [hs] at hout
    exact hout
  | Branch names t1 t2 ih1 ih2 =>
    intro regset h
    have hout := ih2 (find_bijection_clash_tree st t1)
      (UNION (in_clash_tree t1) regset) (ih1 st regset h)
    cases names with
    | none =>
      have hs : UNION (in_clash_tree t2) (UNION (in_clash_tree t1) regset) =
          UNION (in_clash_tree (Branch none t1 t2)) regset := by
        funext x
        simp [UNION, in_clash_tree, or_assoc, or_comm, or_left_comm]
      rw [hs] at hout
      exact hout
    | some names =>
      have hout' := foldi_find_bijection_invariants _ names _ hout
      have hs : UNION (sptree.domain names) (UNION (in_clash_tree t2) (UNION (in_clash_tree t1) regset)) =
          UNION (in_clash_tree (Branch (some names) t1 t2)) regset := by
        funext x
        change (_ ∨ _ ∨ _ ∨ _) = ((_ ∨ _ ∨ sptree.domain names x) ∨ _)
        simp [or_assoc, or_comm, or_left_comm]
      rw [hs] at hout'
      exact hout'

/- HOL4: good_bijection_state find_bijection_init EMPTY -/
theorem find_bijection_init_invariants : good_bijection_state find_bijection_init EMPTY := by
  simp [good_bijection_state, find_bijection_init, HOL.EMPTY, sptree.domain,
    sp_inverts, sptree.lookup, is_stack_var, is_alloc_var, Membership.mem]

/- HOL4: !int_beg sth l v. v <= 0 /\ sptree_eq_list int_beg sth.int_beg /\ EVERY (\r. r < LENGTH sth.int_beg) l ==>
    ?sthout. numset_list_add_if_lt_monad l v sth = (M_success (), sthout) /\
    sptree_eq_list (numset_list_add_if_lt l v int_beg) sthout.int_beg /\
    sthout = sth with int_beg := sthout.int_beg /\ LENGTH sthout.int_beg = LENGTH sth.int_beg -/
theorem numset_list_add_if_lt_monad_correct : ∀ int_beg (sth : linear_scan_hidden_state) l v,
    v ≤ 0 ∧ sptree_eq_list int_beg sth.int_beg ∧ EVERY (fun r => r < LENGTH sth.int_beg) l →
    ∃ sthout, numset_list_add_if_lt_monad l v sth = (M_success (), sthout) ∧
    sptree_eq_list (numset_list_add_if_lt l v int_beg) sthout.int_beg ∧
    sthout = {sth with int_beg := sthout.int_beg} ∧ LENGTH sthout.int_beg = LENGTH sth.int_beg := by
  intro int_beg sth l
  induction l generalizing int_beg sth with
  | nil => intro v h; exact ⟨sth, rfl, h.2.1, rfl, rfl⟩
  | cons r rs ih =>
    rintro v ⟨hv, heq, hl⟩
    have hr := hl.1
    have htail := hl.2
    have hupdate : sptree_eq_list (sptree.insert r v int_beg) (LUPDATE v r sth.int_beg) :=
      Aux.M12PartI.int_map_update int_beg sth.int_beg r v hv heq
    have hlen : LENGTH (LUPDATE v r sth.int_beg) = LENGTH sth.int_beg := by
      simp [Aux.LUPDATE_eq, LENGTH]
    have htail' : EVERY (fun x => x < LENGTH (LUPDATE v r sth.int_beg)) rs := by
      simpa only [hlen] using htail
    have hu := ih (sptree.insert r v int_beg) {sth with int_beg := LUPDATE v r sth.int_beg}
      v ⟨hv, hupdate, htail'⟩
    have hold := heq r hr
    by_cases hp : 0 < EL r sth.int_beg
    · obtain ⟨sout, he, hrel, hs, hsz⟩ := hu
      refine ⟨sout, ?_, ?_, ?_, hsz.trans hlen⟩
      · simpa [numset_list_add_if_lt_monad, Bind.bind, st_ex_bind, int_beg_sub_eqn,
          hr, hp, update_int_beg_eqn] using he
      · simpa [numset_list_add_if_lt, numset_list_add_if, hold.1.mp hp] using hrel
      · simpa using hs
    · have hlookup := hold.2.mp (by omega)
      by_cases hle : v ≤ EL r sth.int_beg
      · obtain ⟨sout, he, hrel, hs, hsz⟩ := hu
        refine ⟨sout, ?_, ?_, ?_, hsz.trans hlen⟩
        · simpa [numset_list_add_if_lt_monad, Bind.bind, st_ex_bind, int_beg_sub_eqn,
            hr, hp, hle, update_int_beg_eqn] using he
        · simpa [numset_list_add_if_lt, numset_list_add_if, hlookup, hle] using hrel
        · simpa using hs
      · obtain ⟨sout, he, hrel, hs, hsz⟩ := ih int_beg sth v ⟨hv, heq, htail⟩
        refine ⟨sout, ?_, ?_, hs, hsz⟩
        · simpa [numset_list_add_if_lt_monad, Bind.bind, st_ex_bind, int_beg_sub_eqn,
            hr, hp, hle] using he
        · simpa [numset_list_add_if_lt, numset_list_add_if, hlookup, hle] using hrel

/- HOL4: !int_end sth l v. v <= 0 /\ sptree_eq_list int_end sth.int_end /\ EVERY (\r. r < LENGTH sth.int_end) l ==>
    ?sthout. numset_list_add_if_gt_monad l v sth = (M_success (), sthout) /\
    sptree_eq_list (numset_list_add_if_gt l v int_end) sthout.int_end /\
    sthout = sth with int_end := sthout.int_end /\ LENGTH sthout.int_end = LENGTH sth.int_end -/
theorem numset_list_add_if_gt_monad_correct : ∀ int_end (sth : linear_scan_hidden_state) l v,
    v ≤ 0 ∧ sptree_eq_list int_end sth.int_end ∧ EVERY (fun r => r < LENGTH sth.int_end) l →
    ∃ sthout, numset_list_add_if_gt_monad l v sth = (M_success (), sthout) ∧
    sptree_eq_list (numset_list_add_if_gt l v int_end) sthout.int_end ∧
    sthout = {sth with int_end := sthout.int_end} ∧ LENGTH sthout.int_end = LENGTH sth.int_end := by
  intro int_end sth l
  induction l generalizing int_end sth with
  | nil => intro v h; exact ⟨sth, rfl, h.2.1, rfl, rfl⟩
  | cons r rs ih =>
    rintro v ⟨hv, heq, hl⟩
    have hr := hl.1
    have htail := hl.2
    have hupdate : sptree_eq_list (sptree.insert r v int_end) (LUPDATE v r sth.int_end) :=
      Aux.M12PartI.int_map_update int_end sth.int_end r v hv heq
    have hlen : LENGTH (LUPDATE v r sth.int_end) = LENGTH sth.int_end := by
      simp [Aux.LUPDATE_eq, LENGTH]
    have htail' : EVERY (fun x => x < LENGTH (LUPDATE v r sth.int_end)) rs := by
      simpa only [hlen] using htail
    have hu := ih (sptree.insert r v int_end) {sth with int_end := LUPDATE v r sth.int_end}
      v ⟨hv, hupdate, htail'⟩
    have hold := heq r hr
    by_cases hp : 0 < EL r sth.int_end
    · obtain ⟨sout, he, hrel, hs, hsz⟩ := hu
      refine ⟨sout, ?_, ?_, ?_, hsz.trans hlen⟩
      · simpa [numset_list_add_if_gt_monad, Bind.bind, st_ex_bind, int_end_sub_eqn,
          hr, hp, update_int_end_eqn] using he
      · simpa [numset_list_add_if_gt, numset_list_add_if, hold.1.mp hp] using hrel
      · simpa using hs
    · have hlookup := hold.2.mp (by omega)
      by_cases hle : EL r sth.int_end ≤ v
      · obtain ⟨sout, he, hrel, hs, hsz⟩ := hu
        refine ⟨sout, ?_, ?_, ?_, hsz.trans hlen⟩
        · simpa [numset_list_add_if_gt_monad, Bind.bind, st_ex_bind, int_end_sub_eqn,
            hr, hp, hle, update_int_end_eqn] using he
        · simpa [numset_list_add_if_gt, numset_list_add_if, hlookup, hle] using hrel
        · simpa using hs
      · obtain ⟨sout, he, hrel, hs, hsz⟩ := ih int_end sth v ⟨hv, heq, htail⟩
        refine ⟨sout, ?_, ?_, hs, hsz⟩
        · simpa [numset_list_add_if_gt_monad, Bind.bind, st_ex_bind, int_end_sub_eqn,
            hr, hp, hle] using he
        · simpa [numset_list_add_if_gt, numset_list_add_if, hlookup, hle] using hrel

/- HOL4: !ct sth live n int_beg int_end nout int_begout int_endout liveout. n <= 0 /\
    sptree_eq_list int_beg sth.int_beg /\ sptree_eq_list int_end sth.int_end /\
    get_intervals_ct_aux ct n int_beg int_end live = (nout, int_begout, int_endout, liveout) /\
    LENGTH sth.int_end = LENGTH sth.int_beg /\ (!r. in_clash_tree ct r ==> r < LENGTH sth.int_beg) /\
    (!r. r IN domain live ==> r < LENGTH sth.int_beg) ==>
    ?sthout. get_intervals_ct_monad_aux ct n live sth = (M_success (nout, liveout), sthout) /\
    sptree_eq_list int_begout sthout.int_beg /\ sptree_eq_list int_endout sthout.int_end /\
    LENGTH sthout.int_beg = LENGTH sth.int_beg /\ LENGTH sthout.int_end = LENGTH sth.int_end /\
    (!r. r IN domain liveout ==> r < LENGTH sth.int_beg) /\
    sthout = sth with <| int_beg := sthout.int_beg; int_end := sthout.int_end |> /\ nout <= 0 -/
theorem get_intervals_ct_monad_aux_correct : ∀ ct (sth : linear_scan_hidden_state) live n int_beg int_end nout int_begout int_endout liveout,
    n ≤ 0 ∧ sptree_eq_list int_beg sth.int_beg ∧ sptree_eq_list int_end sth.int_end ∧
    get_intervals_ct_aux ct n int_beg int_end live = (nout, int_begout, int_endout, liveout) ∧
    LENGTH sth.int_end = LENGTH sth.int_beg ∧ (∀ r, in_clash_tree ct r → r < LENGTH sth.int_beg) ∧
    (∀ r, sptree.domain live r → r < LENGTH sth.int_beg) →
    ∃ sthout, get_intervals_ct_monad_aux ct n live sth = (M_success (nout, liveout), sthout) ∧
    sptree_eq_list int_begout sthout.int_beg ∧ sptree_eq_list int_endout sthout.int_end ∧
    LENGTH sthout.int_beg = LENGTH sth.int_beg ∧ LENGTH sthout.int_end = LENGTH sth.int_end ∧
    (∀ r, sptree.domain liveout r → r < LENGTH sth.int_beg) ∧
    sthout = {sth with int_beg := sthout.int_beg, int_end := sthout.int_end} ∧ nout ≤ 0 := by
  intro ct
  induction ct with
  | Delta wr rd =>
    rintro sth live n b e no bo eo lo ⟨hn, hb, he, hrun, hlen, hct, hlive⟩
    simp only [get_intervals_ct_aux, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    have hw : EVERY (fun r => r < LENGTH sth.int_beg) wr :=
      (Aux.EVERY_iff _ _).mpr (fun r hr => hct r (Or.inl hr))
    obtain ⟨s1, hr1, hb1, hs1, hl1⟩ := numset_list_add_if_lt_monad_correct b sth wr n ⟨hn, hb, hw⟩
    have he1 : sptree_eq_list e s1.int_end := by rw [hs1]; exact he
    have hw1 : EVERY (fun r => r < LENGTH s1.int_end) wr := by
      rw [hs1]
      simpa only [hlen] using hw
    obtain ⟨s2, hr2, he2, hs2, hl2⟩ := numset_list_add_if_gt_monad_correct e s1 wr n ⟨hn, he1, hw1⟩
    have hrd : EVERY (fun r => r < LENGTH s2.int_end) rd := by
      apply (Aux.EVERY_iff _ _).mpr
      intro r hr
      rw [hl2, hs1]
      simpa only [hlen] using hct r (Or.inr hr)
    obtain ⟨s3, hr3, he3, hs3, hl3⟩ := numset_list_add_if_gt_monad_correct
      (numset_list_add_if_gt wr n e) s2 rd (n - 1) ⟨by omega, he2, hrd⟩
    refine ⟨s3, ?_, ?_, he3, ?_, ?_, ?_, ?_, by omega⟩
    · simp [get_intervals_ct_monad_aux, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, hr1, hr2, hr3]
    · rw [hs3, hs2]
      exact hb1
    · rw [hs3, hs2]
      exact hl1
    · rw [hl3, hl2, hs1]
    · intro r hr
      rw [Aux.M12PartI.domain_insert_list, Aux.M12PartI.domain_delete_list] at hr
      exact hr.elim (fun hr => hct r (Or.inr hr)) (fun hr => hlive r hr.1)
    · rw [hs3, hs2, hs1]
  | Set cut =>
    rintro sth live n b e no bo eo lo ⟨hn, hb, he, hrun, hlen, hct, hlive⟩
    simp only [get_intervals_ct_aux, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    have hcut : EVERY (fun r => r < LENGTH sth.int_end) (MAP Prod.fst (sptree.toAList cut)) := by
      apply (Aux.EVERY_iff _ _).mpr
      intro r hr
      rw [hlen]
      exact hct r ((misc.toAList_domain _ _).mp hr)
    obtain ⟨s, hr, he', hs, hls⟩ := numset_list_add_if_gt_monad_correct e sth _ n ⟨hn, he, hcut⟩
    refine ⟨s, ?_, ?_, he', ?_, hls, ?_, ?_, by omega⟩
    · simp [get_intervals_ct_monad_aux, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, hr]
    · rw [hs]; exact hb
    · rw [hs]
    · intro r hr
      rw [Aux.M12PartI.domain_union] at hr
      exact hr.elim (fun hr => hct r hr) (hlive r)
    · rw [hs]
  | Seq ct1 ct2 ih1 ih2 =>
    rintro sth live n b e no bo eo lo ⟨hn, hb, he, hrun, hlen, hct, hlive⟩
    rcases h2 : get_intervals_ct_aux ct2 n b e live with ⟨n2, b2, e2, l2⟩
    obtain ⟨s2, hr2, hb2, he2, hbl2, hel2, hlive2, hs2, hn2⟩ :=
      ih2 sth live n b e n2 b2 e2 l2
        ⟨hn, hb, he, h2, hlen, fun r hr => hct r (Or.inr hr), hlive⟩
    have hh : get_intervals_ct_aux ct1 n2 b2 e2 l2 = (no, bo, eo, lo) := by
      simpa only [get_intervals_ct_aux, h2] using hrun
    obtain ⟨s1, hr1, hb1, he1, hbl1, hel1, hlive1, hs1, hn1⟩ :=
      ih1 s2 l2 n2 b2 e2 no bo eo lo
        ⟨hn2, hb2, he2, hh, by rw [hel2, hbl2, hlen],
          fun r hr => by rw [hbl2]; exact hct r (Or.inl hr),
          fun r hr => by rw [hbl2]; exact hlive2 r hr⟩
    refine ⟨s1, ?_, hb1, he1, hbl1.trans hbl2, hel1.trans hel2, ?_, ?_, hn1⟩
    · simp only [get_intervals_ct_monad_aux, Bind.bind, st_ex_bind, hr2, hr1]
    · intro r hr
      rw [← hbl2]
      exact hlive1 r hr
    · rw [hs1, hs2]
  | Branch opt ct1 ct2 ih1 ih2 =>
    rintro sth live n b e no bo eo lo ⟨hn, hb, he, hrun, hlen, hct, hlive⟩
    rcases h2 : get_intervals_ct_aux ct2 n b e live with ⟨n2, b2, e2, l2⟩
    rcases h1 : get_intervals_ct_aux ct1 n2 b2 e2 live with ⟨n1, b1, e1, l1⟩
    obtain ⟨s2, hr2, hb2, he2, hbl2, hel2, hlive2, hs2, hn2⟩ :=
      ih2 sth live n b e n2 b2 e2 l2
        ⟨hn, hb, he, h2, hlen, fun r hr => hct r (Or.inr (Or.inl hr)), hlive⟩
    obtain ⟨s1, hr1, hb1, he1, hbl1, hel1, hlive1, hs1, hn1⟩ :=
      ih1 s2 live n2 b2 e2 n1 b1 e1 l1
        ⟨hn2, hb2, he2, h1, by rw [hel2, hbl2, hlen],
          fun r hr => by rw [hbl2]; exact hct r (Or.inl hr),
          fun r hr => by rw [hbl2]; exact hlive r hr⟩
    have hlunion : ∀ r, sptree.domain (sptree.union l1 l2) r → r < LENGTH sth.int_beg := by
      intro r hr
      rw [Aux.M12PartI.domain_union] at hr
      exact hr.elim (fun hr => by rw [← hbl2]; exact hlive1 r hr) (hlive2 r)
    cases opt with
    | none =>
      simp only [get_intervals_ct_aux, h2, h1, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨s1, ?_, hb1, he1, hbl1.trans hbl2, hel1.trans hel2, hlunion, ?_, hn1⟩
      · simp [get_intervals_ct_monad_aux, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, hr2, hr1]
      · rw [hs1, hs2]
    | some cut =>
      simp only [get_intervals_ct_aux, h2, h1, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
      have hcut : EVERY (fun r => r < LENGTH s1.int_end) (MAP Prod.fst (sptree.toAList cut)) := by
        apply (Aux.EVERY_iff _ _).mpr
        intro r hr
        rw [hel1, hel2, hlen]
        exact hct r (Or.inr (Or.inr ((misc.toAList_domain _ _).mp hr)))
      obtain ⟨s3, hr3, he3, hs3, hel3⟩ := numset_list_add_if_gt_monad_correct e1 s1 _ n1 ⟨hn1, he1, hcut⟩
      refine ⟨s3, ?_, ?_, he3, ?_, hel3.trans (hel1.trans hel2), ?_, ?_, by omega⟩
      · simp [get_intervals_ct_monad_aux, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, hr2, hr1, hr3]
      · rw [hs3]; exact hb1
      · rw [hs3]; exact hbl1.trans hbl2
      · intro r hr
        rw [Aux.M12PartI.domain_union] at hr
        exact hr.elim (fun hr => hct r (Or.inr (Or.inr hr))) (hlunion r)
      · rw [hs3, hs1, hs2]

/- HOL4: !ct sth n int_beg int_end.
    (!i. i < LENGTH sth.int_beg ==> 0 < EL i sth.int_beg) /\ (!i. i < LENGTH sth.int_end ==> 0 < EL i sth.int_end) /\
    get_intervals_ct ct = (n, int_beg, int_end) /\ LENGTH sth.int_end = LENGTH sth.int_beg /\
    (!r. in_clash_tree ct r ==> r < LENGTH sth.int_beg) ==>
    ?sthout. get_intervals_ct_monad ct sth = (M_success n, sthout) /\
    sptree_eq_list int_beg sthout.int_beg /\ sptree_eq_list int_end sthout.int_end /\
    LENGTH sthout.int_beg = LENGTH sth.int_beg /\ LENGTH sthout.int_end = LENGTH sth.int_end /\
    sthout = sth with <| int_beg := sthout.int_beg; int_end := sthout.int_end |> -/
theorem get_intervals_ct_monad_correct : ∀ ct (sth : linear_scan_hidden_state) n int_beg int_end,
    (∀ i, i < LENGTH sth.int_beg → 0 < EL i sth.int_beg) ∧ (∀ i, i < LENGTH sth.int_end → 0 < EL i sth.int_end) ∧
    get_intervals_ct ct = (n, int_beg, int_end) ∧ LENGTH sth.int_end = LENGTH sth.int_beg ∧
    (∀ r, in_clash_tree ct r → r < LENGTH sth.int_beg) →
    ∃ sthout, get_intervals_ct_monad ct sth = (M_success n, sthout) ∧
    sptree_eq_list int_beg sthout.int_beg ∧ sptree_eq_list int_end sthout.int_end ∧
    LENGTH sthout.int_beg = LENGTH sth.int_beg ∧ LENGTH sthout.int_end = LENGTH sth.int_end ∧
    sthout = {sth with int_beg := sthout.int_beg, int_end := sthout.int_end} := by
  rintro ct sth n int_beg int_end ⟨hb, he, hct, hlen, hbound⟩
  have hb0 : sptree_eq_list .LN sth.int_beg := by
    intro i hi
    simp [sptree.lookup, hb i hi, show ¬ EL i sth.int_beg ≤ 0 by have := hb i hi; omega]
  have he0 : sptree_eq_list .LN sth.int_end := by
    intro i hi
    simp [sptree.lookup, he i hi, show ¬ EL i sth.int_end ≤ 0 by have := he i hi; omega]
  rcases hrun : get_intervals_ct_aux ct 0 .LN .LN .LN with ⟨n0, b0, e0, live0⟩
  obtain ⟨s0, hr0, hbr0, her0, hbl0, hel0, hlive, hs0, hn0⟩ :=
    get_intervals_ct_monad_aux_correct ct sth .LN 0 .LN .LN n0 b0 e0 live0
      ⟨by omega, hb0, he0, hrun, hlen, hbound, by intro r hr; exact hr.elim⟩
  let ls := MAP Prod.fst (sptree.toAList live0)
  have hls : EVERY (fun r => r < LENGTH s0.int_beg) ls := by
    apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    rw [hbl0]
    exact hlive r ((misc.toAList_domain _ r).mp hr)
  obtain ⟨s1, hr1, hbr1, hs1, hbl1⟩ := numset_list_add_if_lt_monad_correct b0 s0 ls n0 ⟨hn0, hbr0, hls⟩
  have hls' : EVERY (fun r => r < LENGTH s1.int_end) ls := by
    rw [hs1]
    simp only
    apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    rw [hel0, hlen]
    exact hlive r ((misc.toAList_domain _ r).mp hr)
  have her1 : sptree_eq_list e0 s1.int_end := by rw [hs1]; exact her0
  obtain ⟨s2, hr2, her2, hs2, hel2⟩ := numset_list_add_if_gt_monad_correct e0 s1 ls n0 ⟨hn0, her1, hls'⟩
  have hout : (n0 - 1, numset_list_add_if_lt ls n0 b0, numset_list_add_if_gt ls n0 e0) =
      (n, int_beg, int_end) := by simpa [get_intervals_ct, hrun, ls] using hct
  rcases Prod.mk.inj hout with ⟨hn, hout⟩
  rcases Prod.mk.inj hout with ⟨hbout, heout⟩
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [get_intervals_ct_monad, Bind.bind, Pure.pure, st_ex_bind, st_ex_return,
      hr0, hr1, hr2, ls, hn]
  · rw [hs2, ← hbout]
    exact hbr1
  · rw [← heout]
    exact her2
  · rw [hs2]
    exact hbl1.trans hbl0
  · rw [hel2, hs1]
    exact hel0
  · rw [hs2, hs1, hs0]

/- HOL4: !ct r. in_clash_tree ct r <=> r IN (live_tree_registers (get_live_tree ct)) -/
theorem in_clash_tree_eq_live_tree_registers : ∀ ct r, in_clash_tree ct r ↔ live_tree_registers (get_live_tree ct) r := by
  intro ct
  induction ct with
  | Delta w r => intro x; simp [in_clash_tree, live_tree_registers, get_live_tree, UNION, LIST_TO_SET, MEM, or_comm]
  | Set names =>
    intro r
    exact (misc.toAList_domain names r).symm
  | Branch names t1 t2 ih1 ih2 =>
    intro r
    cases names with
    | none => simp [in_clash_tree, get_live_tree, live_tree_registers, UNION, ih1, ih2]
    | some names =>
      have hd : MEM r (MAP Prod.fst (sptree.toAList names)) ↔ sptree.domain names r := misc.toAList_domain names r
      change (_ ∨ _ ∨ sptree.domain names r) ↔ (MEM r (MAP Prod.fst (sptree.toAList names)) ∨ _ ∨ _)
      rw [hd, ih1, ih2]
      simp [or_assoc, or_comm, or_left_comm]
  | Seq t1 t2 ih1 ih2 => intro r; exact or_congr (ih1 r) (ih2 r)

/- HOL4: !lt live. domain (get_live_backward lt live) SUBSET domain live UNION live_tree_registers lt -/
theorem get_live_backward_in_live_tree_registers : ∀ lt live,
    SUBSET (sptree.domain (get_live_backward lt live)) (UNION (sptree.domain live) (live_tree_registers lt)) := by
  have hd : ∀ (xs : List Nat) (live : num_set) r,
      sptree.domain (numset_list_delete xs live) r → sptree.domain live r := by
    intro xs
    induction xs with
    | nil => intros; assumption
    | cons x xs ih =>
      intro live r hr
      have hh := ih (sptree.delete x live) r hr
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hh
      rw [Aux.lookup_delete] at hv
      by_cases he : r = x
      · simp [he] at hv
      · exact (Aux.domain_iff _ _).mpr ⟨v, by simpa [he] using hv⟩
  intro lt
  induction lt with
  | Writes xs => intro live r hr; exact Or.inl (hd xs live r hr)
  | Reads xs =>
    intro live r hr
    change sptree.domain (numset_list_insert xs live) r at hr
    rw [numset_list_insert_FOLDL, misc.domain_nat_set_from_list] at hr
    exact hr
  | Branch lt1 lt2 ih1 ih2 =>
    intro live r hr
    change sptree.domain (numset_list_insert _ (get_live_backward lt1 live)) r at hr
    rw [numset_list_insert_FOLDL, misc.domain_nat_set_from_list] at hr
    rcases hr with hr | hr
    · rcases ih1 live r hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
    · have hh := (misc.toAList_domain _ r).mp hr
      rw [reg_allocProof.domain_difference] at hh
      rcases ih2 live r hh.1 with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inr hr)
  | Seq lt1 lt2 ih1 ih2 =>
    intro live r hr
    rcases ih1 (get_live_backward lt2 live) r hr with hr | hr
    · rcases ih2 live r hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hr)

/- HOL4: !lt. live_tree_registers (fix_domination lt) = live_tree_registers lt -/
theorem fix_domination_live_tree_registers : ∀ lt, live_tree_registers (fix_domination lt) = live_tree_registers lt := by
  intro lt
  by_cases h : get_live_backward lt .LN = .LN
  · simp [fix_domination, h]
  · simp only [fix_domination, if_neg h, live_tree_registers]
    funext r
    apply propext
    change (MEM r (MAP Prod.fst (sptree.toAList (get_live_backward lt .LN))) ∨ live_tree_registers lt r) ↔ _
    constructor
    · intro hr
      rcases hr with hr | hr
      · have hh := get_live_backward_in_live_tree_registers lt .LN r
          ((misc.toAList_domain _ r).mp hr)
        exact hh.elim False.elim (fun h => h)
      · exact hr
    · exact Or.inr

/- HOL4: !lt n_in beg_in end_in n_out beg_out end_out.
    (!r. r IN domain beg_in ==> the 0 (lookup r beg_in) <= the 0 (lookup r end_in)) /\
    domain beg_in SUBSET domain end_in /\ (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in ==>
    (!r. r IN domain beg_out ==> the 0 (lookup r beg_out) <= the 0 (lookup r end_out)) /\ domain beg_out SUBSET domain end_out -/
theorem get_intervals_beg_less_end : ∀ lt n_in beg_in end_in n_out beg_out end_out,
    (∀ r, sptree.domain beg_in r → (sptree.lookup r beg_in).getD 0 ≤ (sptree.lookup r end_in).getD 0) ∧
    SUBSET (sptree.domain beg_in) (sptree.domain end_in) ∧ (n_out, beg_out, end_out) = get_intervals lt n_in beg_in end_in →
    (∀ r, sptree.domain beg_out r → (sptree.lookup r beg_out).getD 0 ≤ (sptree.lookup r end_out).getD 0) ∧
    SUBSET (sptree.domain beg_out) (sptree.domain end_out) := by
  have preservation : ∀ lt n b e no bo eo, Aux.M12PartI.endpoint_order b e →
      get_intervals lt n b e = (no, bo, eo) → Aux.M12PartI.endpoint_order bo eo := by
    intro lt
    induction lt with
    | Writes l =>
      intro n b e no bo eo h hr
      cases hr
      exact Aux.M12PartI.endpoint_order_writes b e l n h
    | Reads l =>
      intro n b e no bo eo h hr
      cases hr
      exact Aux.M12PartI.endpoint_order_reads b e l n h
    | Branch t1 t2 ih1 ih2 | Seq t1 t2 ih1 ih2 =>
      intro n b e no bo eo h hr
      rcases h2 : get_intervals t2 n b e with ⟨n2, b2, e2⟩
      have h' := ih2 n b e n2 b2 e2 h h2
      apply ih1 n2 b2 e2 no bo eo h'
      simpa only [get_intervals, h2] using hr
  rintro lt n b e no bo eo ⟨h, hsub, hr⟩
  have hin : Aux.M12PartI.endpoint_order b e := by
    intro r v hv
    have hd := (Aux.domain_iff _ _).mpr ⟨v, hv⟩
    obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).mp (hsub r hd)
    exact ⟨w, hw, by simpa [hv, hw] using h r hd⟩
  have hout := preservation lt n b e no bo eo hin hr.symm
  constructor
  · intro r hd
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hd
    obtain ⟨w, hw, hle⟩ := hout r v hv
    simpa [hv, hw] using hle
  · intro r hd
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hd
    obtain ⟨w, hw, _⟩ := hout r v hv
    exact (Aux.domain_iff _ _).mpr ⟨w, hw⟩

/- HOL4: !k moves ct forced.
    (!i. i < LENGTH sth.int_beg ==> 0 < EL i sth.int_beg) /\ (!i. i < LENGTH sth.int_end ==> 0 < EL i sth.int_end) /\
    LENGTH sth.int_end = LENGTH sth.int_beg /\ (!r. MEM r reglist_unsorted <=> in_clash_tree ct r) /\
    (!r. in_clash_tree ct r ==> r < LENGTH sth.int_beg) /\ EVERY (\r1,r2. in_clash_tree ct r1 /\ in_clash_tree ct r2) forced /\
    EVERY (\r1,r2. r1 < LENGTH sth.colors /\ r2 < LENGTH sth.colors) (MAP SND moves) /\
    LENGTH reglist_unsorted <= LENGTH sth.sorted_regs /\ LENGTH moves <= LENGTH sth.sorted_moves /\
    LENGTH sth.colors = LENGTH sth.int_beg /\ LENGTH sth.int_end = LENGTH sth.int_beg /\ ALL_DISTINCT reglist_unsorted ==>
    ?sthout livein flivein. do get_intervals_ct_monad ct; linear_reg_alloc_intervals k forced moves reglist_unsorted; od sth = (M_success (), sthout) /\
    check_clash_tree (\r. EL r sthout.colors) ct LN LN = SOME (livein, flivein) /\
    (!r. in_clash_tree ct r ==> if is_phy_var r then EL r sthout.colors = r DIV 2 else if is_stack_var r then k <= EL r sthout.colors else T) /\
    EVERY (\r1,r2. EL r1 sthout.colors = EL r2 sthout.colors ==> r1 = r2) forced /\ LENGTH sthout.colors = LENGTH sth.colors -/
theorem linear_reg_alloc_without_renaming_correct (sth : linear_scan_hidden_state) (reglist_unsorted : List Nat) : ∀ k moves ct forced,
    (∀ i, i < LENGTH sth.int_beg → 0 < EL i sth.int_beg) ∧ (∀ i, i < LENGTH sth.int_end → 0 < EL i sth.int_end) ∧
    LENGTH sth.int_end = LENGTH sth.int_beg ∧ (∀ r, MEM r reglist_unsorted ↔ in_clash_tree ct r) ∧
    (∀ r, in_clash_tree ct r → r < LENGTH sth.int_beg) ∧ EVERY (fun p => in_clash_tree ct p.1 ∧ in_clash_tree ct p.2) forced ∧
    EVERY (fun p => p.1 < LENGTH sth.colors ∧ p.2 < LENGTH sth.colors) (MAP Prod.snd moves) ∧
    LENGTH reglist_unsorted ≤ LENGTH sth.sorted_regs ∧ LENGTH moves ≤ LENGTH sth.sorted_moves ∧
    LENGTH sth.colors = LENGTH sth.int_beg ∧ LENGTH sth.int_end = LENGTH sth.int_beg ∧ ALL_DISTINCT reglist_unsorted →
    ∃ sthout livein flivein,
    st_ex_bind (get_intervals_ct_monad ct) (fun _ => linear_reg_alloc_intervals k forced moves reglist_unsorted) sth = (M_success (), sthout) ∧
    check_clash_tree (fun r => EL r sthout.colors) ct .LN .LN = some (livein, flivein) ∧
    (∀ r, in_clash_tree ct r → if is_phy_var r then EL r sthout.colors = r / 2 else if is_stack_var r then k ≤ EL r sthout.colors else True) ∧
    EVERY (fun p => EL p.1 sthout.colors = EL p.2 sthout.colors → p.1 = p.2) forced ∧ LENGTH sthout.colors = LENGTH sth.colors := by
  rintro k moves ct forced ⟨hbinit, heinit, hlen, hmem, hbound, hf, hm, hregs, hmoves, hcolors, _, hd⟩
  rcases hct : get_intervals_ct ct with ⟨n, b, e⟩
  obtain ⟨s0, hr0, hb0, he0, hbl0, hel0, hs0⟩ :=
    get_intervals_ct_monad_correct ct sth n b e ⟨hbinit, heinit, hct, hlen, hbound⟩
  have hc0 : s0.colors = sth.colors := by rw [hs0]
  have hsr0 : s0.sorted_regs = sth.sorted_regs := by rw [hs0]
  have hsm0 : s0.sorted_moves = sth.sorted_moves := by rw [hs0]
  rcases hpure : get_intervals (fix_domination (get_live_tree ct)) 0 .LN .LN with ⟨np, bp, ep⟩
  have hlookup := get_intervals_ct_eq ct b bp e ep n np ⟨hct.symm, hpure.symm⟩
  have hdom := get_intervals_domain_eq_live_tree_registers (get_live_tree ct) np bp ep hpure.symm
  rw [fix_domination_live_tree_registers] at hdom
  have hdb : ∀ r, sptree.domain bp r ↔ in_clash_tree ct r := by
    intro r
    rw [hdom.1]
    exact (in_clash_tree_eq_live_tree_registers ct r).symm
  have hde : ∀ r, sptree.domain ep r ↔ in_clash_tree ct r := by
    intro r
    rw [hdom.2]
    exact (in_clash_tree_eq_live_tree_registers ct r).symm
  have hval : ∀ r, in_clash_tree ct r →
      sptree.lookup r bp = some (EL r s0.int_beg) ∧ sptree.lookup r ep = some (EL r s0.int_end) := by
    intro r hr
    have hbr : r < LENGTH s0.int_beg := by rw [hbl0]; exact hbound r hr
    have her : r < LENGTH s0.int_end := by rw [hel0, hlen]; exact hbound r hr
    have hb := hb0 r hbr
    have he := he0 r her
    have hbpos : ¬ 0 < EL r s0.int_beg := by
      intro hpos
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp ((hdb r).mpr hr)
      rw [← hlookup.1 r, hb.1.mp hpos] at hv
      contradiction
    have hepos : ¬ 0 < EL r s0.int_end := by
      intro hpos
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp ((hde r).mpr hr)
      rw [← hlookup.2 r, he.1.mp hpos] at hv
      contradiction
    exact ⟨(hlookup.1 r).symm.trans (hb.2.mp (by omega)),
      (hlookup.2 r).symm.trans (he.2.mp (by omega))⟩
  have horder := (get_intervals_beg_less_end (fix_domination (get_live_tree ct)) 0 .LN .LN np bp ep
    ⟨by intro r hr; exact hr.elim, by intro r hr; exact hr.elim, hpure.symm⟩).1
  have hintervals : EVERY (fun r => EL r s0.int_beg ≤ EL r s0.int_end) reglist_unsorted := by
    apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    have hrr := (hmem r).mp hr
    have hv := hval r hrr
    simpa [hv.1, hv.2] using horder r ((hdb r).mpr hrr)
  have hregs0 : EVERY (fun r => r < LENGTH s0.colors) reglist_unsorted := by
    apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    rw [hc0, hcolors]
    exact hbound r ((hmem r).mp hr)
  have hbegs0 : EVERY (fun r => r < LENGTH s0.int_beg) reglist_unsorted := by
    simpa only [hbl0, hc0, hcolors] using hregs0
  obtain ⟨sout, hr, hnonoverlap, hconv, hforced, hsize⟩ :=
    linear_reg_alloc_intervals_correct k forced moves reglist_unsorted s0
      ⟨by simpa only [Aux.EVERY_iff] using
          (fun p hp => ⟨(hmem p.1).mpr ((Aux.EVERY_iff _ _).mp hf p hp).1,
            (hmem p.2).mpr ((Aux.EVERY_iff _ _).mp hf p hp).2⟩),
        by simpa only [hc0] using hm, hregs0, hintervals, hd, hbegs0,
        by rw [hc0, hbl0, hcolors], by rw [hel0, hbl0, hlen],
        by rw [hsr0]; exact hregs, by rw [hsm0]; exact hmoves⟩
  have hcheck : check_intervals (fun r => EL r sout.colors) bp ep := by
    intro r1 r2 hr1 hr2 hi heq
    have ht1 := (hdb r1).mp hr1
    have ht2 := (hdb r2).mp hr2
    apply hnonoverlap r1 r2 ⟨(hmem r1).mpr ht1, (hmem r2).mpr ht2, ?_, heq⟩
    simpa only [(hval r1 ht1).1, (hval r1 ht1).2,
      (hval r2 ht2).1, (hval r2 ht2).2, THE] using hi
  obtain ⟨l1, f1, hl1⟩ := check_intervals_check_live_tree (get_live_tree ct) np bp ep
    (fun r => EL r sout.colors) ⟨hpure.symm, hcheck⟩
  obtain ⟨l2, f2, hl2⟩ := fix_domination_check_live_tree _ _ _ _ hl1
  obtain ⟨li, fi, hli⟩ := get_live_tree_correct_LN _ ct _ _ hl2
  refine ⟨sout, li, fi, ?_, hli, ?_, hforced, ?_⟩
  · simp [st_ex_bind, hr0, hr]
  · intro r hr
    exact (Aux.EVERY_iff _ _).mp hconv r ((hmem r).mpr hr)
  · rw [hsize, hc0]

/- HOL4: !(cutset:num_set) livein flivein f.
    (!r. r IN bijdom ==> (appbij r) IN bijcodom /\ appinvbij (appbij r) = r) /\
    (!r. r IN bijcodom ==> (appinvbij r) IN bijdom /\ appbij (appinvbij r) = r) /\ domain cutset SUBSET bijdom /\
    check_col f (foldi (\r _ acc. insert (appbij r) () acc) 0 LN cutset) = SOME (livein, flivein) ==>
    ?livein' flivein'. check_col (\r. f (appbij r)) cutset = SOME (livein', flivein') /\ domain livein' = IMAGE appinvbij (domain livein) -/
theorem check_col_apply_bijection (bijdom bijcodom : HOL.set Nat) (appbij appinvbij : Nat → Nat) : ∀ (cutset : num_set) livein flivein f,
    (∀ r, bijdom r → bijcodom (appbij r) ∧ appinvbij (appbij r) = r) ∧
    (∀ r, bijcodom r → bijdom (appinvbij r) ∧ appbij (appinvbij r) = r) ∧ SUBSET (sptree.domain cutset) bijdom ∧
    check_col f (sptree.foldi (fun r _ acc => sptree.insert (appbij r) () acc) 0 .LN cutset) = some (livein, flivein) →
    ∃ livein' flivein', check_col (fun r => f (appbij r)) cutset = some (livein', flivein') ∧
    sptree.domain livein' = IMAGE appinvbij (sptree.domain livein) := by
  rintro cutset livein flivein f ⟨hb, hi, hsub, he⟩
  let mapped := sptree.foldi (fun r (_ : Unit) acc => sptree.insert (appbij r) () acc) 0 .LN cutset
  have hlive : livein = mapped := by
    unfold check_col at he
    dsimp only at he
    split at he
    · exact (Prod.mk.inj (Option.some.inj he)).1.symm
    · contradiction
  have hdom : sptree.domain livein = IMAGE appbij (sptree.domain cutset) := by
    rw [hlive]
    exact Aux.M12PartI.domain_foldi_insert cutset appbij
  have hinj := (check_col_output f mapped livein flivein he).2
  have hinj' : INJ (fun r => f (appbij r)) (sptree.domain cutset) UNIV := by
    refine ⟨fun _ _ => trivial, ?_⟩
    intro a b ha hc hab
    have hma : sptree.domain livein (appbij a) := by rw [hdom]; exact ⟨a, rfl, ha⟩
    have hmb : sptree.domain livein (appbij b) := by rw [hdom]; exact ⟨b, rfl, hc⟩
    have hh := hinj.2 _ _ hma hmb hab
    have hia := (hb a (hsub a ha)).2
    have hib := (hb b (hsub b hc)).2
    rw [← hia, ← hib, hh]
  obtain ⟨flive, hcheck⟩ := check_col_success (fun r => f (appbij r)) cutset hinj'
  refine ⟨cutset, flive, hcheck, ?_⟩
  rw [hdom]
  funext r
  apply propext
  constructor
  · intro hr
    exact ⟨appbij r, (hb r (hsub r hr)).2.symm, r, rfl, hr⟩
  · rintro ⟨r', hr', r0, heq, hr0⟩
    subst r'
    rw [(hb r0 (hsub r0 hr0)).2] at hr'
    exact hr' ▸ hr0

/- HOL4: !l live flive live' flive' livein flivein.
    (!r. r IN bijdom ==> (appbij r) IN bijcodom /\ appinvbij (appbij r) = r) /\
    (!r. r IN bijcodom ==> (appinvbij r) IN bijdom /\ appbij (appinvbij r) = r) /\
    (set l) SUBSET bijdom /\ (domain live) SUBSET bijcodom /\ domain flive = IMAGE f (domain live) /\
    domain flive' = IMAGE (f o appbij) (domain live') /\ domain live' = IMAGE appinvbij (domain live) /\
    INJ f (domain live) UNIV /\ check_partial_col f (MAP appbij l) live flive = SOME (livein, flivein) ==>
    ?livein' flivein'. check_partial_col (\r. f (appbij r)) l live' flive' = SOME (livein', flivein') /\
    domain livein' = IMAGE appinvbij (domain livein) -/
theorem check_partial_col_apply_bijection (bijdom bijcodom : HOL.set Nat) (appbij appinvbij f : Nat → Nat) :
    ∀ l live flive live' flive' livein flivein,
    (∀ r, bijdom r → bijcodom (appbij r) ∧ appinvbij (appbij r) = r) ∧
    (∀ r, bijcodom r → bijdom (appinvbij r) ∧ appbij (appinvbij r) = r) ∧
    SUBSET (LIST_TO_SET l) bijdom ∧ SUBSET (sptree.domain live) bijcodom ∧ sptree.domain flive = IMAGE f (sptree.domain live) ∧
    sptree.domain flive' = IMAGE (f ∘ appbij) (sptree.domain live') ∧ sptree.domain live' = IMAGE appinvbij (sptree.domain live) ∧
    INJ f (sptree.domain live) UNIV ∧ check_partial_col f (MAP appbij l) live flive = some (livein, flivein) →
    ∃ livein' flivein', check_partial_col (fun r => f (appbij r)) l live' flive' = some (livein', flivein') ∧
    sptree.domain livein' = IMAGE appinvbij (sptree.domain livein) := by
  rintro l live flive live' flive' livein flivein ⟨hb, hi, hl, hs, hf, hf', hd, hinj, he⟩
  have hin := Aux.M12PartI.partial_col_inj f (MAP appbij l) live flive livein flivein hf hinj he
  have hback : ∀ r, sptree.domain live' r → bijdom r ∧ sptree.domain live (appbij r) := by
    intro r hr
    rw [hd] at hr
    obtain ⟨x, rfl, hx⟩ := hr
    exact ⟨(hi x (hs x hx)).1, by simpa [(hi x (hs x hx)).2] using hx⟩
  have hj : INJ (fun r => f (appbij r)) (UNION (LIST_TO_SET l) (sptree.domain live')) UNIV := by
    refine ⟨fun _ _ => trivial, ?_⟩
    intro a b ha hc heq
    have ha' : bijdom a ∧ UNION (LIST_TO_SET (MAP appbij l)) (sptree.domain live) (appbij a) := by
      rcases ha with ha | ha
      · exact ⟨hl a ha, Or.inl (by exact List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
      · exact ⟨(hback a ha).1, Or.inr (hback a ha).2⟩
    have hc' : bijdom b ∧ UNION (LIST_TO_SET (MAP appbij l)) (sptree.domain live) (appbij b) := by
      rcases hc with hc | hc
      · exact ⟨hl b hc, Or.inl (by exact List.mem_map.mpr ⟨b, hc, rfl⟩)⟩
      · exact ⟨(hback b hc).1, Or.inr (hback b hc).2⟩
    have hh := hin.2 _ _ ha'.2 hc'.2 heq
    rw [← (hb a ha'.1).2, ← (hb b hc'.1).2, hh]
  obtain ⟨lin, flin, hcheck⟩ := Aux.M12PartI.partial_col_success
    (fun r => f (appbij r)) l live' flive' hf' hj
  refine ⟨lin, flin, hcheck, ?_⟩
  rw [Aux.M12PartI.partial_col_domain _ _ _ _ _ _ hcheck,
    Aux.M12PartI.partial_col_domain _ _ _ _ _ _ he, hd]
  funext r
  apply propext
  constructor
  · rintro (hr | ⟨x, hx, hsx⟩)
    · exact ⟨appbij r, (hb r (hl r hr)).2.symm,
        Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩
    · exact ⟨x, hx, Or.inr hsx⟩
  · rintro ⟨x, hx, hxl | hxs⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxl
      rw [(hb y (hl y hy)).2] at hx
      exact Or.inl (hx ▸ hy)
    · exact Or.inr ⟨x, hx, hxs⟩

/- HOL4: !ct live flive livein flivein. check_clash_tree f ct live flive = SOME (livein, flivein) ==>
    domain livein SUBSET domain live UNION in_clash_tree ct -/
theorem check_clash_tree_output_subset (f : Nat → Nat) : ∀ ct live flive livein flivein,
    check_clash_tree f ct live flive = some (livein, flivein) →
    SUBSET (sptree.domain livein) (UNION (sptree.domain live) (in_clash_tree ct)) := by
  intro ct live flive livein flivein h
  exact reg_allocProof.check_clash_tree_domain ct f live flive livein flivein h

/- HOL4: !s bij. domain (foldi (λr _ acc. insert (the 0 (lookup r bij)) () acc) 0 LN s) =
    IMAGE (\r. the 0n (lookup r bij)) (domain s) -/
theorem domain_apply_bij_set {α : Type} : ∀ (s : spt α) (bij : spt Nat),
    sptree.domain (sptree.foldi (fun r _ acc => sptree.insert ((sptree.lookup r bij).getD 0) () acc) 0 .LN s) =
    IMAGE (fun r => (sptree.lookup r bij).getD 0) (sptree.domain s) := by
  intro s bij
  rw [Aux.M12PartI.foldi_eq_foldl_keys]
  let f := fun r => (sptree.lookup r bij).getD 0
  have hf := misc.domain_nat_set_from_list
    (MAP f (REVERSE (MAP Prod.fst (sptree.toAList s)))) .LN
  simp only [FOLDL, MAP, List.foldl_map] at hf
  rw [hf]
  funext c
  apply propext
  change (False ∨ _) ↔ ∃ r, c = f r ∧ sptree.domain s r
  simp only [false_or, LIST_TO_SET, List.mem_map, REVERSE, List.mem_reverse]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, he.symm, (misc.toAList_domain s r).mp (List.mem_map.mpr hr)⟩
  · rintro ⟨r, he, hr⟩
    exact ⟨r, List.mem_map.mp ((misc.toAList_domain s r).mpr hr), he.symm⟩

/- HOL4: !bij ct. in_clash_tree ct SUBSET domain bij ==>
    in_clash_tree (apply_bij_on_clash_tree ct bij) = IMAGE (\r. the 0n (lookup r bij)) (in_clash_tree ct) -/
theorem in_clash_tree_apply_bij : ∀ bij ct, SUBSET (in_clash_tree ct) (sptree.domain bij) →
    in_clash_tree (apply_bij_on_clash_tree ct bij) = IMAGE (fun r => (sptree.lookup r bij).getD 0) (in_clash_tree ct) := by
  intro bij
  have hall : ∀ ct, in_clash_tree (apply_bij_on_clash_tree ct bij) =
      IMAGE (fun r => (sptree.lookup r bij).getD 0) (in_clash_tree ct) := by
    intro ct
    induction ct with
    | Delta w r =>
      funext x
      simp [apply_bij_on_clash_tree, in_clash_tree, IMAGE, MAP, MEM,
        and_or_left, exists_or, eq_comm, and_comm]
      simp only [or_and_right, exists_or]
    | Set names => exact domain_apply_bij_set names bij
    | Seq t1 t2 ih1 ih2 =>
      simp only [apply_bij_on_clash_tree, in_clash_tree_set_eq.2.2.2, ih1, ih2]
      funext x
      simp [IMAGE, UNION, and_or_left, exists_or]
    | Branch names t1 t2 ih1 ih2 =>
      cases names with
      | none =>
        simp only [apply_bij_on_clash_tree, Option.map_none,
          in_clash_tree_set_eq.2.2.1, ih1, ih2]
        funext x
        simp [IMAGE, UNION, and_or_left, exists_or]
      | some names =>
        simp only [apply_bij_on_clash_tree, Option.map_some,
          in_clash_tree_set_eq.2.2.1, domain_apply_bij_set, ih1, ih2]
        funext x
        simp [IMAGE, UNION, and_or_left, exists_or, or_assoc]
  intro ct _h
  exact hall ct

/- HOL4: !bij invbij f ct live flive live' flive' livein flivein.
    sp_inverts bij invbij /\ sp_inverts invbij bij /\ in_clash_tree ct SUBSET domain bij /\ domain live SUBSET domain invbij /\
    domain flive = IMAGE f (domain live) /\ domain flive' = IMAGE (\r. f (the 0n (lookup r bij))) (domain live') /\
    domain live' = IMAGE (\r. the 0n (lookup r invbij)) (domain live) /\ INJ f (domain live) UNIV /\
    check_clash_tree f (apply_bij_on_clash_tree ct bij) live flive = SOME (livein, flivein) ==>
    ?livein' flivein'. check_clash_tree (\r. f (the 0n (lookup r bij))) ct live' flive' = SOME (livein', flivein') /\
    domain livein' = IMAGE (\r. the 0n (lookup r invbij)) (domain livein) -/
theorem check_clash_tree_apply_bijection : ∀ bij invbij f ct live flive live' flive' livein flivein,
    sp_inverts bij invbij ∧ sp_inverts invbij bij ∧ SUBSET (in_clash_tree ct) (sptree.domain bij) ∧ SUBSET (sptree.domain live) (sptree.domain invbij) ∧
    sptree.domain flive = IMAGE f (sptree.domain live) ∧
    sptree.domain flive' = IMAGE (fun r => f ((sptree.lookup r bij).getD 0)) (sptree.domain live') ∧
    sptree.domain live' = IMAGE (fun r => (sptree.lookup r invbij).getD 0) (sptree.domain live) ∧ INJ f (sptree.domain live) UNIV ∧
    check_clash_tree f (apply_bij_on_clash_tree ct bij) live flive = some (livein, flivein) →
    ∃ livein' flivein', check_clash_tree (fun r => f ((sptree.lookup r bij).getD 0)) ct live' flive' = some (livein', flivein') ∧
    sptree.domain livein' = IMAGE (fun r => (sptree.lookup r invbij).getD 0) (sptree.domain livein) := by
  intro bij invbij f ct
  let B := fun r => (sptree.lookup r bij).getD 0
  let I := fun r => (sptree.lookup r invbij).getD 0
  have hbfun : sp_inverts bij invbij → ∀ r, sptree.domain bij r →
      sptree.domain invbij (B r) ∧ I (B r) = r := by
    intro hb r hr
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hr
    have hi := hb r v hv
    exact ⟨by simpa [B, hv] using (Aux.domain_iff invbij v).mpr ⟨r, hi⟩, by simp [B, I, hv, hi]⟩
  have hifun : sp_inverts invbij bij → ∀ r, sptree.domain invbij r →
      sptree.domain bij (I r) ∧ B (I r) = r := by
    intro hi r hr
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hr
    have hb := hi r v hv
    exact ⟨by simpa [I, hv] using (Aux.domain_iff bij v).mpr ⟨r, hb⟩, by simp [B, I, hv, hb]⟩
  have hdomout : ∀ t li fi lo fo, SUBSET (in_clash_tree t) (sptree.domain bij) →
      SUBSET (sptree.domain li) (sptree.domain invbij) → sp_inverts bij invbij →
      check_clash_tree f (apply_bij_on_clash_tree t bij) li fi = some (lo, fo) →
      SUBSET (sptree.domain lo) (sptree.domain invbij) := by
    intro t li fi lo fo ht hl hb he r hr
    rcases check_clash_tree_output_subset f _ _ _ _ _ he r hr with hr | hr
    · exact hl r hr
    · rw [in_clash_tree_apply_bij bij t ht] at hr
      obtain ⟨x, rfl, hx⟩ := hr
      exact (hbfun hb x (ht x hx)).1
  have hpull : ∀ (li li' : num_set), sp_inverts invbij bij →
      SUBSET (sptree.domain li) (sptree.domain invbij) → sptree.domain li' = IMAGE I (sptree.domain li) →
      ∀ r, sptree.domain li' r → sptree.domain bij r ∧ sptree.domain li (B r) := by
    intro li li' hi hl hd r hr
    rw [hd] at hr
    obtain ⟨x, rfl, hx⟩ := hr
    exact ⟨(hifun hi x (hl x hx)).1, by simpa only [(hifun hi x (hl x hx)).2] using hx⟩
  induction ct with
  | Delta w rd =>
    rintro li fi li' fi' lo fo ⟨hb, hi, ht, hl, hf, hf', hd, hinj, he⟩
    have hw : SUBSET (LIST_TO_SET w) (sptree.domain bij) := fun r hr => ht r (Or.inl hr)
    have hrd : SUBSET (LIST_TO_SET rd) (sptree.domain bij) := fun r hr => ht r (Or.inr hr)
    have hinj' : INJ (fun r => f (B r)) (sptree.domain li') UNIV := by
      refine ⟨fun _ _ => trivial, ?_⟩
      intro a b ha hb' heq
      have ha' := hpull li li' hi hl hd a ha
      have hb' := hpull li li' hi hl hd b hb'
      have hh := hinj.2 _ _ ha'.2 hb'.2 heq
      rw [← (hbfun hb a ha'.1).2, ← (hbfun hb b hb'.1).2, hh]
    simp only [apply_bij_on_clash_tree, check_clash_tree] at he
    cases hcw : check_partial_col f (MAP (fun r => (sptree.lookup r bij).getD 0) w) li fi with
    | none => simp only [hcw] at he; contradiction
    | some p =>
      rcases p with ⟨wli, wfi⟩
      obtain ⟨wli', wfi', hcw', _⟩ := check_partial_col_apply_bijection
        (sptree.domain bij) (sptree.domain invbij) B I f w li fi li' fi' wli wfi
          ⟨hbfun hb, hifun hi, hw, hl, hf, hf', hd, hinj, hcw⟩
      simp only [B] at hcw'
      have hdelsub : SUBSET (sptree.domain (numset_list_delete (MAP B w) li)) (sptree.domain invbij) := by
        rw [Aux.M12PartI.domain_delete_list]; exact fun r hr => hl r hr.1
      have hdelinj : INJ f (sptree.domain (numset_list_delete (MAP B w) li)) UNIV := by
        rw [Aux.M12PartI.domain_delete_list]
        exact ⟨fun _ _ => trivial, fun a b ha hb he => hinj.2 a b ha.1 hb.1 he⟩
      have hdeldom : sptree.domain (numset_list_delete w li') = IMAGE I (sptree.domain (numset_list_delete (MAP B w) li)) := by
        rw [Aux.M12PartI.domain_delete_list, Aux.M12PartI.domain_delete_list, hd]
        funext x
        apply propext
        constructor
        · rintro ⟨⟨y, hxy, hy⟩, hn⟩
          refine ⟨y, hxy, hy, ?_⟩
          rintro hmem
          obtain ⟨z, hz, hyz⟩ := List.mem_map.mp hmem
          have hzy : I y = z := by rw [← hyz]; exact (hbfun hb z (hw z hz)).2
          apply hn
          change MEM x w
          change x = I y at hxy
          rw [hxy, hzy]
          exact hz
        · rintro ⟨y, hxy, hy, hn⟩
          refine ⟨⟨y, hxy, hy⟩, ?_⟩
          intro hxw
          apply hn
          exact List.mem_map.mpr ⟨x, hxw, by rw [hxy, (hifun hi y (hl y hy)).2]⟩
      have hfdel := numset_list_delete_IMAGE f (MAP B w) li fi (wli, wfi) hf hinj hcw
      have hfdel' := numset_list_delete_IMAGE (fun r => f (B r)) w li' fi' (wli', wfi') hf' hinj' hcw'
      have he' : check_partial_col f (MAP B rd) (numset_list_delete (MAP B w) li)
          (numset_list_delete (MAP f (MAP B w)) fi) = some (lo, fo) := by simpa only [hcw] using he
      obtain ⟨lo', fo', hout, hdo⟩ := check_partial_col_apply_bijection
        (sptree.domain bij) (sptree.domain invbij) B I f rd _ _ _ _ lo fo
          ⟨hbfun hb, hifun hi, hrd, hdelsub, hfdel, hfdel', hdeldom, hdelinj, he'⟩
      exact ⟨lo', fo', by simpa only [check_clash_tree, hcw'] using hout, hdo⟩
  | Set names =>
    rintro li fi li' fi' lo fo ⟨hb, hi, ht, _, _, _, _, _, he⟩
    exact check_col_apply_bijection (sptree.domain bij) (sptree.domain invbij) B I names lo fo f
      ⟨hbfun hb, hifun hi, ht, he⟩
  | Seq t1 t2 ih1 ih2 =>
    rintro li fi li' fi' lo fo ⟨hb, hi, ht, hl, hf, hf', hd, hinj, he⟩
    have ht1 : SUBSET (in_clash_tree t1) (sptree.domain bij) := fun r hr => ht r (Or.inl hr)
    have ht2 : SUBSET (in_clash_tree t2) (sptree.domain bij) := fun r hr => ht r (Or.inr hr)
    simp only [apply_bij_on_clash_tree, check_clash_tree] at he
    cases h2 : check_clash_tree f (apply_bij_on_clash_tree t2 bij) li fi with
    | none => simp only [h2] at he; contradiction
    | some p =>
      rcases p with ⟨l2, f2⟩
      obtain ⟨l2', f2', h2', hd2⟩ := ih2 li fi li' fi' l2 f2 ⟨hb, hi, ht2, hl, hf, hf', hd, hinj, h2⟩
      have hinj' : INJ (fun r => f (B r)) (sptree.domain li') UNIV := by
        refine ⟨fun _ _ => trivial, ?_⟩
        intro a b ha hb' heq
        have ha' := hpull li li' hi hl hd a ha
        have hb' := hpull li li' hi hl hd b hb'
        have hh := hinj.2 _ _ ha'.2 hb'.2 heq
        rw [← (hbfun hb a ha'.1).2, ← (hbfun hb b hb'.1).2, hh]
      have hf2 := check_clash_tree_output f _ li fi l2 f2 ⟨hf, hinj, h2⟩
      have hf2' := check_clash_tree_output (fun r => f (B r)) t2 li' fi' l2' f2' ⟨hf', hinj', h2'⟩
      obtain ⟨lo', fo', hout, hdo⟩ := ih1 l2 f2 l2' f2' lo fo
        ⟨hb, hi, ht1, hdomout t2 li fi l2 f2 ht2 hl hb h2, hf2.1, hf2'.1, hd2, hf2.2, by simpa only [h2] using he⟩
      exact ⟨lo', fo', by simpa only [check_clash_tree, h2'] using hout, hdo⟩
  | Branch names t1 t2 ih1 ih2 =>
    rintro li fi li' fi' lo fo ⟨hb, hi, ht, hl, hf, hf', hd, hinj, he⟩
    have ht1 : SUBSET (in_clash_tree t1) (sptree.domain bij) := by
      intro r hr; apply ht r; cases names <;> exact Or.inl hr
    have ht2 : SUBSET (in_clash_tree t2) (sptree.domain bij) := by
      intro r hr; apply ht r; cases names <;> exact Or.inr (Or.inl hr)
    have hinj' : INJ (fun r => f (B r)) (sptree.domain li') UNIV := by
      refine ⟨fun _ _ => trivial, ?_⟩
      intro a b ha hb' heq
      have ha' := hpull li li' hi hl hd a ha
      have hb' := hpull li li' hi hl hd b hb'
      have hh := hinj.2 _ _ ha'.2 hb'.2 heq
      rw [← (hbfun hb a ha'.1).2, ← (hbfun hb b hb'.1).2, hh]
    simp only [apply_bij_on_clash_tree, check_clash_tree] at he
    cases h1 : check_clash_tree f (apply_bij_on_clash_tree t1 bij) li fi with
    | none => simp only [h1] at he; contradiction
    | some p1 =>
      rcases p1 with ⟨l1, f1⟩
      cases h2 : check_clash_tree f (apply_bij_on_clash_tree t2 bij) li fi with
      | none => simp only [h1, h2] at he; contradiction
      | some p2 =>
        rcases p2 with ⟨l2, f2⟩
        obtain ⟨l1', f1', h1', hd1⟩ := ih1 li fi li' fi' l1 f1 ⟨hb, hi, ht1, hl, hf, hf', hd, hinj, h1⟩
        obtain ⟨l2', f2', h2', hd2⟩ := ih2 li fi li' fi' l2 f2 ⟨hb, hi, ht2, hl, hf, hf', hd, hinj, h2⟩
        cases names with
        | some names =>
          obtain ⟨lo', fo', hout, hdo⟩ := check_col_apply_bijection (sptree.domain bij) (sptree.domain invbij) B I names lo fo f
            ⟨hbfun hb, hifun hi, fun r hr => ht r (Or.inr (Or.inr hr)), by simpa only [h1, h2, Option.map_some] using he⟩
          exact ⟨lo', fo', by simpa only [check_clash_tree, h1', h2'] using hout, hdo⟩
        | none =>
          have hex : check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference l2 l1))) l1 f1 = some (lo, fo) := by
            simpa only [h1, h2, Option.map_none] using he
          have hf1 := check_clash_tree_output f _ li fi l1 f1 ⟨hf, hinj, h1⟩
          have hf1' := check_clash_tree_output (fun r => f (B r)) t1 li' fi' l1' f1' ⟨hf', hinj', h1'⟩
          have hin := Aux.M12PartI.partial_col_inj f _ l1 f1 lo fo hf1.1 hf1.2 hex
          rw [branch_domain] at hin
          have hp1 := hpull l1 l1' hi (hdomout t1 li fi l1 f1 ht1 hl hb h1) hd1
          have hp2 := hpull l2 l2' hi (hdomout t2 li fi l2 f2 ht2 hl hb h2) hd2
          have hin' : INJ (fun r => f (B r)) (UNION (sptree.domain l1') (sptree.domain l2')) UNIV := by
            refine ⟨fun _ _ => trivial, ?_⟩
            intro a b ha hb' heq
            have ha' : sptree.domain bij a ∧ UNION (sptree.domain l1) (sptree.domain l2) (B a) :=
              ha.elim (fun h => ⟨(hp1 a h).1, Or.inl (hp1 a h).2⟩) (fun h => ⟨(hp2 a h).1, Or.inr (hp2 a h).2⟩)
            have hb' : sptree.domain bij b ∧ UNION (sptree.domain l1) (sptree.domain l2) (B b) :=
              hb'.elim (fun h => ⟨(hp1 b h).1, Or.inl (hp1 b h).2⟩) (fun h => ⟨(hp2 b h).1, Or.inr (hp2 b h).2⟩)
            have hh := hin.2 _ _ ha'.2 hb'.2 heq
            rw [← (hbfun hb a ha'.1).2, ← (hbfun hb b hb'.1).2, hh]
          obtain ⟨lo', fo', hout⟩ := Aux.M12PartI.partial_col_success (fun r => f (B r))
            (MAP Prod.fst (sptree.toAList (sptree.difference l2' l1'))) l1' f1' hf1'.1
              (by rw [branch_domain]; exact hin')
          refine ⟨lo', fo', by simpa only [check_clash_tree, h1', h2'] using hout, ?_⟩
          rw [check_partial_col_branch_domain _ _ _ _ _ _ hout, check_partial_col_branch_domain _ _ _ _ _ _ hex, hd1, hd2]
          funext r
          simp [IMAGE, UNION, and_or_left, exists_or]

/- HOL4: !bij invbij sth l acc. sp_inverts bij invbij /\ sp_inverts invbij bij /\
    EVERY (\r. r IN domain invbij) l /\ EVERY (\r. r < LENGTH sth.colors) l ==>
    ?col. extract_coloration invbij l acc sth = (M_success col, sth) /\
    (!r. r IN domain bij ==> if MEM (the 0 (lookup r bij)) l then lookup r col = SOME (EL (the 0 (lookup r bij)) sth.colors)
      else lookup r col = lookup r acc) /\ domain col SUBSET domain bij UNION domain acc -/
theorem extract_coloration_output : ∀ bij invbij (sth : linear_scan_hidden_state) l acc,
    sp_inverts bij invbij ∧ sp_inverts invbij bij ∧ EVERY (fun r => sptree.domain invbij r) l ∧ EVERY (fun r => r < LENGTH sth.colors) l →
    ∃ col, extract_coloration invbij l acc sth = (M_success col, sth) ∧
    (∀ r, sptree.domain bij r → if MEM ((sptree.lookup r bij).getD 0) l then sptree.lookup r col = some (EL ((sptree.lookup r bij).getD 0) sth.colors)
      else sptree.lookup r col = sptree.lookup r acc) ∧ SUBSET (sptree.domain col) (UNION (sptree.domain bij) (sptree.domain acc)) := by
  intro bij invbij sth l
  induction l with
  | nil =>
    intro acc h
    refine ⟨acc, rfl, ?_, ?_⟩
    · intro r hr; simp [MEM]
    · intro r hr; exact Or.inr hr
  | cons a as ih =>
    rintro acc ⟨hb, hi, hd, hl⟩
    obtain ⟨v, hv⟩ := (Aux.domain_iff invbij a).mp hd.1
    have hback : sptree.lookup v bij = some a := hi a v hv
    have hvd : (sptree.lookup a invbij).getD 0 = v := by simp [hv]
    obtain ⟨col, he, hc, hs⟩ := ih
      (sptree.insert v (EL a sth.colors) acc) ⟨hb, hi, hd.2, hl.2⟩
    refine ⟨col, ?_, ?_, ?_⟩
    · simpa [extract_coloration, Bind.bind, st_ex_bind, colors_sub_eqn, hl.1, hvd] using he
    · intro r hr
      have hh := hc r hr
      by_cases hmem : MEM ((sptree.lookup r bij).getD 0) as
      · simpa [MEM, hmem] using hh
      · simp only [if_neg hmem, Aux.lookup_insert] at hh
        have heq : (sptree.lookup r bij).getD 0 = a ↔ r = v := by
          obtain ⟨x, hx⟩ := (Aux.domain_iff bij r).mp hr
          have hx' : sptree.lookup x invbij = some r := hb r x hx
          simp only [hx, Option.getD_some]
          constructor
          · intro hxa
            subst x
            rw [hv] at hx'
            exact (Option.some.inj hx').symm
          · intro hrv
            subst r
            rw [hback] at hx
            exact (Option.some.inj hx).symm
        by_cases hra : r = v
        · have hcol : (sptree.lookup r bij).getD 0 = a := heq.mpr hra
          simpa [MEM, hra, hback] using hh
        · have hcol : (sptree.lookup r bij).getD 0 ≠ a := fun h => hra (heq.mp h)
          simpa [MEM, hcol, hmem, hra] using hh
    · intro r hr
      rcases hs r hr with hr | hr
      · exact Or.inl hr
      · obtain ⟨x, hx⟩ := (Aux.domain_iff _ _).mp hr
        rw [Aux.lookup_insert] at hx
        by_cases hrv : r = v
        · subst r
          exact Or.inl ((Aux.domain_iff _ _).mpr ⟨a, hback⟩)
        · exact Or.inr ((Aux.domain_iff _ _).mpr ⟨x, by simpa [hrv] using hx⟩)

/- HOL4: !s. LENGTH (toAList s) = size s -/
theorem LENGTH_toAList {α : Type} : ∀ (s : spt α), LENGTH (sptree.toAList s) = sptree.size s := by
  have hf : ∀ (s : spt α) i (acc : List (Nat × α)),
      LENGTH (sptree.foldi (fun k v a => (k, v) :: a) i acc s) = sptree.size s + LENGTH acc := by
    intro s
    induction s with
    | LN => intros; simp [sptree.foldi, sptree.size]
    | LS a => intros; simp [sptree.foldi, sptree.size, LENGTH, Nat.add_comm]
    | BN t1 t2 ih1 ih2 => intros; simp [sptree.foldi, sptree.size, ih1, ih2]; omega
    | BS t1 a t2 ih1 ih2 => intros; simp [sptree.foldi, sptree.size, ih1, ih2, LENGTH]; omega
  intro s
  simpa [sptree.toAList] using hf s 0 []

/- HOL4: !s f1 f2. (!r. r IN domain s ==> f1 r = f2 r) ==> check_col f1 s = check_col f2 s -/
theorem check_col_equal_col {α : Type} : ∀ (s : spt α) f1 f2,
    (∀ r, sptree.domain s r → f1 r = f2 r) → check_col f1 s = check_col f2 s := by
  intro s f1 f2 h
  have hm : MAP (fun p => f1 p.1) (sptree.toAList s) = MAP (fun p => f2 p.1) (sptree.toAList s) := by
    apply List.map_congr_left
    intro p hp
    apply h
    apply (misc.toAList_domain s p.1).mp
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  simp only [check_col, hm]

/- HOL4: !l live flive f1 f2. (!r. MEM r l ==> f1 r = f2 r) ==>
    check_partial_col f1 l live flive = check_partial_col f2 l live flive -/
theorem check_partial_col_equal_col : ∀ l live flive f1 f2, (∀ r, MEM r l → f1 r = f2 r) →
    check_partial_col f1 l live flive = check_partial_col f2 l live flive := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons r rs ih =>
    intro live flive f1 f2 h
    have hr : f1 r = f2 r := h r (by simp)
    have ht : ∀ x, MEM x rs → f1 x = f2 x := fun x hx => h x (by simp [hx])
    simp only [check_partial_col, hr]
    cases sptree.lookup r live <;> cases sptree.lookup (f2 r) flive <;>
      first | exact ih _ _ _ _ ht | rfl

/- HOL4: !f1 f2 ct live flive. (!r. r IN in_clash_tree ct ==> f1 r = f2 r) /\
    (!r. r IN domain live ==> f1 r = f2 r) ==> check_clash_tree f1 ct live flive = check_clash_tree f2 ct live flive -/
theorem check_clash_tree_equal_col : ∀ f1 f2 ct live flive,
    (∀ r, in_clash_tree ct r → f1 r = f2 r) ∧ (∀ r, sptree.domain live r → f1 r = f2 r) →
    check_clash_tree f1 ct live flive = check_clash_tree f2 ct live flive := by
  intro f1 f2 ct live flive h
  apply reg_allocProof.check_clash_tree_same_dom
  intro r hr
  exact hr.elim (h.1 r) (h.2 r)

/- HOL4: !k moves ct forced. EVERY (\r1,r2. in_clash_tree ct r1 /\ in_clash_tree ct r2) forced ==>
    ?col livein flivein. linear_scan_reg_alloc k moves ct forced = M_success col /\
    check_clash_tree (sp_default col) ct LN LN = SOME (livein, flivein) /\
    (!r. in_clash_tree ct r ==> r IN domain col /\
      if is_phy_var r then sp_default col r = r DIV 2 else if is_stack_var r then k <= (sp_default col r) else T) /\
    (!r. r IN domain col ==> in_clash_tree ct r) /\ EVERY (\r1,r2. (sp_default col) r1 = (sp_default col) r2 ==> r1 = r2) forced -/
theorem linear_scan_reg_alloc_correct : ∀ k moves ct forced,
    EVERY (fun p => in_clash_tree ct p.1 ∧ in_clash_tree ct p.2) forced →
    ∃ col livein flivein, linear_scan_reg_alloc k moves ct forced = M_success col ∧
    check_clash_tree (sp_default col) ct .LN .LN = some (livein, flivein) ∧
    (∀ r, in_clash_tree ct r → sptree.domain col r ∧
      if is_phy_var r then sp_default col r = r / 2 else if is_stack_var r then k ≤ sp_default col r else True) ∧
    (∀ r, sptree.domain col r → in_clash_tree ct r) ∧ EVERY (fun p => sp_default col p.1 = sp_default col p.2 → p.1 = p.2) forced := by
  intro k moves ct forced hf
  let bs := find_bijection_clash_tree find_bijection_init ct
  let B := fun r => (sptree.lookup r bs.bij).getD 0
  let I := fun r => (sptree.lookup r bs.invbij).getD 0
  let ct' := apply_bij_on_clash_tree ct bs.bij
  let fs := MAP (fun p : Nat × Nat => (B p.1, B p.2)) forced
  let ms := MAP (fun p : Nat × Nat × Nat => (p.1, B p.2.1, B p.2.2)) moves
  let rs := MAP Prod.snd (sptree.toAList bs.bij)
  have hg : good_bijection_state bs (in_clash_tree ct) := by
    have hh := find_bijection_clash_tree_invariants find_bijection_init ct EMPTY find_bijection_init_invariants
    have he : UNION (in_clash_tree ct) EMPTY = in_clash_tree ct := by
      funext r
      exact or_false _
    rw [he] at hh
    exact hh
  obtain ⟨hdom, hb, hi, hclass, _, _, _, _, hmax⟩ := hg
  have hB : ∀ r, in_clash_tree ct r → sptree.domain bs.invbij (B r) ∧ I (B r) = r := by
    intro r hr
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp (hdom ▸ hr)
    have hv' := hb r v hv
    exact ⟨by simpa [B, hv] using (Aux.domain_iff _ _).mpr ⟨r, hv'⟩,
      by simp [B, I, hv, hv']⟩
  have hrs : ∀ r, MEM r rs ↔ sptree.domain bs.invbij r := by
    intro r
    constructor
    · intro hr
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
      subst r
      have hp' := (Aux.M12PartI.mem_toAList_pair bs.bij p.1 p.2).mp hp
      exact (Aux.domain_iff _ _).mpr ⟨p.1, hb _ _ hp'⟩
    · intro hr
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hr
      exact List.mem_map.mpr ⟨(v, r), (Aux.M12PartI.mem_toAList_pair _ _ _).mpr (hi _ _ hv), rfl⟩
  have hct : ∀ r, MEM r rs ↔ in_clash_tree ct' r := by
    intro r
    rw [in_clash_tree_apply_bij bs.bij ct (by intro x hx; exact hdom ▸ hx)]
    constructor
    · intro hr
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp ((hrs r).mp hr)
      have hv' := hi r v hv
      exact ⟨v, by simp [B, hv'], by rw [hdom]; exact (Aux.domain_iff _ _).mpr ⟨r, hv'⟩⟩
    · rintro ⟨v, he, hv⟩
      exact (hrs r).mpr (he ▸ (hB v hv).1)
  have hbound : ∀ r, MEM r rs → r < bs.nmax + 1 := by
    intro r hr
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
    have hp' := (Aux.M12PartI.mem_toAList_pair bs.bij p.1 p.2).mp hp
    have hh := hmax p.1
    simp only [hp', Option.getD_some] at hh
    change p.2 = r at he
    omega
  have hnd : ALL_DISTINCT rs := (Aux.ALL_DISTINCT_iff _).mpr
    (Aux.M12PartI.nodup_toAList_values bs.bij bs.invbij hb)
  have hlen : LENGTH rs ≤ bs.nmax + 1 :=
    Aux.M12PartI.nodup_bounded_length rs _ ((Aux.ALL_DISTINCT_iff _).mp hnd) hbound
  let s0 : linear_scan_hidden_state :=
    { colors := List.replicate (bs.nmax + 1) 0
      int_beg := List.replicate (bs.nmax + 1) 1
      int_end := List.replicate (bs.nmax + 1) 1
      sorted_regs := List.replicate (bs.nmax + 1) 0
      sorted_moves := List.replicate (LENGTH ms) (0, (0, 0)) }
  have hsizes : LENGTH s0.colors = bs.nmax + 1 ∧ LENGTH s0.int_beg = bs.nmax + 1 ∧
      LENGTH s0.int_end = bs.nmax + 1 := by simp [s0, LENGTH]
  have hf' : EVERY (fun p => in_clash_tree ct' p.1 ∧ in_clash_tree ct' p.2) fs := by
    apply (Aux.EVERY_iff _ _).mpr
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := (Aux.EVERY_iff _ _).mp hf q hq
    exact ⟨(hct _).mp ((hrs _).mpr (hB _ hq'.1).1),
      (hct _).mp ((hrs _).mpr (hB _ hq'.2).1)⟩
  obtain ⟨sout, li, fi, hrun, hcheck, hconv, hforced, hsize⟩ :=
    linear_reg_alloc_without_renaming_correct s0 rs k ms ct' fs
      ⟨by
          intro i hi
          have hh := Aux.M12PartI.el_replicate (1 : Int) (bs.nmax + 1) i (hsizes.2.1 ▸ hi)
          change (0 : Int) < EL i (List.replicate (bs.nmax + 1) 1)
          simpa only [hh] using (show (0 : Int) < 1 by omega),
        by
          intro i hi
          have hh := Aux.M12PartI.el_replicate (1 : Int) (bs.nmax + 1) i (hsizes.2.2 ▸ hi)
          change (0 : Int) < EL i (List.replicate (bs.nmax + 1) 1)
          simpa only [hh] using (show (0 : Int) < 1 by omega),
        by simp [s0], hct, fun r hr => hsizes.2.1 ▸ hbound r ((hct r).mpr hr), hf',
        by
          apply (Aux.EVERY_iff _ _).mpr
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
          have h1 := hmax m.2.1
          have h2 := hmax m.2.2
          simp only [hsizes.1]
          exact ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩,
        by simpa [s0, LENGTH] using hlen, by simp [s0, LENGTH],
        by simp [s0], by simp [s0], hnd⟩
  have hbout : EVERY (fun r => r < LENGTH sout.colors) rs := by
    apply (Aux.EVERY_iff _ _).mpr
    intro r hr
    rw [hsize, hsizes.1]
    exact hbound r hr
  obtain ⟨col, hex, hcol, hcsub⟩ := extract_coloration_output bs.bij bs.invbij sout rs .LN
    ⟨hb, hi, (Aux.EVERY_iff _ _).mpr (fun r hr => (hrs r).mp hr), hbout⟩
  have hcval : ∀ r, in_clash_tree ct r →
      sptree.lookup r col = some (EL (B r) sout.colors) := by
    intro r hr
    have hh := hcol r (hdom ▸ hr)
    change (if MEM (B r) rs then _ else _) at hh
    rw [if_pos ((hrs _).mpr (hB r hr).1)] at hh
    exact hh
  have hcdefault : ∀ r, in_clash_tree ct r → sp_default col r = EL (B r) sout.colors := by
    intro r hr
    simp [sp_default, hcval r hr]
  obtain ⟨li', fi', hcheck', _⟩ := check_clash_tree_apply_bijection bs.bij bs.invbij
    (fun r => EL r sout.colors) ct .LN .LN .LN .LN li fi
      ⟨hb, hi, by intro r hr; exact hdom ▸ hr, by intro r hr; exact hr.elim,
        by funext r; simp [sptree.domain, IMAGE, HOL.EMPTY],
        by funext r; simp [sptree.domain, IMAGE, HOL.EMPTY],
        by funext r; simp [sptree.domain, IMAGE, HOL.EMPTY],
        ⟨by intros; trivial, by intro a b ha; exact ha.elim⟩, hcheck⟩
  refine ⟨col, li', fi', ?_, ?_, ?_, ?_, ?_⟩
  · have heq : linear_reg_alloc_and_extract_coloration ct' k fs ms rs bs.invbij bs.nmax s0 =
        (M_success col, sout) := by
      rcases heget : get_intervals_ct_monad ct' s0 with ⟨res, s1⟩
      cases res with
      | M_failure err => simp [st_ex_bind, heget] at hrun
      | M_success u =>
        have ha : linear_reg_alloc_intervals k fs ms rs s1 = (M_success (), sout) := by
          simpa only [st_ex_bind, heget] using hrun
        simp only [linear_reg_alloc_and_extract_coloration, Bind.bind, st_ex_bind, heget, ha, hex]
    simpa only [linear_scan_reg_alloc, run_linear_reg_alloc_intervals,
      run_i_linear_scan_hidden_state, run, bs, ct', fs, ms, rs, B, s0] using
      congrArg Prod.fst heq
  · rw [check_clash_tree_equal_col (sp_default col) (fun r => EL (B r) sout.colors) ct .LN .LN
      ⟨hcdefault, by intro r hr; exact hr.elim⟩]
    exact hcheck'
  · intro r hr
    refine ⟨(Aux.domain_iff _ _).mpr ⟨_, hcval r hr⟩, ?_⟩
    rw [hcdefault r hr]
    have hh := hconv (B r) ((hct _).mp ((hrs _).mpr (hB r hr).1))
    obtain ⟨hstack, halloc, hphy⟩ := hclass r hr
    change (is_stack_var r ↔ is_stack_var (B r)) at hstack
    change (is_phy_var r → r = B r) at hphy
    by_cases hp : is_phy_var r
    · rw [← hphy hp] at hh
      simpa only [if_pos hp, ← hphy hp] using hh
    · by_cases hs : is_stack_var r
      · have hs' := hstack.mp hs
        have hnp : ¬ is_phy_var (B r) := by
          have hc := convention_partitions_or (B r)
          rcases hc with hc | hc | hc
          · exact fun _ => hc.2.1 hs'
          · exact hc.1
          · exact hc.1
        simpa only [if_neg hp, if_pos hs, if_neg hnp, if_pos hs'] using hh
      · simp only [if_neg hp, if_neg hs]
  · intro r hr
    rcases hcsub r hr with hd | hd
    · exact hdom.symm ▸ hd
    · exact hd.elim
  · apply (Aux.EVERY_iff _ _).mpr
    intro p hp he
    have hp' := (Aux.EVERY_iff _ _).mp hf p hp
    rw [hcdefault p.1 hp'.1, hcdefault p.2 hp'.2] at he
    have he' := (Aux.EVERY_iff _ _).mp hforced (B p.1, B p.2)
      (List.mem_map.mpr ⟨p, hp, rfl⟩) he
    change B p.1 = B p.2 at he'
    rw [← (hB p.1 hp'.1).2, ← (hB p.2 hp'.2).2, he']

end linear_scanProof
