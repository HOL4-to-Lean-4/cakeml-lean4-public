import CakeML.Aux.M12PartG.CallTree

/-! The bignum program `mc_iop_code` satisfies the side conditions of `sc_sound`. -/

namespace Aux.M12PartG
open word_depth wordLang word_bignum

def bodyOf : mini → mini
  | .Loop _ _ b => b
  | m => m

def loops : List mini :=
  [mc_top_two_code, mc_sub_loop1_code, mc_sub_loop2_code, mc_fix_code, mc_simple_div_code,
   mc_simple_div1_code, mc_mul_zero_code, mc_mul_pass_code, mc_mul_code, mc_mul_by_single_code,
   mc_add_loop1_code, mc_add_loop2_code, mc_cmp_code, mc_copy_over_code, mc_calc_d_code,
   mc_div_test_code, mc_adjust_aux_code, mc_div_sub_loop_code, mc_div_loop_code,
   mc_copy_down_code, mc_add1_code, mc_div_sub_aux1_code]

def tbl : List mini := loops.map bodyOf

theorem nodup_inj {α : Type} (f : α → Nat) : ∀ l : List α, (l.map f).Nodup →
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, e => by
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
      · rw [h1, h2]
      · exact absurd (List.mem_map.2 ⟨y, h2, by rw [← e, h1]⟩) h.1
      · exact absurd (List.mem_map.2 ⟨x, h1, by rw [e, h2]⟩) h.1
      · exact nodup_inj f l h.2 x h1 y h2 e

set_option maxRecDepth 100000 in
theorem tbl_keys : (tbl.map key).Nodup := by decide

theorem tbl_inj : ∀ x ∈ tbl, ∀ y ∈ tbl, key x = key y → x = y := nodup_inj key tbl tbl_keys

theorem mem_tbl {m : mini} (h : m ∈ loops) : bodyOf m ∈ tbl := List.mem_map_of_mem h

/-- Unfolds one program, uses the facts about its parts, and finds a loop body in `tbl`. -/
local macro "al_tac " x:ident : tactic =>
  `(tactic| (unfold $x; simp only [AL, and_true, true_and, *]
             try exact mem_tbl (m := $x) (by simp [loops])))

theorem al_iop : AL tbl mc_iop_code := by
  have h1 : AL tbl mc_single_mul_code := by al_tac mc_single_mul_code
  have h2 : AL tbl mc_top_two_code := by al_tac mc_top_two_code
  have h3 : AL tbl mc_sub_loop1_code := by al_tac mc_sub_loop1_code
  have h4 : AL tbl mc_sub_loop2_code := by al_tac mc_sub_loop2_code
  have h5 : AL tbl mc_sub_loop_code := by al_tac mc_sub_loop_code
  have h6 : AL tbl mc_fix_code := by al_tac mc_fix_code
  have h7 : AL tbl mc_sub_code := by al_tac mc_sub_code
  have h8 : AL tbl mc_sub1_code := by al_tac mc_sub1_code
  have h9 : AL tbl mc_single_mul_add_code := by al_tac mc_single_mul_add_code
  have h10 : AL tbl mc_single_div_code := by al_tac mc_single_div_code
  have h11 : AL tbl mc_simple_div_code := by al_tac mc_simple_div_code
  have h12 : AL tbl mc_simple_div1_code := by al_tac mc_simple_div1_code
  have h13 : AL tbl mc_mul_zero_code := by al_tac mc_mul_zero_code
  have h14 : AL tbl mc_mul_pass_code := by al_tac mc_mul_pass_code
  have h15 : AL tbl mc_mul_code := by al_tac mc_mul_code
  have h16 : AL tbl mc_mul_by_single_code := by al_tac mc_mul_by_single_code
  have h17 : AL tbl mc_mul_by_single2_code := by al_tac mc_mul_by_single2_code
  have h18 : AL tbl mc_isub_flip_code := by al_tac mc_isub_flip_code
  have h19 : AL tbl mc_iadd1_code := by al_tac mc_iadd1_code
  have h20 : AL tbl mc_add_loop1_code := by al_tac mc_add_loop1_code
  have h21 : AL tbl mc_add_loop2_code := by al_tac mc_add_loop2_code
  have h22 : AL tbl mc_add_loop_code := by al_tac mc_add_loop_code
  have h23 : AL tbl mc_add_code := by al_tac mc_add_code
  have h24 : AL tbl mc_iadd3_code := by al_tac mc_iadd3_code
  have h25 : AL tbl mc_cmp_code := by al_tac mc_cmp_code
  have h26 : AL tbl mc_compare_code := by al_tac mc_compare_code
  have h27 : AL tbl mc_iadd2_code := by al_tac mc_iadd2_code
  have h28 : AL tbl mc_iadd_code := by al_tac mc_iadd_code
  have h29 : AL tbl mc_imul1_code := by al_tac mc_imul1_code
  have h30 : AL tbl mc_imul_code := by al_tac mc_imul_code
  have h31 : AL tbl mc_copy_over_code := by al_tac mc_copy_over_code
  have h32 : AL tbl mc_div0_code := by al_tac mc_div0_code
  have h33 : AL tbl mc_div1_code := by al_tac mc_div1_code
  have h34 : AL tbl mc_calc_d_code := by al_tac mc_calc_d_code
  have h35 : AL tbl mc_div_r1_code := by al_tac mc_div_r1_code
  have h36 : AL tbl mc_cmp3_code := by al_tac mc_cmp3_code
  have h37 : AL tbl mc_cmp_mul2_code := by al_tac mc_cmp_mul2_code
  have h38 : AL tbl mc_cmp2_code := by al_tac mc_cmp2_code
  have h39 : AL tbl mc_div_test_code := by al_tac mc_div_test_code
  have h40 : AL tbl mc_div_guess_code := by al_tac mc_div_guess_code
  have h41 : AL tbl mc_adj_cmp_code := by al_tac mc_adj_cmp_code
  have h42 : AL tbl mc_adjust_aux_code := by al_tac mc_adjust_aux_code
  have h43 : AL tbl mc_div_adjust_code := by al_tac mc_div_adjust_code
  have h44 : AL tbl mc_div_sub_code := by al_tac mc_div_sub_code
  have h45 : AL tbl mc_div_sub_loop_code := by al_tac mc_div_sub_loop_code
  have h46 : AL tbl mc_div_loop_code := by al_tac mc_div_loop_code
  have h47 : AL tbl mc_copy_down_code := by al_tac mc_copy_down_code
  have h48 : AL tbl mc_div2_code := by al_tac mc_div2_code
  have h49 : AL tbl mc_div3_code := by al_tac mc_div3_code
  have h50 : AL tbl mc_div_code := by al_tac mc_div_code
  have h51 : AL tbl mc_add1_code := by al_tac mc_add1_code
  have h52 : AL tbl mc_add1_call_code := by al_tac mc_add1_call_code
  have h53 : AL tbl mc_div_sub_aux1_code := by al_tac mc_div_sub_aux1_code
  have h54 : AL tbl mc_div_sub_aux_code := by al_tac mc_div_sub_aux_code
  have h55 : AL tbl mc_div_sub1_code := by al_tac mc_div_sub1_code
  have h56 : AL tbl mc_div_sub_call_code := by al_tac mc_div_sub_call_code
  have h57 : AL tbl mc_idiv_mod_header_code := by al_tac mc_idiv_mod_header_code
  have h58 : AL tbl mc_idiv0_code := by al_tac mc_idiv0_code
  have h59 : AL tbl mc_idiv_code := by al_tac mc_idiv_code
  al_tac mc_iop_code

/-- `l'` gives the skeletons of some of the programs in the association list `l`. -/
def AR (l : List (Nat × Nat × wordLang.prog)) (l' : List (Nat × Sk)) : Prop :=
  ∀ k s, lk k l' = some s → ∃ a p, HOL.ALOOKUP l k = some (a, p) ∧ skel p = s

theorem AR_cons {k a : Nat} {p : wordLang.prog} {s : Sk} {l : List (Nat × Nat × wordLang.prog)}
    {l' : List (Nat × Sk)} (hs : skel p = s) (h : AR l l') : AR ((k, a, p) :: l) ((k, s) :: l') := by
  intro j t ht
  by_cases e : k = j
  · subst e
    simp only [lk, if_true, Option.some.injEq] at ht
    exact ⟨a, p, by simp [HOL.ALOOKUP], hs.trans ht⟩
  · simp only [lk, e, if_false] at ht
    obtain ⟨b, q, h1, h2⟩ := h j t ht
    exact ⟨b, q, by simp [HOL.ALOOKUP, e, h1], h2⟩

theorem CRel_AR (tb : List mini) : ∀ l l', CRel tb l l' →
    AR (l.map fun (_, y, z) => (y, 1, wordLang.prog.Seq z (.Return 0 [0]))) (l'.map (·.2))
  | [], [], _ => by intro k s h; simp [lk] at h
  | [], _ :: _, h => by simp [CRel] at h
  | _ :: _, [], h => by simp [CRel] at h
  | (b, k, p) :: l, (h, k', s) :: l', hr => by
      obtain ⟨_, _, h3, h4, h5⟩ := hr
      subst h3
      exact AR_cons (by simp only [skel, sbr_leaf, h4]) (CRel_AR tb l l' h5)

/-- The skeletons of the generated bignum stubs. -/
def bigSk (n : Nat) : List (Nat × Sk) :=
  (n, (sc mc_iop_code n (n + 1, [])).1) ::
    (sc mc_iop_code n (n + 1, [])).2.2.map (·.2)

theorem bignum_AR (bits n : Nat) : AR (generated_bignum_stubs bits n) (bigSk n) := by
  have h := sc_sound tbl tbl_inj bits mc_iop_code n 2 1 (n + 1, []) (n + 1, []) al_iop rfl trivial
  unfold generated_bignum_stubs bigSk
  generalize compile bits n 2 1 (n + 1, []) mc_iop_code = r at h ⊢
  generalize sc mc_iop_code n (n + 1, []) = r' at h ⊢
  obtain ⟨x1, l, i, m, cs⟩ := r
  obtain ⟨y1, m', cs'⟩ := r'
  exact AR_cons (by simp only [skel, sbr_leaf, h.1]) (CRel_AR tbl cs cs' h.2.2)

theorem CRel_length (tb : List mini) : ∀ l l', CRel tb l l' → l.length = l'.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [CRel] at h
  | _ :: _, [], h => by simp [CRel] at h
  | (_, _, _) :: l, (_, _, _) :: l', hr => by
      simp only [List.length_cons, CRel_length tb l l' hr.2.2.2.2]

theorem bignum_length (bits n : Nat) :
    (generated_bignum_stubs bits n).length = (bigSk n).length := by
  have h := sc_sound tbl tbl_inj bits mc_iop_code n 2 1 (n + 1, []) (n + 1, []) al_iop rfl trivial
  unfold generated_bignum_stubs bigSk
  generalize compile bits n 2 1 (n + 1, []) mc_iop_code = r at h ⊢
  generalize sc mc_iop_code n (n + 1, []) = r' at h ⊢
  obtain ⟨x1, l, i, m, cs⟩ := r
  obtain ⟨y1, m', cs'⟩ := r'
  simp only [List.length_cons, List.length_map, CRel_length tbl cs cs' h.2.2]

set_option maxRecDepth 100000 in
theorem bigSk_length : (bigSk 45).length = 23 := by decide

/-- Skeletons of the stubs reachable from the arithmetic stub; `b` is `has_longdiv`. -/
def anySk : Sk := .br .alloc (.br (.ret 11 .leaf) (.ret 45 .leaf))
def longDiv1Sk (b : Bool) : Sk :=
  if b then .leaf else .br (.tail 22) (.br (.tail 22) (.tail 22))
def longDivSk (b : Bool) : Sk := if b then .leaf else .tail 22
def lowSk (b : Bool) : List (Nat × Sk) :=
  [(11, .tail 11), (12, anySk), (22, longDiv1Sk b), (23, longDivSk b)]

theorem lk_append {α : Type} (k : Nat) (l l' : List (Nat × α)) :
    lk k (l ++ l') = match lk k l with | some a => some a | none => lk k l' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨j, a⟩ := x
      by_cases e : j = k <;> simp [lk, e, ih]

theorem lk_mem {α : Type} (k : Nat) (a : α) : ∀ l : List (Nat × α), lk k l = some a → (k, a) ∈ l
  | [], h => by simp [lk] at h
  | (j, b) :: l, h => by
      by_cases e : j = k
      · simp only [lk, e, if_true, Option.some.injEq] at h
        simp [e, h]
      · simp only [lk, e, if_false] at h
        exact List.mem_cons_of_mem _ (lk_mem k a l h)

set_option maxRecDepth 100000 in
theorem bigSk_ge : ∀ x ∈ bigSk 45, 45 ≤ x.1 := by decide

theorem ALOOKUP_append {β : Type} (k : Nat) (l l' : List (Nat × β)) :
    HOL.ALOOKUP (l ++ l') k =
      match HOL.ALOOKUP l k with | some a => some a | none => HOL.ALOOKUP l' k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨j, a⟩ := x
      by_cases e : j = k <;> simp [HOL.ALOOKUP, e, ih]

theorem ALOOKUP_none {β : Type} (k : Nat) (l : List (Nat × β)) (h : k ∉ l.map (·.1)) :
    HOL.ALOOKUP l k = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨j, a⟩ := x
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [HOL.ALOOKUP, Ne.symm h.1, ih h.2]

/-- Looking up a key after attaching metadata to every entry. -/
theorem ALOOKUP_md {β : Type} (f : Nat × Nat × wordLang.prog → Nat × Nat × wordLang.prog × β)
    (hf : ∀ n a p, ∃ md, f (n, a, p) = (n, a, p, md)) (k a : Nat) (p : wordLang.prog)
    (l : List (Nat × Nat × wordLang.prog)) (h : HOL.ALOOKUP l k = some (a, p)) :
    ∃ md, HOL.ALOOKUP (l.map f) k = some (a, p, md) := by
  induction l with
  | nil => simp [HOL.ALOOKUP] at h
  | cons x l ih =>
      obtain ⟨j, b, q⟩ := x
      obtain ⟨md, hm⟩ := hf j b q
      by_cases e : j = k
      · simp only [HOL.ALOOKUP, e, if_true, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨md, by rw [List.map_cons, hm]; simp [HOL.ALOOKUP, e, h]⟩
      · simp only [HOL.ALOOKUP, e, if_false] at h
        obtain ⟨md', h'⟩ := ih h
        exact ⟨md', by simp [HOL.ALOOKUP, hm, e, h']⟩

/-- Computable version of `data_to_word.structure_le`. -/
def sle : call_tree → call_tree → Bool
  | .Leaf, _ => true
  | _, .Unknown => true
  | .Const k t, .Const k' t' => Nat.ble k k' && sle t t'
  | .Call n t, .Call m u => Nat.beq n m && sle t u
  | .Branch t u, .Branch t' u' => sle t t' && sle u u'
  | _, _ => false

/-- Two different keys give a tree of size at least two. -/
theorem two_le_size {α : Type} (t : HOL.spt α) (j k : Nat) (a b : α) (hne : k ≠ j)
    (h1 : sptree.lookup j t = some a) (h2 : sptree.lookup k t = some b) : 2 ≤ sptree.size t := by
  have e1 := (word_depth.Aux.size_delete_bounds t j).2 a h1
  have e2 := (word_depth.Aux.size_delete_bounds (sptree.delete j t) k).2 b
    (by rw [_root_.Aux.lookup_delete]; simp [hne, h2])
  omega

/-- The full call graph of the arithmetic stub, once its skeleton table is known. -/
theorem full_call_graph_eq {α : Type} (funs : HOL.spt (Nat × wordLang.prog × α)) (b : Bool)
    (hr : Rel funs (lowSk b ++ bigSk 45)) (t : call_tree)
    (h : cg 60 (lowSk b ++ bigSk 45) 12 [12] anySk = some t) :
    full_call_graph 12 funs = .Branch (.Call 12 .Leaf) t := by
  obtain ⟨a, p, md, h1, h2⟩ := hr 12 anySk rfl
  obtain ⟨a', p', md', h3, _⟩ := hr 11 (.tail 11) rfl
  unfold full_call_graph
  rw [h1]
  simp only
  rw [cg_sound _ (two_le_size funs 11 12 _ _ (by decide) h3 h1) 60 funs _ 12 [12] p t hr
    (by rw [h2]; exact h)]

end Aux.M12PartG
