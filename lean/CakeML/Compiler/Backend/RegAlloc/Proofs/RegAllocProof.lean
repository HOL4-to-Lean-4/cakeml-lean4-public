import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Prelude.Translator
import CakeML.Aux.M12PartE.Basic

open Classical
noncomputable section
namespace reg_allocProof
open HOL reg_alloc ml_monadBase

/- HOL4: has_edge adjls x y ⇔ x < LENGTH adjls ∧ y < LENGTH adjls ∧ MEM y (EL x adjls) -/
def has_edge (adjls : List (List Nat)) (x y : Nat) : Prop :=
  x < LENGTH adjls ∧ y < LENGTH adjls ∧ MEM y (EL x adjls)

/- HOL4: undirected adjls ⇔ ∀x y. has_edge adjls x y ⇒ has_edge adjls y x -/
def undirected (adjls : List (List Nat)) : Prop :=
  ∀ x y, has_edge adjls x y → has_edge adjls y x

/- HOL4:
  good_ra_state s ⇔ LENGTH s.adj_ls = s.dim ∧ LENGTH s.node_tag = s.dim ∧
  LENGTH s.degrees = s.dim ∧ LENGTH s.coalesced = s.dim ∧ LENGTH s.move_related = s.dim ∧
  EVERY (λv. v < s.dim) s.coalesced ∧ EVERY (λls. EVERY (λv. v < s.dim) ls) s.adj_ls ∧
  EVERY (λls. SORTED $> ls) s.adj_ls ∧ EVERY (λv. v < s.dim) s.simp_wl ∧
  EVERY (λv. v < s.dim) s.spill_wl ∧ EVERY (λv. v < s.dim) s.freeze_wl ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) s.avail_moves_wl ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) s.unavail_moves_wl ∧ undirected s.adj_ls
-/
def good_ra_state (s : ra_state) : Prop :=
  LENGTH s.adj_ls = s.dim ∧ LENGTH s.node_tag = s.dim ∧ LENGTH s.degrees = s.dim ∧
  LENGTH s.coalesced = s.dim ∧ LENGTH s.move_related = s.dim ∧
  EVERY (fun v => v < s.dim) s.coalesced ∧
  EVERY (fun ls => EVERY (fun v => v < s.dim) ls) s.adj_ls ∧
  EVERY (fun ls => SORTED (· > ·) ls) s.adj_ls ∧
  EVERY (fun v => v < s.dim) s.simp_wl ∧ EVERY (fun v => v < s.dim) s.spill_wl ∧
  EVERY (fun v => v < s.dim) s.freeze_wl ∧
  EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) s.avail_moves_wl ∧
  EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) s.unavail_moves_wl ∧ undirected s.adj_ls

/- HOL4: no_clash adj_ls node_tag ⇔ ∀x y. has_edge adj_ls x y ⇒
  case (EL x node_tag,EL y node_tag) of (Fixed n,Fixed m) => n = m ⇒ x = y | _ => T -/
def no_clash (adj_ls : List (List Nat)) (node_tag : List tag) : Prop :=
  ∀ x y, has_edge adj_ls x y →
    match (EL x node_tag, EL y node_tag) with
    | (Fixed n, Fixed m) => n = m → x = y
    | _ => True

/- HOL4: good_pref pref ⇔ ∀n ks s. good_ra_state s ⇒
  ∃res. pref n ks s = (M_success res,s) ∧ case res of NONE => T | SOME k => MEM k ks -/
def good_pref {α β ε : Type} (pref : α → List β → M ra_state (Option β) ε) : Prop :=
  ∀ n ks s, good_ra_state s → ∃ res, pref n ks s = (M_success res, s) ∧
    match res with | none => True | some k => MEM k ks

/- HOL4: good_neg_pref k pref ⇔ ∀n bads s. good_ra_state s ⇒
  ∃res. pref n bads s = (M_success res,s) ∧ case res of NONE => T | SOME c => ¬MEM c bads ∧ k <= c -/
def good_neg_pref {α ε : Type} (k : Nat)
    (pref : α → List Nat → M ra_state (Option Nat) ε) : Prop :=
  ∀ n bads s, good_ra_state s → ∃ res, pref n bads s = (M_success res, s) ∧
    match res with | none => True | some c => ¬ MEM c bads ∧ k ≤ c

/- HOL4: in_clash_tree equations for Delta, Set, Branch and Seq -/
def in_clash_tree : reg_alloc.clash_tree → Nat → Prop
  | .Delta w r, x => MEM x w ∨ MEM x r
  | .Set names, x => x ∈ sptree.domain names
  | .Branch nameOpt t1 t2, x =>
      in_clash_tree t1 x ∨ in_clash_tree t2 x ∨
        match nameOpt with | some names => x ∈ sptree.domain names | none => False
  | .Seq t t', x => in_clash_tree t x ∨ in_clash_tree t' x

/- HOL4: sp_inverts f g ⇔ ∀m fm. lookup m f = SOME fm ⇒ lookup fm g = SOME m -/
def sp_inverts (f g : spt Nat) : Prop :=
  ∀ m fm, sptree.lookup m f = some fm → sptree.lookup fm g = some m

/- HOL4: is_clique ls adjls ⇔ ∀x y. MEM x ls ∧ MEM y ls ∧ x ≠ y ⇒ has_edge adjls x y -/
def is_clique (ls : List Nat) (adjls : List (List Nat)) : Prop :=
  ∀ x y, MEM x ls ∧ MEM y ls ∧ x ≠ y → has_edge adjls x y

/- HOL4: is_subgraph g h ⇔ ∀x y. has_edge g x y ⇒ has_edge h x y -/
def is_subgraph (g h : List (List Nat)) : Prop :=
  ∀ x y, has_edge g x y → has_edge h x y

/- HOL4: hide x = x -/
def hide {α : Type} (x : α) : α := x

/- HOL4: colouring_satisfactory col adjls = ∀x. x < LENGTH adjls ⇒
   (∀y. y < LENGTH adjls ∧ MEM y (EL x adjls) ⇒ col x = col y ⇒ x = y) -/
def colouring_satisfactory {α : Type} (col : Nat → α) (adjls : List (List Nat)) : Prop :=
  ∀ x, x < LENGTH adjls → ∀ y, y < LENGTH adjls ∧ MEM y (EL x adjls) → col x = col y → x = y

open Aux.M12PartE

theorem _root_.Aux.M12PartE.good_tag {s : ra_state} (h : good_ra_state s) (t : List tag)
    (ht : t.length = s.node_tag.length) : good_ra_state {s with node_tag := t} := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, ht.trans h2, h3⟩

theorem _root_.Aux.M12PartE.good_adj_lt {s : ra_state} (h : good_ra_state s) {n v : Nat} (hn : n < s.dim)
    (hv : v ∈ EL n s.adj_ls) : v < s.dim := by
  obtain ⟨h1, _, _, _, _, _, h7, _⟩ := h
  have := (EVERY_EL _ _).1 h7 n (Nat.lt_of_lt_of_eq hn h1.symm)
  exact (Aux.EVERY_iff _ _).1 this v hv

theorem _root_.Aux.M12PartE.good_adj_sorted {s : ra_state} (h : good_ra_state s) {n : Nat} (hn : n < s.dim) :
    SORTED (· > ·) (EL n s.adj_ls) := by
  obtain ⟨h1, _, _, _, _, _, _, h8, _⟩ := h
  exact (EVERY_EL _ _).1 h8 n (Nat.lt_of_lt_of_eq hn h1.symm)

theorem _root_.Aux.M12PartE.good_coal_lt {s : ra_state} (h : good_ra_state s) {n : Nat} (hn : n < s.dim) :
    EL n s.coalesced < s.dim := by
  obtain ⟨_, _, _, h4, _, h6, _⟩ := h
  exact (EVERY_EL _ _).1 h6 n (Nat.lt_of_lt_of_eq hn h4.symm)

theorem _root_.Aux.M12PartE.good_len {s : ra_state} (h : good_ra_state s) {n : Nat} (hn : n < s.dim) :
    n < s.adj_ls.length ∧ n < s.node_tag.length ∧ n < s.degrees.length ∧ n < s.coalesced.length ∧
      n < s.move_related.length := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨Nat.lt_of_lt_of_eq hn h1.symm, Nat.lt_of_lt_of_eq hn h2.symm, Nat.lt_of_lt_of_eq hn h3.symm,
    Nat.lt_of_lt_of_eq hn h4.symm, Nat.lt_of_lt_of_eq hn h5.symm⟩

theorem _root_.Aux.M12PartE.no_clash_iff (a : List (List Nat)) (t : List tag) :
    no_clash a t ↔ ∀ x y, has_edge a x y → ∀ n m, EL x t = Fixed n → EL y t = Fixed m → n = m → x = y := by
  constructor
  · intro h x y he n m hx hy
    have := h x y he
    rw [hx, hy] at this; exact this
  · intro h x y he
    have := h x y he
    cases hx : EL x t <;> cases hy : EL y t <;> simp only
    exact this _ _ hx hy

theorem _root_.Aux.M12PartE.Ok_unit {ε : Type} {m : M ra_state Unit ε} {s : ra_state} {Q : ra_state → Prop}
    (h : Ok m s (fun _ s' => Q s')) : ∃ s', m s = (M_success (), s') ∧ Q s' := by
  obtain ⟨⟨⟩, s', h1, h2⟩ := h; exact ⟨s', h1, h2⟩

/-- State-preserving specification to the existential form used in the statements. -/
theorem _root_.Aux.M12PartE.Ok_st {α ε : Type} {m : M ra_state α ε} {s : ra_state} {P : α → Prop}
    (h : Ok m s (fun a s' => s' = s ∧ P a)) : ∃ a, m s = (M_success a, s) ∧ P a := by
  obtain ⟨a, s', h1, rfl, h2⟩ := h; exact ⟨a, h1, h2⟩

theorem _root_.Aux.M12PartE.Ok_st' {α ε : Type} {m : M ra_state α ε} {s : ra_state}
    (h : Ok m s (fun _ s' => s' = s)) : ∃ a, m s = (M_success a, s) := by
  obtain ⟨a, s', h1, rfl⟩ := h; exact ⟨a, h1⟩

theorem _root_.Aux.M12PartE.bind_tag_ok {α : Type} {y : Nat} {s : ra_state} {f : tag → M ra_state α state_exn}
    (h : y < s.node_tag.length) : st_ex_bind (node_tag_sub y) f s = f (EL y s.node_tag) s := by
  simp only [ml_monadBase.st_ex_bind, node_tag_sub, Marray_sub, Msub_eq _ _ _ h]

theorem _root_.Aux.M12PartE.bind_tag_fail {α : Type} {y : Nat} {s : ra_state} {f : tag → M ra_state α state_exn}
    (h : ¬ y < s.node_tag.length) : st_ex_bind (node_tag_sub y) f s = (M_failure Subscript, s) := by
  simp only [ml_monadBase.st_ex_bind, node_tag_sub, Marray_sub, Msub_exn_eq _ _ _ (Nat.le_of_not_lt h)]

theorem _root_.Aux.M12PartE.tag_trans {s s1 s2 : ra_state} (h1 : s1 = {s with node_tag := s1.node_tag})
    (h2 : s2 = {s1 with node_tag := s2.node_tag}) : s2 = {s with node_tag := s2.node_tag} := by
  cases s; cases s1; cases s2; simp_all

theorem _root_.Aux.M12PartE.adj_trans {s s1 s2 : ra_state} (h1 : s1 = {s with adj_ls := s1.adj_ls})
    (h2 : s2 = {s1 with adj_ls := s2.adj_ls}) : s2 = {s with adj_ls := s2.adj_ls} := by
  cases s; cases s1; cases s2; simp_all

theorem _root_.Aux.M12PartE.tag_dim {s s1 : ra_state} (h1 : s1 = {s with node_tag := s1.node_tag}) :
    s1.dim = s.dim ∧ s1.adj_ls = s.adj_ls := ⟨by rw [h1], by rw [h1]⟩

theorem _root_.Aux.M12PartE.adj_dim {s s1 : ra_state} (h1 : s1 = {s with adj_ls := s1.adj_ls}) :
    s1.dim = s.dim := by rw [h1]

theorem _root_.Aux.M12PartE.rc_nil (adjs : List Nat) (s : ra_state) :
    remove_colours adjs [] s = (M_success [], s) := by cases adjs <;> rfl

theorem _root_.Aux.M12PartE.rc_nil' (ks : List Nat) (s : ra_state) :
    remove_colours [] ks s = (M_success ks, s) := by cases ks <;> rfl

theorem _root_.Aux.M12PartE.rc_cons (x : Nat) (xs : List Nat) (k : Nat) (ks : List Nat) (s : ra_state) :
    remove_colours (x :: xs) (k :: ks) s =
      if x < s.node_tag.length then
        match EL x s.node_tag with
        | Fixed c => remove_colours xs (FILTER (fun x => x ≠ c) (k :: ks)) s
        | _ => remove_colours xs (k :: ks) s
      else (M_failure Subscript, s) := by
  change ml_monadBase.st_ex_bind (node_tag_sub x) (fun cx => match cx with
      | Fixed c => remove_colours xs (FILTER (fun x => x ≠ c) (k :: ks))
      | _ => remove_colours xs (k :: ks)) s = _
  by_cases hx : x < s.node_tag.length
  · simp only [ml_monadBase.st_ex_bind, node_tag_sub, Marray_sub, Msub_eq _ _ _ hx, if_pos hx]
    cases EL x s.node_tag <;> rfl
  · simp only [ml_monadBase.st_ex_bind, node_tag_sub, Marray_sub, Msub_exn_eq _ _ _ (Nat.le_of_not_lt hx),
      if_neg hx]

/- HOL4: pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v ∧
  exc_CASE x f f0 = v ⇔ (∃a. x = M_success a ∧ f a = v) ∨ ∃b. x = M_failure b ∧ f0 b = v ∧
  tag_CASE x f v v0 = v' ⇔ (∃n. x = Fixed n ∧ f n = v') ∨ x = Atemp ∧ v = v' ∨ x = Stemp ∧ v0 = v' ∧
  list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v' ∧
  option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v' -/
theorem case_eq_thms {α β δ : Type} (p : α × β) (pf : α → β → δ) (v : δ)
    (e : ml_monadBase.exc α β) (ef : α → δ) (ff : β → δ)
    (t : tag) (tf : Nat → δ) (tv tfv : δ) (l : List α) (lv : δ) (lf : α → List α → δ)
    (o : Option α) (ov : δ) (ofn : α → δ) :
    (HOL.pair_CASE p pf = v ↔ ∃ x y, p = (x,y) ∧ pf x y = v) ∧
    (ml_monadBase.exc_CASE e ef ff = v ↔
      (∃ a, e = M_success a ∧ ef a = v) ∨ ∃ b, e = M_failure b ∧ ff b = v) ∧
    (tag_CASE t tf tv tfv = v ↔
      (∃ n, t = Fixed n ∧ tf n = v) ∨ t = Atemp ∧ tv = v ∨ t = Stemp ∧ tfv = v) ∧
    (list_CASE l lv lf = v ↔ l = [] ∧ lv = v ∨ ∃ a ls, l = a :: ls ∧ lf a ls = v) ∧
    (option_CASE o ov ofn = v ↔ o = none ∧ ov = v ∨ ∃ a, o = some a ∧ ofn a = v) := by
  constructor
  · cases p with
    | mk x y =>
      constructor
      · intro h
        exact ⟨x, y, rfl, h⟩
      · rintro ⟨x', y', hxy, hv⟩
        cases hxy
        exact hv
  constructor
  · cases e <;> simp [ml_monadBase.exc_CASE]
  constructor
  · cases t <;> simp [tag_CASE]
  constructor
  · cases l with
    | nil => simp [list_CASE]
    | cons x xs =>
      simp only [list_CASE]
      constructor
      · intro h
        exact Or.inr ⟨x, xs, rfl, h⟩
      · intro h
        rcases h with h | ⟨x', xs', hxy, hv⟩
        · simp at h
        · cases hxy
          exact hv
  · cases o <;> simp [option_CASE]

/- HOL4: ∀t. (tag_CASE t a b c) f = (tag_CASE t (λn. a n f) (b f) (c f)) -/
theorem tag_case_st {α β : Type} (t : tag) (a : Nat → α → β) (b c : α → β) (f : α) :
    tag_CASE t a b c f = tag_CASE t (fun n => a n f) (b f) (c f) := by
  cases t <;> rfl
/- HOL4: ∀t. (list_CASE t a b) f = (list_CASE t (a f) (λx y.b x y f)) -/
theorem list_case_st {α β γ : Type} (t : List α) (a : β → γ) (b : α → List α → β → γ) (f : β) :
    list_CASE t a b f = list_CASE t (a f) (fun x y => b x y f) := by
  cases t <;> rfl
/- HOL4: ∀e n ls v. Msub e n ls = if n < LENGTH ls then M_success (EL n ls) else M_failure e -/
theorem Msub_eqn {α ε : Type} [Nonempty α] (e : ε) (n : Nat) (ls : List α) :
    Msub e n ls = if n < LENGTH ls then M_success (EL n ls) else M_failure e := by
  induction ls generalizing n with
  | nil => simp [Msub, LENGTH]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa [Msub, LENGTH, EL, TL] using ih n
/- HOL4: adj_ls_sub n s = if n < LENGTH s.adj_ls then (M_success (EL n s.adj_ls),s) else (M_failure Subscript,s) -/
theorem adj_ls_sub_eqn (n : Nat) (s : ra_state) :
    adj_ls_sub n s = if n < LENGTH s.adj_ls then (M_success (EL n s.adj_ls),s) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.adj_ls
  · simp [adj_ls_sub, Marray_sub, Msub_eq _ _ _ h, h]
  · have hn : n ≥ LENGTH s.adj_ls := Nat.le_of_not_gt h
    simp [adj_ls_sub, Marray_sub, Msub_exn_eq _ _ _ hn, h, hn]
/- HOL4: node_tag_sub n s = if n < LENGTH s.node_tag then (M_success (EL n s.node_tag),s) else (M_failure Subscript,s) -/
theorem node_tag_sub_eqn (n : Nat) (s : ra_state) :
    node_tag_sub n s = if n < LENGTH s.node_tag then (M_success (EL n s.node_tag),s) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.node_tag
  · simp [node_tag_sub, Marray_sub, Msub_eq _ _ _ h, h]
  · have hn : n ≥ LENGTH s.node_tag := Nat.le_of_not_gt h
    simp [node_tag_sub, Marray_sub, Msub_exn_eq _ _ _ hn, h, hn]
/- HOL4: degrees_sub n s = if n < LENGTH s.degrees then (M_success (EL n s.degrees),s) else (M_failure Subscript,s) -/
theorem degrees_sub_eqn (n : Nat) (s : ra_state) :
    degrees_sub n s = if n < LENGTH s.degrees then (M_success (EL n s.degrees),s) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.degrees
  · simp [degrees_sub, Marray_sub, Msub_eq _ _ _ h, h]
  · have hn : n ≥ LENGTH s.degrees := Nat.le_of_not_gt h
    simp [degrees_sub, Marray_sub, Msub_exn_eq _ _ _ hn, h, hn]
/- HOL4: coalesced_sub n s = if n < LENGTH s.coalesced then (M_success (EL n s.coalesced),s) else (M_failure Subscript,s) -/
theorem coalesced_sub (n : Nat) (s : ra_state) :
    coalesced_sub n s = if n < LENGTH s.coalesced then (M_success (EL n s.coalesced),s) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.coalesced
  · simp [reg_alloc.coalesced_sub, Marray_sub, Msub_eq _ _ _ h, h]
  · have hn : n ≥ LENGTH s.coalesced := Nat.le_of_not_gt h
    simp [reg_alloc.coalesced_sub, Marray_sub, Msub_exn_eq _ _ _ hn, h, hn]
/- HOL4: move_related_sub n s = if n < LENGTH s.move_related then (M_success (EL n s.move_related),s) else (M_failure Subscript,s) -/
theorem move_related_sub (n : Nat) (s : ra_state) :
    move_related_sub n s = if n < LENGTH s.move_related then (M_success (EL n s.move_related),s) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.move_related
  · simp [reg_alloc.move_related_sub, Marray_sub, Msub_eq _ _ _ h, h]
  · have hn : n ≥ LENGTH s.move_related := Nat.le_of_not_gt h
    simp [reg_alloc.move_related_sub, Marray_sub, Msub_exn_eq _ _ _ hn, h, hn]
/- HOL4: ∀e x n ls. Mupdate e x n ls = if n < LENGTH ls then M_success (LUPDATE x n ls) else M_failure e -/
theorem Mupdate_eqn {α ε : Type} (e : ε) (x : α) (n : Nat) (ls : List α) :
    Mupdate e x n ls = if n < LENGTH ls then M_success (LUPDATE x n ls) else M_failure e := by
  by_cases h : n < LENGTH ls
  · simp [Mupdate_eq _ _ x _ h, h]
  · have hn : n ≥ LENGTH ls := Nat.le_of_not_gt h
    simp [Mupdate_exn_eq _ _ x _ hn, h, hn]
/- HOL4: update_adj_ls n t s = if n < LENGTH s.adj_ls then (M_success (),s with adj_ls := LUPDATE t n s.adj_ls) else (M_failure Subscript,s) -/
theorem update_adj_ls_eqn (n : Nat) (t : List Nat) (s : ra_state) :
    update_adj_ls n t s = if n < LENGTH s.adj_ls then (M_success (),{s with adj_ls := LUPDATE t n s.adj_ls}) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.adj_ls
  · simp [update_adj_ls, Marray_update, Mupdate_eq _ _ t _ h, h]
  · have hn : n ≥ LENGTH s.adj_ls := Nat.le_of_not_gt h
    simp [update_adj_ls, Marray_update, Mupdate_exn_eq _ _ t _ hn, h, hn]
/- HOL4: update_node_tag n t s = if n < LENGTH s.node_tag then (M_success (),s with node_tag := LUPDATE t n s.node_tag) else (M_failure Subscript,s) -/
theorem update_node_tag_eqn (n : Nat) (t : tag) (s : ra_state) :
    update_node_tag n t s = if n < LENGTH s.node_tag then (M_success (),{s with node_tag := LUPDATE t n s.node_tag}) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.node_tag
  · simp [update_node_tag, Marray_update, Mupdate_eq _ _ t _ h, h]
  · have hn : n ≥ LENGTH s.node_tag := Nat.le_of_not_gt h
    simp [update_node_tag, Marray_update, Mupdate_exn_eq _ _ t _ hn, h, hn]
/- HOL4: update_degrees n t s = if n < LENGTH s.degrees then (M_success (),s with degrees := LUPDATE t n s.degrees) else (M_failure Subscript,s) -/
theorem update_degrees_eqn (n t : Nat) (s : ra_state) :
    update_degrees n t s = if n < LENGTH s.degrees then (M_success (),{s with degrees := LUPDATE t n s.degrees}) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.degrees
  · simp [update_degrees, Marray_update, Mupdate_eq _ _ t _ h, h]
  · have hn : n ≥ LENGTH s.degrees := Nat.le_of_not_gt h
    simp [update_degrees, Marray_update, Mupdate_exn_eq _ _ t _ hn, h, hn]
/- HOL4: update_coalesced n t s = if n < LENGTH s.coalesced then (M_success (),s with coalesced := LUPDATE t n s.coalesced) else (M_failure Subscript,s) -/
theorem update_coalesced_eqn (n t : Nat) (s : ra_state) :
    update_coalesced n t s = if n < LENGTH s.coalesced then (M_success (),{s with coalesced := LUPDATE t n s.coalesced}) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.coalesced
  · simp [update_coalesced, Marray_update, Mupdate_eq _ _ t _ h, h]
  · have hn : n ≥ LENGTH s.coalesced := Nat.le_of_not_gt h
    simp [update_coalesced, Marray_update, Mupdate_exn_eq _ _ t _ hn, h, hn]
/- HOL4: update_move_related n t s = if n < LENGTH s.move_related then (M_success (),s with move_related := LUPDATE t n s.move_related) else (M_failure Subscript,s) -/
theorem update_move_related_eqn (n : Nat) (t : Prop) (s : ra_state) :
    update_move_related n t s = if n < LENGTH s.move_related then (M_success (),{s with move_related := LUPDATE t n s.move_related}) else (M_failure Subscript,s) := by
  by_cases h : n < LENGTH s.move_related
  · simp [update_move_related, Marray_update, Mupdate_eq _ _ t _ h, h]
  · have hn : n ≥ LENGTH s.move_related := Nat.le_of_not_gt h
    simp [update_move_related, Marray_update, Mupdate_exn_eq _ _ t _ hn, h, hn]
/- HOL4: ∀ls s. EVERY (λv. v < LENGTH s.node_tag) ls ⇒ st_ex_MAP node_tag_sub ls s = (M_success (MAP (λi. EL i s.node_tag) ls),s) -/
theorem st_ex_MAP_node_tag_sub (ls : List Nat) (s : ra_state) : EVERY (fun v => v < LENGTH s.node_tag) ls →
    st_ex_MAP node_tag_sub ls s = (M_success (MAP (fun i => EL i s.node_tag) ls),s) := by
  intro h
  induction ls with
  | nil => simp [st_ex_MAP, st_ex_return]
  | cons x xs ih =>
    rcases h with ⟨hx, hxs⟩
    simp [st_ex_MAP, st_ex_bind, st_ex_return, node_tag_sub_eqn, hx, ih hxs]
/- HOL4: ∀ls s. EVERY (λv. v < LENGTH s.adj_ls) ls ⇒ st_ex_MAP adj_ls_sub ls s = (M_success (MAP (λi. EL i s.adj_ls) ls),s) -/
theorem st_ex_MAP_adj_ls_sub (ls : List Nat) (s : ra_state) : EVERY (fun v => v < LENGTH s.adj_ls) ls →
    st_ex_MAP adj_ls_sub ls s = (M_success (MAP (fun i => EL i s.adj_ls) ls),s) := by
  intro h
  induction ls with
  | nil => simp [st_ex_MAP, st_ex_return]
  | cons x xs ih =>
    rcases h with ⟨hx, hxs⟩
    simp [st_ex_MAP, st_ex_bind, st_ex_return, adj_ls_sub_eqn, hx, ih hxs]
/- HOL4: ∀ls s. EVERY (λv. v < LENGTH s.degrees) ls ⇒ st_ex_MAP degrees_sub ls s = (M_success (MAP (λi. EL i s.degrees) ls),s) -/
theorem st_ex_MAP_degrees_sub (ls : List Nat) (s : ra_state) : EVERY (fun v => v < LENGTH s.degrees) ls →
    st_ex_MAP degrees_sub ls s = (M_success (MAP (fun i => EL i s.degrees) ls),s) := by
  intro h
  induction ls with
  | nil => simp [st_ex_MAP, st_ex_return]
  | cons x xs ih =>
    rcases h with ⟨hx, hxs⟩
    simp [st_ex_MAP, st_ex_bind, st_ex_return, degrees_sub_eqn, hx, ih hxs]
/- HOL4: ∀adjs ks s res s'. remove_colours adjs ks s = (res,s') ⇒ s = s' -/
theorem remove_colours_frame (adjs ks : List Nat) (s : ra_state) (res : ml_monadBase.exc (List Nat) state_exn) (s' : ra_state) :
    remove_colours adjs ks s = (res,s') → s = s' := by
  induction adjs generalizing ks s with
  | nil =>
      intro h
      have hsnd := congrArg Prod.snd h
      cases ks with
      | nil =>
          change s = s' at hsnd
          exact hsnd
      | cons k ks =>
          simp only [remove_colours] at hsnd
          change s = s' at hsnd
          exact hsnd
  | cons x xs ih =>
    cases ks with
    | nil =>
        intro h
        change (M_success [], s) = (res, s') at h
        cases h
        rfl
    | cons k ks =>
      intro h
      by_cases hx : x < LENGTH s.node_tag
      · change (ml_monadBase.st_ex_bind (node_tag_sub x)
          (fun cx => match cx with
            | Fixed c => remove_colours xs (FILTER (fun x => x ≠ c) (k :: ks))
            | _ => remove_colours xs (k :: ks))) s = (res, s') at h
        simp [ml_monadBase.st_ex_bind, node_tag_sub_eqn, hx] at h
        cases htag : EL x s.node_tag with
        | Fixed c =>
            apply ih (FILTER (fun x => x ≠ c) (k :: ks)) s
            simpa [htag] using h
        | Atemp =>
            apply ih (k :: ks) s
            simpa [htag] using h
        | Stemp =>
            apply ih (k :: ks) s
            simpa [htag] using h
      · change (ml_monadBase.st_ex_bind (node_tag_sub x)
          (fun cx => match cx with
            | Fixed c => remove_colours xs (FILTER (fun x => x ≠ c) (k :: ks))
            | _ => remove_colours xs (k :: ks))) s = (res, s') at h
        have hsnd := congrArg Prod.snd h
        simp [ml_monadBase.st_ex_bind, node_tag_sub_eqn, hx] at hsnd
        exact hsnd
/- HOL4: ∀adjs ks s ls s'. remove_colours adjs ks s = (M_success ls,s') ⇒ Abbrev (set ls ⊆ set ks ∧ ∀n. MEM n adjs ∧ n < LENGTH s'.node_tag ⇒ case EL n s.node_tag of Fixed c => ¬MEM c ls | _ => T) -/
theorem remove_colours_success (adjs ks ls : List Nat) (s s' : ra_state) :
    remove_colours adjs ks s = (M_success ls,s') →
    HOL.Abbrev (HOL.SUBSET (HOL.LIST_TO_SET ls) (HOL.LIST_TO_SET ks) ∧
      ∀ n, MEM n adjs ∧ n < LENGTH s'.node_tag →
        match EL n s.node_tag with | Fixed c => ¬ MEM c ls | _ => True) := by
  intro h
  have key : (∀ c ∈ ls, c ∈ ks) ∧ ∀ n ∈ adjs, ∀ c, EL n s.node_tag = Fixed c → c ∉ ls := by
    induction adjs generalizing ks with
    | nil =>
      rw [rc_nil'] at h; cases h
      exact ⟨fun c hc => hc, by simp⟩
    | cons x xs ih =>
      cases ks with
      | nil =>
        rw [rc_nil] at h; cases h
        exact ⟨by simp, by simp⟩
      | cons k ks =>
        rw [rc_cons] at h
        by_cases hx : x < s.node_tag.length
        · rw [if_pos hx] at h
          cases ht : EL x s.node_tag with
          | Fixed c =>
            rw [ht] at h
            obtain ⟨h1, h2⟩ := ih _ h
            refine ⟨fun c' hc' => ((mem_FILTER _ _ _).1 (h1 c' hc')).1, fun n hn c' hc' => ?_⟩
            rcases List.mem_cons.1 hn with rfl | hn
            · rw [ht] at hc'; cases hc'
              intro hm; exact ((mem_FILTER _ _ _).1 (h1 _ hm)).2 rfl
            · exact h2 n hn c' hc'
          | Atemp =>
            rw [ht] at h
            obtain ⟨h1, h2⟩ := ih _ h
            refine ⟨h1, fun n hn c' hc' => ?_⟩
            rcases List.mem_cons.1 hn with rfl | hn
            · rw [ht] at hc'; cases hc'
            · exact h2 n hn c' hc'
          | Stemp =>
            rw [ht] at h
            obtain ⟨h1, h2⟩ := ih _ h
            refine ⟨h1, fun n hn c' hc' => ?_⟩
            rcases List.mem_cons.1 hn with rfl | hn
            · rw [ht] at hc'; cases hc'
            · exact h2 n hn c' hc'
        · rw [if_neg hx] at h; cases h
  refine ⟨key.1, fun n hn => ?_⟩
  cases ht : EL n s.node_tag with
  | Fixed c => exact key.2 n hn.1 c ht
  | Atemp => trivial
  | Stemp => trivial
/- HOL4: no_clash adjls tags ⇒ no_clash adjls (LUPDATE Stemp n tags) -/
theorem no_clash_LUPDATE_Stemp (adjls : List (List Nat)) (tags : List tag) (n : Nat) :
    no_clash adjls tags → no_clash adjls (LUPDATE Stemp n tags) := by
  intro hclash
  have hup : ∀ (l : List tag) (i j : Nat), i < LENGTH l →
      EL j (LUPDATE Stemp i l) = if j = i then Stemp else EL j l := by
    intro l
    induction l with
    | nil => simp [LENGTH]
    | cons a l ih =>
      intro i j hi
      cases i with
      | zero =>
          cases j <;> simp [LUPDATE, EL, HD, TL]
      | succ i =>
          cases j with
          | zero => simp [LUPDATE, EL, HD, TL]
          | succ j =>
              simp [LUPDATE, EL, HD, TL, LENGTH] at hi ⊢
              exact ih i j (by omega)
  have hoob : ∀ (l : List tag) (i : Nat), LENGTH l ≤ i → LUPDATE Stemp i l = l := by
    intro l
    induction l with
    | nil => simp [LUPDATE, LENGTH]
    | cons a l ih =>
        intro i hi
        cases i with
        | zero => simp at hi
        | succ i =>
            have hi' : LENGTH l ≤ i := by simpa [LENGTH] using hi
            simpa [LUPDATE] using congrArg (fun z => a :: z) (ih i hi')
  intro x y hedge
  by_cases hn : n < LENGTH tags
  · by_cases hx : x = n
    · subst x
      simp [hup tags n n hn]
    · by_cases hy : y = n
      · subst y
        simp [hup tags n n hn]
      · have ex := hup tags n x hn
        have ey := hup tags n y hn
        simp [hx, hy] at ex ey
        rw [ex, ey]
        exact hclash x y hedge
  · rw [hoob tags n (Nat.le_of_not_gt hn)]
    exact hclash x y hedge
/- HOL4: undirected adjls ∧ EVERY (λls. EVERY (λv. v < LENGTH tags) ls) adjls ∧ n < LENGTH adjls ∧ (∀m. MEM m (EL n adjls) ∧ m < LENGTH tags ⇒ EL m tags ≠ Fixed x) ∧ no_clash adjls tags ⇒ no_clash adjls (LUPDATE (Fixed x) n tags) -/
theorem no_clash_LUPDATE_Fixed (adjls : List (List Nat)) (tags : List tag) (n x : Nat) :
    undirected adjls ∧ EVERY (fun ls => EVERY (fun v => v < LENGTH tags) ls) adjls ∧ n < LENGTH adjls ∧
    (∀ m, MEM m (EL n adjls) ∧ m < LENGTH tags → EL m tags ≠ Fixed x) ∧ no_clash adjls tags →
    no_clash adjls (LUPDATE (Fixed x) n tags) := by
  rintro ⟨hu, hb, hn, hf, hc⟩
  rw [no_clash_iff] at hc ⊢
  intro a b he c d ha hb' hcd
  subst hcd
  rw [EL_LUPDATE] at ha hb'
  have hlt : ∀ v, v ∈ EL n adjls → v < tags.length := fun v hv =>
    (Aux.EVERY_iff _ _).1 ((EVERY_EL _ _).1 hb n hn) v hv
  by_cases h1 : a = n ∧ n < tags.length
  · by_cases h2 : b = n ∧ n < tags.length
    · rw [h1.1, h2.1]
    · rw [if_pos h1] at ha; rw [if_neg h2] at hb'
      cases ha
      obtain ⟨rfl, _⟩ := h1
      exact absurd hb' (hf b ⟨he.2.2, hlt _ he.2.2⟩)
  · by_cases h2 : b = n ∧ n < tags.length
    · rw [if_neg h1] at ha; rw [if_pos h2] at hb'
      cases hb'
      obtain ⟨rfl, _⟩ := h2
      have he' := hu _ _ he
      exact absurd ha (hf a ⟨he'.2.2, hlt _ he'.2.2⟩)
    · rw [if_neg h1] at ha; rw [if_neg h2] at hb'
      exact hc a b he c c ha hb' rfl
/- HOL4: ∀adj ks s s. EVERY (λv. v < LENGTH s.node_tag) adj ⇒ ∃ls. remove_colours adj ks s = (M_success ls,s) -/
theorem remove_colours_succeeds (adj ks : List Nat) (s : ra_state) : EVERY (fun v => v < LENGTH s.node_tag) adj →
    ∃ ls, remove_colours adj ks s = (M_success ls,s) := by
  intro h
  induction adj generalizing ks with
  | nil => exact ⟨ks, rc_nil' ks s⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    cases ks with
    | nil => exact ⟨[], rc_nil _ s⟩
    | cons k ks =>
      rw [rc_cons, if_pos hx]
      cases EL x s.node_tag with
      | Fixed c => exact ih _ hxs
      | Atemp => exact ih _ hxs
      | Stemp => exact ih _ hxs
/- HOL4: good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_pref pref ∧ n < s.dim ⇒
  ∃s'. assign_Atemp_tag ks pref n s = (M_success (),s') ∧
  (∀m. if n = m ∧ EL n s.node_tag = Atemp then EL n s'.node_tag ≠ Atemp else EL m s'.node_tag = EL m s.node_tag) ∧
  no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧ s' = s with node_tag := s'.node_tag -/
theorem assign_Atemp_tag_correct (ks : List Nat) (pref : Nat → List Nat → Aux.RA (Option Nat)) (n : Nat) (s : ra_state) :
    good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_pref pref ∧ n < s.dim →
    ∃ s', assign_Atemp_tag ks pref n s = (M_success (),s') ∧
      (∀ m, if n = m ∧ EL n s.node_tag = Atemp then EL m s'.node_tag ≠ Atemp
        else EL m s'.node_tag = EL m s.node_tag) ∧
      no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} := by
  rintro ⟨hg, hc, hp, hn⟩
  obtain ⟨l1, l2, _⟩ := good_len hg hn
  have hbd : ∀ v, v ∈ EL n s.adj_ls → v < s.node_tag.length := fun v hv =>
    (good_len hg (good_adj_lt hg hn hv)).2.1
  have upd : ∀ t, t ≠ Atemp → EL n s.node_tag = Atemp → no_clash s.adj_ls (LUPDATE t n s.node_tag) →
      (∀ m, if n = m ∧ EL n s.node_tag = Atemp then EL m (LUPDATE t n s.node_tag) ≠ Atemp
        else EL m (LUPDATE t n s.node_tag) = EL m s.node_tag) ∧
      no_clash s.adj_ls (LUPDATE t n s.node_tag) ∧
      good_ra_state {s with node_tag := LUPDATE t n s.node_tag} := by
    intro t ht hA hcl
    refine ⟨fun m => ?_, hcl, good_tag hg _ (len_LUPDATE _ _ _)⟩
    rw [EL_LUPDATE]
    by_cases h : n = m
    · subst h; rw [if_pos ⟨rfl, hA⟩, if_pos ⟨rfl, l2⟩]; exact ht
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1.symm)]
  have fx : ∀ c ls, remove_colours (EL n s.adj_ls) ks s = (M_success ls, s) → c ∈ ls →
      no_clash s.adj_ls (LUPDATE (Fixed c) n s.node_tag) := by
    intro c ls hr hm
    refine no_clash_LUPDATE_Fixed _ _ _ _ ⟨hg.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, l1, ?_, hc⟩
    · have h2 : LENGTH s.node_tag = s.dim := hg.2.1
      rw [h2]; exact hg.2.2.2.2.2.2.1
    · intro m hm' he
      have := (remove_colours_success _ _ _ _ _ hr).2 m hm'
      rw [he] at this; exact this hm
  apply Ok_unit
  unfold assign_Atemp_tag
  refine Ok_bind (Ok_node_tag_sub l2 ?_)
  cases hA : EL n s.node_tag with
  | Fixed c =>
    refine Ok_ret ⟨fun m => ?_, hc, hg, rfl⟩
    simp
  | Stemp =>
    refine Ok_ret ⟨fun m => ?_, hc, hg, rfl⟩
    simp
  | Atemp =>
    rw [hA] at upd
    refine Ok_bind (Ok_adj_ls_sub l1 ?_)
    obtain ⟨ls, hr⟩ := remove_colours_succeeds (EL n s.adj_ls) ks s ((Aux.EVERY_iff _ _).2 hbd)
    refine Ok_bind (Ok_eq hr ?_)
    cases ls with
    | nil =>
      refine Ok_update_node_tag l2 ?_
      obtain ⟨u1, u2, u3⟩ := upd Stemp (by simp) rfl (no_clash_LUPDATE_Stemp _ _ _ hc)
      exact ⟨u1, u2, u3, rfl⟩
    | cons k ls =>
      obtain ⟨res, hr1, hr2⟩ := hp n (k :: ls) s hg
      refine Ok_bind (Ok_eq hr1 ?_)
      cases res with
      | none =>
        refine Ok_update_node_tag l2 ?_
        obtain ⟨u1, u2, u3⟩ := upd (Fixed k) (by simp) rfl (fx _ _ hr (by simp))
        exact ⟨u1, u2, u3, rfl⟩
      | some y =>
        refine Ok_update_node_tag l2 ?_
        obtain ⟨u1, u2, u3⟩ := upd (Fixed y) (by simp) rfl (fx _ _ hr hr2)
        exact ⟨u1, u2, u3, rfl⟩
/- HOL4: ∀ls s ks prefs. good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_pref prefs ∧ EVERY (λv. v < s.dim) ls ⇒
  ∃s'. st_ex_FOREACH ls (assign_Atemp_tag ks prefs) s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧
  good_ra_state s' ∧ s' = s with node_tag := s'.node_tag ∧
  (∀m. if MEM m ls ∧ EL m s.node_tag = Atemp then EL m s'.node_tag ≠ Atemp else EL m s'.node_tag = EL m s.node_tag) -/
theorem assign_Atemps_FOREACH_lem (ls : List Nat) (s : ra_state) (ks : List Nat)
    (prefs : Nat → List Nat → Aux.RA (Option Nat)) :
    good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_pref prefs ∧ EVERY (fun v => v < s.dim) ls →
    ∃ s', st_ex_FOREACH ls (assign_Atemp_tag ks prefs) s = (M_success (),s') ∧
      no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} ∧
      (∀ m, if MEM m ls ∧ EL m s.node_tag = Atemp then EL m s'.node_tag ≠ Atemp
        else EL m s'.node_tag = EL m s.node_tag) := by
  induction ls generalizing s with
  | nil =>
    rintro ⟨hg, hc, _, _⟩
    exact ⟨s, rfl, hc, hg, rfl, by simp⟩
  | cons x xs ih =>
    rintro ⟨hg, hc, hp, hx, hxs⟩
    obtain ⟨s1, e1, t1, c1, g1, f1⟩ := assign_Atemp_tag_correct ks prefs x s ⟨hg, hc, hp, hx⟩
    obtain ⟨s2, e2, c2, g2, f2, t2⟩ := ih s1 ⟨g1, c1, hp, by rw [(tag_dim f1).1]; exact hxs⟩
    refine ⟨s2, ?_, c2, g2, tag_trans f1 f2, fun m => ?_⟩
    · simp only [st_ex_FOREACH, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind, e1, e2]
    · have a := t1 m
      have b := t2 m
      clear f1 f2 t1 t2 e1 e2 g1 g2 c1 c2 ih
      simp only [List.mem_cons]
      by_cases h1 : x = m
      · subst h1
        by_cases h2 : EL x s.node_tag = Atemp <;> by_cases h3 : x ∈ xs <;> simp_all
      · by_cases h2 : EL m s.node_tag = Atemp <;> by_cases h3 : m ∈ xs <;> simp_all [Ne.symm h1]
/- HOL4: ∀k ls prefs s. good_ra_state s ∧ good_pref prefs ∧ no_clash s.adj_ls s.node_tag ⇒
  ∃s'. assign_Atemps k ls prefs s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧
  s' = s with node_tag := s'.node_tag ∧ EVERY (λn. n ≠ Atemp) s'.node_tag ∧
  ∀m. m < LENGTH s.node_tag ∧ EL m s.node_tag ≠ Atemp ⇒ EL m s'.node_tag = EL m s.node_tag -/
theorem assign_Atemps_correct (k : Nat) (ls : List Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) (s : ra_state) :
    good_ra_state s ∧ good_pref prefs ∧ no_clash s.adj_ls s.node_tag →
    ∃ s', assign_Atemps k ls prefs s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧
      good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} ∧ EVERY (fun n => n ≠ Atemp) s'.node_tag ∧
      ∀ m, m < LENGTH s.node_tag ∧ EL m s.node_tag ≠ Atemp → EL m s'.node_tag = EL m s.node_tag := by
  rintro ⟨hg, hp, hc⟩
  obtain ⟨s1, e1, c1, g1, f1, t1⟩ := assign_Atemps_FOREACH_lem (FILTER (fun n => n < s.dim) ls) s
    (GENLIST id k) prefs ⟨hg, hc, hp, (Aux.EVERY_iff _ _).2 fun x hx => ((mem_FILTER _ _ _).1 hx).2⟩
  obtain ⟨s2, e2, c2, g2, f2, t2⟩ := assign_Atemps_FOREACH_lem (GENLIST id s.dim) s1
    (GENLIST id k) prefs ⟨g1, c1, hp, (Aux.EVERY_iff _ _).2 fun x hx => by
      rw [(tag_dim f1).1]; exact (mem_GENLIST_id _ _).1 hx⟩
  refine ⟨s2, ?_, c2, g2, tag_trans f1 f2, ?_, ?_⟩
  · change ml_monadBase.st_ex_bind get_dim (fun d => ml_monadBase.st_ex_bind
      (st_ex_FOREACH (FILTER (fun n => n < d) ls) (assign_Atemp_tag (GENLIST id k) prefs))
      (fun _ => st_ex_FOREACH (GENLIST id d) (assign_Atemp_tag (GENLIST id k) prefs))) s = _
    simp only [ml_monadBase.st_ex_bind, get_dim, e1, e2]
  · rw [EVERY_EL]
    intro i hi
    have hi' : i < s.dim := by
      have h2 : LENGTH s2.node_tag = s2.dim := g2.2.1
      exact Nat.lt_of_lt_of_eq hi (h2.trans (tag_dim (tag_trans f1 f2)).1)
    have := t2 i
    by_cases h : EL i s1.node_tag = Atemp
    · rw [if_pos ⟨(mem_GENLIST_id _ _).2 hi', h⟩] at this; exact this
    · rw [if_neg (fun h' => h h'.2)] at this; rw [this]; exact h
  · intro m hm
    have a := t1 m
    have b := t2 m
    rw [if_neg (fun h' => hm.2 h'.2)] at a
    rw [if_neg (fun h' => hm.2 (a ▸ h'.2)), a] at b
    exact b
/- HOL4: ∀ls. (col:num) < h ∧ SORTED (λx y. x≤y) (h::ls) ⇒ ¬MEM col ls -/
theorem SORTED_HEAD_LT (ls : List Nat) (col h : Nat) :
    col < h ∧ SORTED (· ≤ ·) (h::ls) → ¬ MEM col ls := by
  induction ls generalizing h col with
  | nil => simp [MEM]
  | cons y ys ih =>
    rintro ⟨hcol, hs⟩ hmem
    rw [HOL.SORTED.eq_def] at hs
    have hy : h ≤ y := by simpa using hs.1
    have htail : SORTED (· ≤ ·) (y :: ys) := by simpa using hs.2
    simp [MEM] at hmem
    rcases hmem with hmem | hmem
    · subst col
      omega
    · exact (ih (h := y) (col := col) ⟨by omega, htail⟩) hmem
/- HOL4: ∀ls k k'. SORTED (λx y. x ≤ y) ls ⇒ k ≤ unbound_colour k ls ∧ ¬MEM (unbound_colour k ls) ls -/
theorem unbound_colour_correct {α : Type} (ls : List Nat) (k k' : Nat) :
    SORTED (· ≤ ·) ls → k ≤ unbound_colour k ls ∧ ¬ MEM (unbound_colour k ls) ls := by
  induction ls generalizing k with
  | nil => simp [unbound_colour, MEM]
  | cons x xs ih =>
    intro hs
    cases xs with
    | nil =>
      by_cases hlt : k < x
      · simp [unbound_colour, hlt, MEM]
        omega
      · by_cases heq : x = k
        · simp [unbound_colour, hlt, heq, MEM]
        · have hxk : x < k := by omega
          simp [unbound_colour, hlt, heq, MEM]
          omega
    | cons y ys =>
      rw [HOL.SORTED.eq_def] at hs
      have htail : SORTED (· ≤ ·) (y :: ys) := hs.2
      have hxy : x ≤ y := hs.1
      have hsorted_head : SORTED (· ≤ ·) (x :: y :: ys) := by
        simpa using hs
      clear hs
      by_cases hlt : k < x
      · have hno : ¬ MEM k (y :: ys) := SORTED_HEAD_LT (y :: ys) k x ⟨hlt, hsorted_head⟩
        have hstep : unbound_colour k (x :: y :: ys) = k := by
          rw [unbound_colour]
          simp [hlt]
        rw [hstep]
        simp [MEM, hno]
        omega
      · by_cases heq : x = k
        · have hkx : ¬ k < x := by simpa [heq] using hlt
          have hi := ih (k := k + 1) htail
          have hstep : unbound_colour k (x :: y :: ys) = unbound_colour (k + 1) (y :: ys) := by
            rw [unbound_colour]
            simp [hlt, heq]
          rw [hstep]
          constructor
          · omega
          · intro hm
            simp [MEM] at hm
            rcases hm with rfl | hm
            · omega
            · exact hi.2 (by simpa [MEM] using hm)
        · have hi := ih (k := k) htail
          have hxk : x < k := by omega
          have hstep : unbound_colour k (x :: y :: ys) = unbound_colour k (y :: ys) := by
            rw [unbound_colour]
            simp [hlt, heq]
          rw [hstep]
          constructor
          · exact hi.1
          · intro hm
            simp [MEM] at hm
            rcases hm with hm | hm
            · omega
            · exact hi.2 (by simpa [MEM] using hm)
/- HOL4: good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ n < s.dim ∧ good_neg_pref k prefs ⇒
  ∃s'. assign_Stemp_tag k prefs n s = (M_success (),s') ∧
  (∀m. if n = m ∧ EL n s.node_tag = Stemp then ∃k'. EL n s'.node_tag = Fixed k' ∧ k ≤ k' else EL m s'.node_tag = EL m s.node_tag) ∧
  no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧ s' = s with node_tag := s'.node_tag -/
theorem assign_Stemp_tag_correct (k : Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) (n : Nat) (s : ra_state) :
    good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ n < s.dim ∧ good_neg_pref k prefs →
    ∃ s', assign_Stemp_tag k prefs n s = (M_success (),s') ∧
      (∀ m, if n = m ∧ EL n s.node_tag = Stemp then ∃ k', EL n s'.node_tag = Fixed k' ∧ k ≤ k'
        else EL m s'.node_tag = EL m s.node_tag) ∧ no_clash s'.adj_ls s'.node_tag ∧
      good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} := by
  rintro ⟨hg, hc, hn, hp⟩
  obtain ⟨l1, l2, _⟩ := good_len hg hn
  have hbd : ∀ v, v ∈ EL n s.adj_ls → v < s.node_tag.length := fun v hv =>
    (good_len hg (good_adj_lt hg hn hv)).2.1
  let bads := mllist.sort (fun x y => x ≤ y) (MAP tag_col (MAP (fun i => EL i s.node_tag) (EL n s.adj_ls)))
  have upd : ∀ c, EL n s.node_tag = Stemp → c ∉ bads → k ≤ c →
      (∀ m, if n = m ∧ EL n s.node_tag = Stemp then
          ∃ k', EL n (LUPDATE (Fixed c) n s.node_tag) = Fixed k' ∧ k ≤ k'
        else EL m (LUPDATE (Fixed c) n s.node_tag) = EL m s.node_tag) ∧
      no_clash s.adj_ls (LUPDATE (Fixed c) n s.node_tag) ∧
      good_ra_state {s with node_tag := LUPDATE (Fixed c) n s.node_tag} := by
    intro c hS hcb hk
    refine ⟨fun m => ?_, ?_, good_tag hg _ (len_LUPDATE _ _ _)⟩
    · by_cases h : n = m
      · subst h; rw [if_pos ⟨rfl, hS⟩, EL_LUPDATE, if_pos ⟨rfl, l2⟩]; exact ⟨c, rfl, hk⟩
      · rw [if_neg (fun h' => h h'.1), EL_LUPDATE, if_neg (fun h' => h h'.1.symm)]
    · refine no_clash_LUPDATE_Fixed _ _ _ _ ⟨hg.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, l1, ?_, hc⟩
      · have h2 : LENGTH s.node_tag = s.dim := hg.2.1
        rw [h2]; exact hg.2.2.2.2.2.2.1
      · intro m hm he
        apply hcb
        refine (mllist.sort_MEM _ _ _).2 ?_
        refine List.mem_map.2 ⟨Fixed c, List.mem_map.2 ⟨m, hm.1, he⟩, rfl⟩
  apply Ok_unit
  unfold assign_Stemp_tag
  refine Ok_bind (Ok_node_tag_sub l2 ?_)
  cases hA : EL n s.node_tag with
  | Fixed c =>
    refine Ok_ret ⟨fun m => ?_, hc, hg, rfl⟩
    simp
  | Atemp =>
    refine Ok_ret ⟨fun m => ?_, hc, hg, rfl⟩
    simp
  | Stemp =>
    rw [hA] at upd
    refine Ok_bind (Ok_adj_ls_sub l1 ?_)
    refine Ok_bind (Ok_eq (st_ex_MAP_node_tag_sub _ s ((Aux.EVERY_iff _ _).2 hbd)) ?_)
    obtain ⟨res, hr1, hr2⟩ := hp n bads s hg
    refine Ok_bind (Ok_eq hr1 ?_)
    cases res with
    | none =>
      refine Ok_update_node_tag l2 ?_
      have hu := unbound_colour_correct (α := Unit) bads k 0 (sort_le_sorted _)
      obtain ⟨u1, u2, u3⟩ := upd _ rfl hu.2 hu.1
      exact ⟨u1, u2, u3, rfl⟩
    | some y =>
      refine Ok_update_node_tag l2 ?_
      obtain ⟨u1, u2, u3⟩ := upd y rfl hr2.1 hr2.2
      exact ⟨u1, u2, u3, rfl⟩
/- HOL4: ∀ls s k. good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ EVERY (λv. v < s.dim) ls ∧ good_neg_pref k prefs ⇒
  ∃s'. st_ex_FOREACH ls (assign_Stemp_tag k prefs) s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧
  good_ra_state s' ∧ (∀m. if MEM m ls ∧ EL m s.node_tag = Stemp then ∃k'. EL m s'.node_tag = Fixed k' ∧ k ≤ k' else EL m s'.node_tag = EL m s.node_tag) ∧
  s' = s with node_tag := s'.node_tag -/
theorem assign_Stemps_FOREACH_lem (ls : List Nat) (s : ra_state) (k : Nat)
    (prefs : Nat → List Nat → Aux.RA (Option Nat)) :
    good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ EVERY (fun v => v < s.dim) ls ∧ good_neg_pref k prefs →
    ∃ s', st_ex_FOREACH ls (assign_Stemp_tag k prefs) s = (M_success (),s') ∧
      no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧
      (∀ m, if MEM m ls ∧ EL m s.node_tag = Stemp then ∃ k', EL m s'.node_tag = Fixed k' ∧ k ≤ k'
        else EL m s'.node_tag = EL m s.node_tag) ∧ s' = {s with node_tag := s'.node_tag} := by
  induction ls generalizing s with
  | nil =>
    rintro ⟨hg, hc, _, _⟩
    exact ⟨s, rfl, hc, hg, by simp, rfl⟩
  | cons x xs ih =>
    rintro ⟨hg, hc, ⟨hx, hxs⟩, hp⟩
    obtain ⟨s1, e1, t1, c1, g1, f1⟩ := assign_Stemp_tag_correct k prefs x s ⟨hg, hc, hx, hp⟩
    obtain ⟨s2, e2, c2, g2, t2, f2⟩ := ih s1 ⟨g1, c1, by rw [(tag_dim f1).1]; exact hxs, hp⟩
    refine ⟨s2, ?_, c2, g2, fun m => ?_, tag_trans f1 f2⟩
    · simp only [st_ex_FOREACH, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind, e1, e2]
    · have a := t1 m
      have b := t2 m
      simp only [List.mem_cons]
      by_cases h1 : x = m
      · subst h1
        by_cases h2 : EL x s.node_tag = Stemp
        · rw [if_pos ⟨rfl, h2⟩] at a
          obtain ⟨k', hk', hk⟩ := a
          rw [if_neg (by rw [hk']; simp)] at b
          rw [if_pos ⟨Or.inl rfl, h2⟩]
          exact ⟨k', b.trans hk', hk⟩
        · rw [if_neg (fun h => h2 h.2)] at a
          rw [if_neg (by rw [a]; exact fun h => h2 h.2)] at b
          rw [if_neg (fun h => h2 h.2), b, a]
      · rw [if_neg (fun h => h1 h.1)] at a
        rw [a] at b
        simpa [Ne.symm h1] using b
/- HOL4: good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_neg_pref k prefs ⇒
  ∃s'. assign_Stemps k prefs s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧
  s' = s with node_tag := s'.node_tag ∧ ∀m. m < LENGTH s.node_tag ⇒ if EL m s.node_tag = Stemp then ∃k'. EL m s'.node_tag = Fixed k' ∧ k ≤ k' else EL m s'.node_tag = EL m s.node_tag -/
theorem assign_Stemps_correct (k : Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) (s : ra_state) :
    good_ra_state s ∧ no_clash s.adj_ls s.node_tag ∧ good_neg_pref k prefs →
    ∃ s', assign_Stemps k prefs s = (M_success (),s') ∧ no_clash s'.adj_ls s'.node_tag ∧ good_ra_state s' ∧
      s' = {s with node_tag := s'.node_tag} ∧
      ∀ m, m < LENGTH s.node_tag →
        if EL m s.node_tag = Stemp then ∃ k', EL m s'.node_tag = Fixed k' ∧ k ≤ k'
        else EL m s'.node_tag = EL m s.node_tag := by
  rintro ⟨hg, hc, hp⟩
  obtain ⟨s1, e1, c1, g1, t1, f1⟩ := assign_Stemps_FOREACH_lem (GENLIST id s.dim) s k prefs
    ⟨hg, hc, (Aux.EVERY_iff _ _).2 fun x hx => (mem_GENLIST_id _ _).1 hx, hp⟩
  refine ⟨s1, ?_, c1, g1, f1, fun m hm => ?_⟩
  · change ml_monadBase.st_ex_bind get_dim (fun d =>
      st_ex_FOREACH (GENLIST id d) (assign_Stemp_tag k prefs)) s = _
    simp only [ml_monadBase.st_ex_bind, get_dim, e1]
  · have h2 : LENGTH s.node_tag = s.dim := hg.2.1
    rw [h2] at hm
    have := t1 m
    simpa only [mem_GENLIST_id, hm, true_and] using this
/- HOL4: ∀x ks s. ∃res. first_match_col ks x s = (res,s) ∧ case res of M_failure v => v = Subscript | M_success (SOME k) => MEM k ks | _ => T -/
theorem first_match_col_correct (x : List Nat) (ks : List Nat) (s : ra_state) :
    ∃ res, first_match_col ks x s = (res,s) ∧
      match res with | .M_failure v => v = Subscript | .M_success (some k) => MEM k ks | _ => True := by
  induction x with
  | nil => exact ⟨M_success none, rfl, trivial⟩
  | cons y ys ih =>
    by_cases hy : y < s.node_tag.length
    · rw [show first_match_col ks (y :: ys) s = _ from bind_tag_ok hy]
      cases ht : EL y s.node_tag with
      | Fixed m =>
        by_cases hm : MEM m ks
        · exact ⟨M_success (some m), by simp only [if_pos hm]; rfl, hm⟩
        · simpa only [if_neg hm] using ih
      | Atemp => exact ih
      | Stemp => exact ih
    · exact ⟨M_failure Subscript, bind_tag_fail hy, rfl⟩
/- HOL4: ∀n s. good_ra_state s ∧ n < s.dim ⇒ ∃v. coalesce_root n s = (M_success v,s) -/
theorem coalesce_root_success (n : Nat) (s : ra_state) :
    good_ra_state s ∧ n < s.dim → ∃ v, coalesce_root n s = (M_success v,s) := by
  rintro ⟨hg, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Ok_st'
    rw [coalesce_root]
    refine Ok_bind (Ok_coalesced_sub (good_len hg hn).2.2.2.1 ?_)
    refine Ok_bind (Ok_is_Fixed (good_len hg (good_coal_lt hg hn)).2.1 fun b => ?_)
    refine Ok_ite (fun _ => Ok_ret rfl) (fun _ => Ok_ite (fun _ => Ok_ret rfl) (fun h => ?_))
    obtain ⟨v, hv⟩ := ih _ (Nat.lt_of_not_le h) (good_coal_lt hg hn)
    exact Ok_eq hv rfl
/- HOL4: ∀t. good_pref (biased_pref t) -/
theorem good_pref_biased_pref (t : spt (List Nat)) : good_pref (biased_pref t) := by
  intro n ks s hg
  apply Ok_st
  unfold biased_pref
  refine Ok_bind (Ok_eq (a := s.dim) (s' := s) rfl ?_)
  refine Ok_ite (fun hn => ?_) (fun _ => Ok_ret ⟨rfl, trivial⟩)
  obtain ⟨v, hv⟩ := coalesce_root_success n s ⟨hg, hn⟩
  refine Ok_bind (Ok_eq hv ?_)
  have key : ∀ vs, Ok (handle_Subscript (first_match_col ks vs) (st_ex_return none)) s (fun a s' => s' = s ∧
      match a with | none => True | some k => MEM k ks) := ?_
  · dsimp only
    refine (key _).mono fun a s' h => ⟨h.1, ?_⟩
    cases a with
    | none => trivial
    | some k => exact h.2
  intro vs
  obtain ⟨res, h1, h2⟩ := first_match_col_correct vs ks s
  cases res with
  | M_success o =>
    refine ⟨o, s, ?_, rfl, ?_⟩
    · unfold handle_Subscript; rw [h1]
    · cases o with
      | none => trivial
      | some k => exact h2
  | M_failure e =>
    cases h2
    refine ⟨none, s, ?_, rfl, trivial⟩
    unfold handle_Subscript; rw [h1]; rfl
/- HOL4: sp_inverts f g ∧ x ∉ domain f ∧ y ∉ domain g ⇒ sp_inverts (insert x y f) (insert y x g) -/
theorem sp_inverts_insert (f g : spt Nat) (x y : Nat) :
    sp_inverts f g ∧ x ∉ sptree.domain f ∧ y ∉ sptree.domain g →
    sp_inverts (sptree.insert x y f) (sptree.insert y x g) := by
  rintro ⟨h, _, hy⟩ m fm hm
  rw [Aux.lookup_insert] at hm ⊢
  by_cases h1 : m = x
  · rw [if_pos h1] at hm; cases hm; rw [if_pos rfl, h1]
  · rw [if_neg h1] at hm
    have h2 := h m fm hm
    have : fm ≠ y := by
      rintro rfl; exact hy ((Aux.mem_domain _ _).2 ⟨m, h2⟩)
    rw [if_neg this]; exact h2

theorem _root_.Aux.M12PartE.lr_dom (ls : List Nat) : ∀ (ta fa : spt Nat) (n x : Nat),
    sptree.domain (list_remap ls (ta, fa, n)).1 x ↔ sptree.domain ta x ∨ x ∈ ls := by
  induction ls with
  | nil => intro ta fa n x; simp [list_remap]
  | cons y ys ih =>
    intro ta fa n x
    cases h : sptree.lookup y ta with
    | some v =>
      simp only [list_remap, h, ih, List.mem_cons]
      have : sptree.domain ta y := (dom_iff _ _).2 (by rw [h]; simp)
      grind
    | none =>
      simp only [list_remap, h, ih, dom_insert, List.mem_cons]
      grind

theorem _root_.Aux.M12PartE.mb_ind (P : spt Nat × spt Nat × Nat → Prop)
    (h : ∀ ls t, P t → P (list_remap ls t)) (ct : clash_tree) : ∀ t, P t → P (mk_bij_aux ct t) := by
  induction ct with
  | Delta w r => intro t ht; exact h _ _ (h _ _ ht)
  | Set s => intro t ht; exact h _ _ ht
  | Branch o t1 t2 ih1 ih2 =>
    intro t ht
    cases o with
    | none => exact ih2 _ (ih1 _ ht)
    | some s => exact h _ _ (ih2 _ (ih1 _ ht))
  | Seq t1 t2 ih1 ih2 => intro t ht; exact ih1 _ (ih2 _ ht)

theorem _root_.Aux.M12PartE.mb_dom (ct : clash_tree) : ∀ (t : spt Nat × spt Nat × Nat) (x : Nat),
    sptree.domain (mk_bij_aux ct t).1 x ↔ sptree.domain t.1 x ∨ in_clash_tree ct x := by
  have lr : ∀ ls (t : spt Nat × spt Nat × Nat) x,
      sptree.domain (list_remap ls t).1 x ↔ sptree.domain t.1 x ∨ x ∈ ls := fun ls t x => lr_dom ls _ _ _ x
  induction ct with
  | Delta w r => intro t x; simp only [mk_bij_aux, lr, in_clash_tree]; grind
  | Set s => intro t x; simp only [mk_bij_aux, lr, in_clash_tree, mem_keys]; rfl
  | Branch o t1 t2 ih1 ih2 =>
    intro t x
    cases o with
    | none => simp only [mk_bij_aux, ih1, ih2, in_clash_tree]; grind
    | some s =>
      simp only [mk_bij_aux, lr, ih1, ih2, in_clash_tree, mem_keys]
      rw [show (x ∈ sptree.domain s) = sptree.domain s x from rfl]; grind
  | Seq t1 t2 ih1 ih2 => intro t x; simp only [mk_bij_aux, ih1, ih2, in_clash_tree]; grind

theorem _root_.Aux.M12PartE.lr_wf (ls : List Nat) : ∀ (t : spt Nat × spt Nat × Nat),
    (sptree.wf t.1 ∧ sptree.wf t.2.1) →
      sptree.wf (list_remap ls t).1 ∧ sptree.wf (list_remap ls t).2.1 := by
  induction ls with
  | nil => intro t h; exact h
  | cons y ys ih =>
    rintro ⟨ta, fa, n⟩ h
    cases hl : sptree.lookup y ta with
    | some v => simp only [list_remap, hl]; exact ih _ h
    | none =>
      simp only [list_remap, hl]
      exact ih _ ⟨Aux.M3PartA.wf_insert _ _ _ h.1, Aux.M3PartA.wf_insert _ _ _ h.2⟩

/-- The invariant of the bijection computed by `mk_bij`. -/
def _root_.Aux.M12PartE.BI (t : spt Nat × spt Nat × Nat) : Prop :=
  (∀ x y, sptree.lookup x t.1 = some y ↔ sptree.lookup y t.2.1 = some x) ∧
  ∀ y, sptree.lookup y t.2.1 ≠ none ↔ y < t.2.2

theorem _root_.Aux.M12PartE.lr_BI (ls : List Nat) : ∀ (t : spt Nat × spt Nat × Nat), BI t → BI (list_remap ls t) := by
  induction ls with
  | nil => intro t h; exact h
  | cons z zs ih =>
    rintro ⟨ta, fa, n⟩ h
    cases hl : sptree.lookup z ta with
    | some v => simp only [list_remap, hl]; exact ih _ h
    | none =>
      simp only [list_remap, hl]
      apply ih
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      have hn : sptree.lookup n fa = none := by
        have := h2 n; simpa using this
      constructor
      · intro x y
        simp only [Aux.lookup_insert]
        by_cases hx : x = z <;> by_cases hy : y = n
        · simp [hx, hy]
        · subst hx
          have := h1 x y
          rw [hl] at this
          simp only [if_neg hy, if_pos]
          constructor
          · intro h; cases h; exact absurd rfl hy
          · intro h; exact absurd (this.2 h) (by simp)
        · subst hy
          have := h1 x y
          rw [hn] at this
          simp only [if_neg hx, if_pos]
          constructor
          · intro h; exact absurd (this.1 h) (by simp)
          · intro h; cases h; exact absurd rfl hx
        · simp only [if_neg hx, if_neg hy]; exact h1 x y
      · intro y
        simp only [Aux.lookup_insert]
        by_cases hy : y = n
        · simp [hy]
        · rw [if_neg hy, h2 y]; omega
/- HOL4: ∀ls ta fa n ta' fa' n'. list_remap ls (ta,fa,n) = (ta',fa',n') ⇒ domain ta' = domain ta ∪ set ls -/
theorem list_remap_domain (ls : List Nat) (ta fa ta' fa' : spt Nat) (n n' : Nat) :
    list_remap ls (ta,fa,n) = (ta',fa',n') →
    sptree.domain ta' = HOL.UNION (sptree.domain ta) (HOL.LIST_TO_SET ls) := by
  intro h
  apply Aux.set_ext; intro x
  have := lr_dom ls ta fa n x
  rw [h] at this; exact this
/- HOL4: ∀ct ta fa n ta' fa' n'. mk_bij_aux ct (ta,fa,n) = (ta',fa',n') ⇒ domain ta' = domain ta ∪ {x | in_clash_tree ct x} -/
theorem mk_bij_aux_domain (ct : clash_tree) (ta fa ta' fa' : spt Nat) (n n' : Nat) :
    mk_bij_aux ct (ta,fa,n) = (ta',fa',n') →
    sptree.domain ta' = HOL.UNION (sptree.domain ta) (fun x => in_clash_tree ct x) := by
  intro h
  apply Aux.set_ext; intro x
  have := mb_dom ct (ta, fa, n) x
  rw [h] at this; exact this
/- HOL4: ∀l ta fa n ta' fa' n'. list_remap l (ta,fa,n) = (ta',fa',n') ∧ wf ta ∧ wf fa ⇒ wf ta' ∧ wf fa' -/
theorem list_remap_wf (l : List Nat) (ta fa ta' fa' : spt Nat) (n n' : Nat) :
    list_remap l (ta,fa,n) = (ta',fa',n') ∧ sptree.wf ta ∧ sptree.wf fa →
    sptree.wf ta' ∧ sptree.wf fa' := by
  rintro ⟨h, hw⟩
  have := lr_wf l (ta, fa, n) hw
  rw [h] at this; exact this
/- HOL4: ∀ct ta fa n ta' fa' n'. mk_bij_aux ct (ta,fa,n) = (ta',fa',n') ∧ wf ta ∧ wf fa ⇒ Abbrev (wf ta' ∧ wf fa') -/
theorem mk_bij_aux_wf (ct : clash_tree) (ta fa ta' fa' : spt Nat) (n n' : Nat) :
    mk_bij_aux ct (ta,fa,n) = (ta',fa',n') ∧ sptree.wf ta ∧ sptree.wf fa →
    HOL.Abbrev (sptree.wf ta' ∧ sptree.wf fa') := by
  rintro ⟨h, hw⟩
  have := mb_ind (fun t => sptree.wf t.1 ∧ sptree.wf t.2.1) lr_wf ct (ta, fa, n) hw
  rw [h] at this; exact this
/- HOL4: is_subgraph s s -/
theorem is_subgraph_refl (s : List (List Nat)) : is_subgraph s s := by
  intro x y h
  exact h
/- HOL4: is_subgraph s s' ∧ is_subgraph s' s'' ⇒ is_subgraph s s'' -/
theorem is_subgraph_trans (s s' s'' : List (List Nat)) :
    is_subgraph s s' ∧ is_subgraph s' s'' → is_subgraph s s'' := by
  rintro ⟨h1, h2⟩ x y h
  exact h2 x y (h1 x y h)
/- HOL4: a:num > b ∧ b > c ⇒ a > c -/
theorem GT_TRANS (a b c : Nat) : a > b ∧ b > c → a > c := by omega
/- HOL4: SORTED $> (x:num::L) ⇔ SORTED $> L ∧ ∀y. MEM y L ⇒ x > y -/
theorem GT_sorted_eq (x : Nat) (L : List Nat) :
    SORTED (· > ·) (x :: L) ↔ SORTED (· > ·) L ∧ ∀ y, MEM y L → x > y := by
  cases L with
  | nil => simp [HOL.SORTED.eq_def]
  | cons y ys =>
    rw [HOL.SORTED.eq_def]
    change (x > y ∧ SORTED (· > ·) (y :: ys)) ↔ _
    constructor
    · rintro ⟨hxy, hs⟩
      refine ⟨hs, ?_⟩
      intro z hz
      simp [MEM] at hz
      rcases hz with rfl | hz
      · exact hxy
      · have hyz : y > z := (GT_sorted_eq y ys).mp hs |>.2 z hz
        exact GT_TRANS x y z ⟨hxy, hyz⟩
    · rintro ⟨hs, hmem⟩
      refine ⟨hmem y (by simp [MEM]), hs⟩
theorem _root_.Aux.M12PartE.sorted_pw (l : List Nat) : SORTED (· > ·) l ↔ l.Pairwise (· > ·) := by
  induction l with
  | nil => simp [SORTED]
  | cons x xs ih => rw [GT_sorted_eq, ih, List.pairwise_cons]; exact and_comm

/- HOL4: ∀ls acc. SORTED $> ls ∧ SORTED $> (REVERSE acc) ∧ SORTED $> (REVERSE acc ++ ls) ∧ EVERY (λy. y > x) acc ⇒ hide (SORTED $> (sorted_insert x acc ls) ∧ ∀z. MEM z (sorted_insert x acc ls) ⇔ x = z ∨ MEM z ls ∨ MEM z acc) -/
theorem sorted_insert_correct_lem (ls acc : List Nat) (x : Nat) :
    SORTED (· > ·) ls ∧ SORTED (· > ·) (REVERSE acc) ∧ SORTED (· > ·) (REVERSE acc ++ ls) ∧
    EVERY (fun y => y > x) acc →
    hide (SORTED (· > ·) (sorted_insert x acc ls) ∧
      ∀ z, MEM z (sorted_insert x acc ls) ↔ x = z ∨ MEM z ls ∨ MEM z acc) := by
  show _ → (_ ∧ _)
  induction ls generalizing acc with
  | nil =>
    rintro ⟨_, h2, _, h4⟩
    rw [Aux.EVERY_iff] at h4
    rw [sorted_pw] at h2 ⊢
    simp only [sorted_insert]
    constructor
    · rw [List.reverse_cons, List.pairwise_append]
      exact ⟨h2, by simp, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact h4 a (List.mem_reverse.1 ha)⟩
    · intro z
      show z ∈ (x :: acc).reverse ↔ x = z ∨ z ∈ [] ∨ z ∈ acc
      simp only [List.mem_reverse, List.mem_cons, List.not_mem_nil, false_or, eq_comm]
  | cons y ys ih =>
    rintro ⟨h1, h2, h3, h4⟩
    simp only [sorted_insert]
    by_cases hxy : x = y
    · rw [if_pos hxy]
      refine ⟨h3, fun z => ?_⟩
      simp only [List.mem_append, List.mem_reverse, List.mem_cons]
      grind
    · rw [if_neg hxy]
      by_cases hgt : x > y
      · rw [if_pos hgt]
        refine ⟨?_, fun z => ?_⟩
        · rw [sorted_pw] at h1 h2 h3 ⊢
          rw [Aux.EVERY_iff] at h4
          rw [List.pairwise_append] at h3 ⊢
          refine ⟨h2, List.pairwise_cons.2 ⟨fun b hb => ?_, h1⟩, fun a ha b hb => ?_⟩
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact hgt
            · have : y > b := (List.pairwise_cons.1 h1).1 b hb
              exact Nat.lt_trans this hgt
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact h4 a (List.mem_reverse.1 ha)
            · exact h3.2.2 a ha b hb
        · simp only [List.mem_append, List.mem_reverse, List.mem_cons]
          grind
      · rw [if_neg hgt]
        have e : (y :: acc).reverse ++ ys = acc.reverse ++ y :: ys := by simp
        have h3' := h3
        rw [sorted_pw, ← e, List.pairwise_append] at h3'
        obtain ⟨i1, i2⟩ := ih (y :: acc) ⟨((GT_sorted_eq _ _).1 h1).1, (sorted_pw _).2 h3'.1,
          by show SORTED _ ((y :: acc).reverse ++ ys); rw [e]; exact h3,
          (Aux.EVERY_iff _ _).2 fun a ha => by
            rw [Aux.EVERY_iff] at h4
            rcases List.mem_cons.1 ha with rfl | ha
            · omega
            · exact h4 a ha⟩
        refine ⟨i1, fun z => ?_⟩
        rw [i2]; simp only [List.mem_cons]; grind
/- HOL4: ∀ls. SORTED $> ls ⇒ SORTED $> (sorted_insert x [] ls) ∧ ∀z. MEM z (sorted_insert x [] ls) ⇔ x = z ∨ MEM z ls -/
theorem sorted_insert_correct (ls : List Nat) (x : Nat) :
    SORTED (· > ·) ls → SORTED (· > ·) (sorted_insert x [] ls) ∧
      ∀ z, MEM z (sorted_insert x [] ls) ↔ x = z ∨ MEM z ls := by
  intro hs
  have h := sorted_insert_correct_lem ls [] x
    ⟨hs, by simp only [List.reverse_nil]; trivial,
      by simpa using hs, by exact True.intro⟩
  simpa [hide] using h
/- HOL4: ∀ls. SORTED $> ls ⇒ (sorted_mem x ls ⇔ MEM x ls) -/
theorem sorted_mem_correct (ls : List Nat) (x : Nat) : SORTED (· > ·) ls → (sorted_mem x ls ↔ MEM x ls) := by
  induction ls with
  | nil => simp [sorted_mem, MEM]
  | cons y ys ih =>
    intro hs
    have hs' := (GT_sorted_eq y ys).mp hs
    by_cases hxy : x = y
    · subst x
      simp [sorted_mem, MEM]
    · by_cases hyx : x > y
      · have hnmem : ¬ MEM x ys := by
          intro hm
          have htail := hs'.2 x hm
          omega
        simp [sorted_mem, MEM, hxy, hyx, hnmem]
      · have htail : SORTED (· > ·) ys := hs'.1
        simp [sorted_mem, MEM, hxy, hyx, ih htail]
/- HOL4: good_ra_state s ∧ y < s.dim ∧ x < s.dim ⇒ ∃s'. insert_edge x y s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with adj_ls := s'.adj_ls ∧ ∀a b. has_edge s'.adj_ls a b ⇔ (a=x ∧ b=y) ∨ (a=y ∧ b=x) ∨ has_edge s.adj_ls a b -/
theorem insert_edge_succeeds (s : ra_state) (y x : Nat) :
    good_ra_state s ∧ y < s.dim ∧ x < s.dim →
    ∃ s', insert_edge x y s = (M_success (),s') ∧ good_ra_state s' ∧ s' = {s with adj_ls := s'.adj_ls} ∧
      ∀ a b, has_edge s'.adj_ls a b ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ has_edge s.adj_ls a b := by
  rintro ⟨hg, hy, hx⟩
  have lx := (good_len hg hx).1
  have ly := (good_len hg hy).1
  obtain ⟨ix1, ix2⟩ := sorted_insert_correct (EL x s.adj_ls) y (good_adj_sorted hg hx)
  obtain ⟨iy1, iy2⟩ := sorted_insert_correct (EL y s.adj_ls) x (good_adj_sorted hg hy)
  obtain ⟨L2, hL2⟩ : ∃ L, L = LUPDATE (sorted_insert x [] (EL y s.adj_ls)) y
    (LUPDATE (sorted_insert y [] (EL x s.adj_ls)) x s.adj_ls) := ⟨_, rfl⟩
  have hlen : L2.length = s.adj_ls.length := by rw [hL2, len_LUPDATE, len_LUPDATE]
  have hel : ∀ a, EL a L2 = if a = y then sorted_insert x [] (EL y s.adj_ls) else
      if a = x then sorted_insert y [] (EL x s.adj_ls) else EL a s.adj_ls := by
    intro a; rw [hL2, EL_LUPDATE, EL_LUPDATE, len_LUPDATE]; simp only [lx, ly, and_true]
  have hedge : ∀ a b, has_edge L2 a b ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ has_edge s.adj_ls a b := by
    intro a b
    show (a < L2.length ∧ b < L2.length ∧ b ∈ EL a L2) ↔
      _ ∨ _ ∨ (a < s.adj_ls.length ∧ b < s.adj_ls.length ∧ b ∈ EL a s.adj_ls)
    rw [hlen, hel]
    by_cases ha : a = y
    · subst ha
      rw [if_pos rfl, show (b ∈ sorted_insert x [] (EL a s.adj_ls)) = _ from propext (iy2 b)]; grind
    · by_cases ha' : a = x
      · subst ha'
        rw [if_neg ha, if_pos rfl, show (b ∈ sorted_insert y [] (EL a s.adj_ls)) = _ from propext (ix2 b)]
        grind
      · rw [if_neg ha, if_neg ha']; grind
  have hgood : good_ra_state {s with adj_ls := L2} := by
    have hu : undirected s.adj_ls := hg.2.2.2.2.2.2.2.2.2.2.2.2.2
    have b1 := fun v (hv : v ∈ EL x s.adj_ls) => good_adj_lt hg hx hv
    have b2 := fun v (hv : v ∈ EL y s.adj_ls) => good_adj_lt hg hy hv
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hg
    refine ⟨hlen.trans g1, g2, g3, g4, g5, g6, ?_, ?_, g9, g10, g11, g12, g13, ?_⟩
    · show EVERY _ L2
      rw [hL2]
      refine EVERY_LUPDATE _ (EVERY_LUPDATE _ g7 ?_) ?_
      · rw [Aux.EVERY_iff]; intro v hv
        rcases (ix2 v).1 hv with rfl | hv
        · exact hy
        · exact b1 v hv
      · rw [Aux.EVERY_iff]; intro v hv
        rcases (iy2 v).1 hv with rfl | hv
        · exact hx
        · exact b2 v hv
    · show EVERY _ L2
      rw [hL2]
      exact EVERY_LUPDATE _ (EVERY_LUPDATE _ g8 ix1) iy1
    · intro a b h
      rw [hedge] at h ⊢
      rcases h with h | h | h
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr (Or.inr (hu _ _ h))
  subst hL2
  apply Ok_unit
  unfold insert_edge
  refine Ok_bind (Ok_adj_ls_sub lx (Ok_bind (Ok_adj_ls_sub ly (Ok_seq (Ok_update_adj_ls lx ?_)))))
  refine Ok_update_adj_ls (by show y < (LUPDATE _ _ _).length; rw [len_LUPDATE]; exact ly) ?_
  exact ⟨hgood, rfl, hedge⟩
/- HOL4: ∀ys x s. good_ra_state s ∧ x < s.dim ∧ EVERY (λy. y < s.dim) ys ⇒ ∃s'. list_insert_edge x ys s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with adj_ls := s'.adj_ls ∧ ∀a b. has_edge s'.adj_ls a b ⇔ a=x ∧ MEM b ys ∨ b=x ∧ MEM a ys ∨ has_edge s.adj_ls a b -/
theorem list_insert_edge_succeeds (ys : List Nat) (x : Nat) (s : ra_state) :
    good_ra_state s ∧ x < s.dim ∧ EVERY (fun y => y < s.dim) ys →
    ∃ s', list_insert_edge x ys s = (M_success (),s') ∧ good_ra_state s' ∧ s' = {s with adj_ls := s'.adj_ls} ∧
      ∀ a b, has_edge s'.adj_ls a b ↔ (a = x ∧ MEM b ys) ∨ (b = x ∧ MEM a ys) ∨ has_edge s.adj_ls a b := by
  induction ys generalizing s with
  | nil => rintro ⟨hg, _, _⟩; exact ⟨s, rfl, hg, rfl, by simp⟩
  | cons y ys ih =>
    rintro ⟨hg, hx, hy, hys⟩
    obtain ⟨s1, e1, g1, f1, h1⟩ := insert_edge_succeeds s y x ⟨hg, hy, hx⟩
    have d := adj_dim f1
    obtain ⟨s2, e2, g2, f2, h2⟩ := ih s1 ⟨g1, d ▸ hx, d ▸ hys⟩
    refine ⟨s2, ?_, g2, adj_trans f1 f2, fun a b => ?_⟩
    · simp only [list_insert_edge, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind, e1, e2]
    · rw [h2, h1]; simp only [List.mem_cons]; clear h1 h2 e1 e2 f1 f2 g1 g2 ih; grind
/- HOL4: ∀ls s. good_ra_state s ∧ EVERY (λy. y < s.dim) ls ⇒ ∃s'. clique_insert_edge ls s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with adj_ls := s'.adj_ls ∧ is_clique ls s'.adj_ls ∧ is_subgraph s.adj_ls s'.adj_ls -/
theorem clique_insert_edge_succeeds (ls : List Nat) (s : ra_state) :
    good_ra_state s ∧ EVERY (fun y => y < s.dim) ls →
    ∃ s', clique_insert_edge ls s = (M_success (),s') ∧ good_ra_state s' ∧ s' = {s with adj_ls := s'.adj_ls} ∧
      is_clique ls s'.adj_ls ∧ is_subgraph s.adj_ls s'.adj_ls := by
  induction ls generalizing s with
  | nil => rintro ⟨hg, _⟩; exact ⟨s, rfl, hg, rfl, by intro x y h; simp at h, is_subgraph_refl _⟩
  | cons x xs ih =>
    rintro ⟨hg, hx, hxs⟩
    obtain ⟨s1, e1, g1, f1, h1⟩ := list_insert_edge_succeeds xs x s ⟨hg, hx, hxs⟩
    have d := adj_dim f1
    obtain ⟨s2, e2, g2, f2, c2, h2⟩ := ih s1 ⟨g1, d ▸ hxs⟩
    refine ⟨s2, ?_, g2, adj_trans f1 f2, ?_, fun a b h => h2 _ _ ((h1 a b).2 (Or.inr (Or.inr h)))⟩
    · simp only [clique_insert_edge, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind, e1, e2]
    · rintro a b ⟨ha, hb, hab⟩
      replace ha := List.mem_cons.1 ha
      replace hb := List.mem_cons.1 hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact h2 _ _ ((h1 _ _).2 (Or.inl ⟨rfl, hb⟩))
      · exact h2 _ _ ((h1 _ _).2 (Or.inr (Or.inl ⟨rfl, ha⟩)))
      · exact c2 a b ⟨ha, hb, hab⟩
/- HOL4: ∀ls cli s. good_ra_state s ∧ is_clique cli s.adj_ls ∧ EVERY (λy. y < s.dim) ls ∧ ALL_DISTINCT cli ∧ EVERY (λy. y < s.dim) cli ⇒ ∃cli' s'. extend_clique ls cli s = (M_success cli',s') ∧ good_ra_state s' ∧ ALL_DISTINCT cli' ∧ s' = s with adj_ls := s'.adj_ls ∧ set cli' = set (cli ++ ls) ∧ is_clique cli' s'.adj_ls ∧ is_subgraph s.adj_ls s'.adj_ls -/
theorem extend_clique_succeeds (ls cli : List Nat) (s : ra_state) :
    good_ra_state s ∧ is_clique cli s.adj_ls ∧ EVERY (fun y => y < s.dim) ls ∧ ALL_DISTINCT cli ∧ EVERY (fun y => y < s.dim) cli →
    ∃ cli' s', extend_clique ls cli s = (M_success cli',s') ∧ good_ra_state s' ∧ ALL_DISTINCT cli' ∧
      s' = {s with adj_ls := s'.adj_ls} ∧ HOL.LIST_TO_SET cli' = HOL.LIST_TO_SET (cli ++ ls) ∧
      is_clique cli' s'.adj_ls ∧ is_subgraph s.adj_ls s'.adj_ls := by
  induction ls generalizing s cli with
  | nil =>
    rintro ⟨hg, hc, _, hd, _⟩
    exact ⟨cli, s, rfl, hg, hd, rfl, by rw [List.append_nil], hc, is_subgraph_refl _⟩
  | cons x xs ih =>
    rintro ⟨hg, hc, ⟨hx, hxs⟩, hd, hb⟩
    by_cases hm : MEM x cli
    · obtain ⟨cli', s', e, g, d, f, hs, c, sub⟩ := ih cli s ⟨hg, hc, hxs, hd, hb⟩
      refine ⟨cli', s', ?_, g, d, f, hs.trans ?_, c, sub⟩
      · simp only [extend_clique, if_pos hm, e]
      · apply Aux.set_ext; intro z
        show z ∈ cli ++ xs ↔ z ∈ cli ++ x :: xs
        simp only [List.mem_append, List.mem_cons]; grind
    · obtain ⟨s1, e1, g1, f1, h1⟩ := list_insert_edge_succeeds cli x s ⟨hg, hx, hb⟩
      have dm := adj_dim f1
      have hc' : is_clique (x :: cli) s1.adj_ls := by
        rintro a b ⟨ha, hb, hab⟩
        replace ha := List.mem_cons.1 ha
        replace hb := List.mem_cons.1 hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (h1 _ _).2 (Or.inl ⟨rfl, hb⟩)
        · exact (h1 _ _).2 (Or.inr (Or.inl ⟨rfl, ha⟩))
        · exact (h1 _ _).2 (Or.inr (Or.inr (hc a b ⟨ha, hb, hab⟩)))
      obtain ⟨cli', s', e, g, d, f, hs, c, sub⟩ := ih (x :: cli) s1 ⟨g1, hc', dm ▸ hxs,
        (Aux.ALL_DISTINCT_iff _).2 (List.nodup_cons.2 ⟨hm, (Aux.ALL_DISTINCT_iff _).1 hd⟩), dm ▸ hx, dm ▸ hb⟩
      refine ⟨cli', s', ?_, g, d, adj_trans f1 f, hs.trans ?_, c,
        fun a b h => sub _ _ ((h1 a b).2 (Or.inr (Or.inr h)))⟩
      · simp only [extend_clique, if_neg hm, ml_monadBase.st_ex_bind, e1, e]
      · apply Aux.set_ext; intro z
        show z ∈ (x :: cli) ++ xs ↔ z ∈ cli ++ x :: xs
        simp only [List.mem_append, List.mem_cons]; grind
/- HOL4: ∀f s' t s. INJ f s' t ∧ s ⊆ s' ⇒ INJ f s t -/
theorem INJ_less {α β : Type} (f : α → β) (s' s : HOL.set α) (t : HOL.set β) :
    HOL.INJ f s' t ∧ HOL.SUBSET s s' → HOL.INJ f s t := by
  rintro ⟨hinj, hsub⟩
  constructor
  · intro x hx
    exact hinj.1 x (hsub x hx)
  · intro x y hx hy hxy
    exact hinj.2 x y (hsub x hx) (hsub y hy) hxy
/- HOL4: ∀ls live flive col. domain flive = IMAGE col (domain live) ∧ INJ col (set ls ∪ domain live) UNIV ⇒ ∃livein flivein. check_partial_col col ls live flive = SOME (livein,flivein) ∧ domain flivein = IMAGE col (domain livein) -/
theorem check_partial_col_success (ls : List Nat) (live flive : num_set) (col : Nat → Nat) :
    sptree.domain flive = HOL.IMAGE col (sptree.domain live) ∧
      HOL.INJ col (HOL.UNION (HOL.LIST_TO_SET ls) (sptree.domain live)) HOL.UNIV →
    ∃ livein flivein, check_partial_col col ls live flive = some (livein,flivein) ∧
      sptree.domain flivein = HOL.IMAGE col (sptree.domain livein) := by
  induction ls generalizing live flive with
  | nil => rintro ⟨h, _⟩; exact ⟨live, flive, rfl, h⟩
  | cons x xs ih =>
    rintro ⟨h, _, hinj⟩
    cases hl : sptree.lookup x live with
    | some v =>
      simp only [check_partial_col, hl]
      refine ih live flive ⟨h, fun _ _ => trivial, fun a b ha hb => hinj a b ?_ ?_⟩
      · exact ha.imp (fun h => List.mem_cons_of_mem _ h) id
      · exact hb.imp (fun h => List.mem_cons_of_mem _ h) id
    | none =>
      have hf : sptree.lookup (col x) flive = none := by
        cases hf : sptree.lookup (col x) flive with
        | none => rfl
        | some v =>
          have : sptree.domain flive (col x) := (dom_iff _ _).2 (by rw [hf]; simp)
          rw [h] at this
          obtain ⟨z, hz1, hz2⟩ := this
          have := hinj x z (Or.inl List.mem_cons_self) (Or.inr hz2) hz1
          subst this
          exact absurd hl ((dom_iff _ _).1 hz2)
      simp only [check_partial_col, hl, hf]
      refine ih _ _ ⟨?_, fun _ _ => trivial, fun a b ha hb => hinj a b ?_ ?_⟩
      · apply Aux.set_ext; intro y
        rw [dom_insert, h]
        constructor
        · rintro (rfl | ⟨z, hz1, hz2⟩)
          · exact ⟨x, rfl, (dom_insert _ _ _ _).2 (Or.inl rfl)⟩
          · exact ⟨z, hz1, (dom_insert _ _ _ _).2 (Or.inr hz2)⟩
        · rintro ⟨z, hz1, hz2⟩
          rcases (dom_insert _ _ _ _).1 hz2 with rfl | hz2
          · exact Or.inl hz1
          · exact Or.inr ⟨z, hz1, hz2⟩
      · rcases ha with ha | ha
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · rcases (dom_insert _ _ _ _).1 ha with rfl | ha
          · exact Or.inl List.mem_cons_self
          · exact Or.inr ha
      · rcases hb with ha | ha
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · rcases (dom_insert _ _ _ _).1 ha with rfl | ha
          · exact Or.inl List.mem_cons_self
          · exact Or.inr ha
/- HOL4: ∀a b u. INJ f a b ∧ INJ g (IMAGE f a) u ⇒ INJ (g o f) a u -/
theorem INJ_COMPOSE_IMAGE {α β γ : Type} (a : HOL.set α) (b : HOL.set β) (u : HOL.set γ)
    (f : α → β) (g : β → γ) : HOL.INJ f a b ∧ HOL.INJ g (HOL.IMAGE f a) u → HOL.INJ (g ∘ f) a u := by
  rintro ⟨hf, hg⟩
  constructor
  · intro x hx
    exact hg.1 (f x) ⟨x, rfl, hx⟩
  · intro x y hx hy hxy
    apply hf.2 x y hx hy
    apply hg.2 (f x) (f y)
    · exact ⟨x, rfl, hx⟩
    · exact ⟨y, rfl, hy⟩
    · exact hxy
/- HOL4: ∀ls g (f:num->num). ALL_DISTINCT ls ∧ EVERY (λx. x < LENGTH g) ls ∧ colouring_satisfactory f g ∧ is_clique ls g ⇒ ALL_DISTINCT (MAP f ls) -/
theorem colouring_satisfactory_cliques (ls : List Nat) (g : List (List Nat)) (f : Nat → Nat) :
    ALL_DISTINCT ls ∧ EVERY (fun x => x < LENGTH g) ls ∧ colouring_satisfactory f g ∧ is_clique ls g →
    ALL_DISTINCT (MAP f ls) := by
  rintro ⟨hd, _, hc, hq⟩
  rw [Aux.ALL_DISTINCT_iff] at hd ⊢
  apply nodup_map_on hd
  intro x y hx hy hxy
  by_cases h : x = y
  · exact h
  · have he := hq x y ⟨hx, hy, h⟩
    exact hc x he.1 y he.2 hxy
/- HOL4: domain s = IMAGE FST (set (toAList s)) -/
theorem domain_eq_IMAGE {α : Type} (s : spt α) :
    sptree.domain s = HOL.IMAGE Prod.fst (HOL.LIST_TO_SET (sptree.toAList s)) := by
  rw [← MEM_MAP_IMAGE_aux]
  exact Aux.set_ext fun x => (mem_keys s x).symm
/- HOL4: ∀ls. is_clique ls G ⇒ is_clique (FILTER P ls) G -/
theorem is_clique_FILTER (ls : List Nat) (G : List (List Nat)) (P : Nat → Prop) :
    is_clique ls G → is_clique (FILTER P ls) G := by
  have submem : ∀ z, MEM z (FILTER P ls) → MEM z ls := by
    intro z
    induction ls with
    | nil => simp [FILTER, MEM]
    | cons y ys ih =>
      by_cases hp : P y
      · simp [FILTER, MEM, hp]
        intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (ih h)
      · simp [FILTER, MEM, hp]
        intro h
        exact Or.inr (ih h)
  intro h x y hxy
  apply h x y
  exact ⟨submem x hxy.1, submem y hxy.2.1, hxy.2.2⟩
/- HOL4: is_clique ls s ∧ is_subgraph s s' ⇒ is_clique ls s' -/
theorem is_clique_subgraph (ls : List Nat) (s s' : List (List Nat)) :
    is_clique ls s ∧ is_subgraph s s' → is_clique ls s' := by
  rintro ⟨hc, hs⟩ x y hxy
  exact hs x y (hc x y hxy)
/- HOL4: ∀l live. domain (numset_list_delete l live) = domain live DIFF set l -/
theorem domain_numset_list_delete {α : Type} (l : List Nat) (live : spt α) :
    sptree.domain (numset_list_delete l live) = HOL.DIFF (sptree.domain live) (HOL.LIST_TO_SET l) := by
  apply Aux.set_ext; intro x
  show _ ↔ (_ ∧ ¬ x ∈ l)
  induction l generalizing live with
  | nil => simp [numset_list_delete]
  | cons y ys ih =>
    simp only [numset_list_delete]
    rw [ih, dom_iff, dom_iff, Aux.lookup_delete, List.mem_cons]
    by_cases h : x = y <;> simp [h]
/- HOL4: colouring_satisfactory f h ∧ is_subgraph g h ⇒ colouring_satisfactory f g -/
theorem colouring_satisfactory_subgraph {α : Type} (f : Nat → α) (g h : List (List Nat)) :
    colouring_satisfactory f h ∧ is_subgraph g h → colouring_satisfactory f g := by
  rintro ⟨hc, hs⟩ x hx y hy heq
  have hedge : has_edge h x y := hs x y ⟨hx, hy.1, hy.2⟩
  exact hc x hedge.1 y ⟨hedge.2.1, hedge.2.2⟩ heq
/- HOL4: ∀ls col. ALL_DISTINCT (MAP col ls) ⇒ INJ col (set ls) UNIV -/
theorem ALL_DISTINCT_set_INJ {α β : Type} (ls : List α) (col : α → β) :
    ALL_DISTINCT (MAP col ls) → HOL.INJ col (HOL.LIST_TO_SET ls) HOL.UNIV := by
  intro hdist
  constructor
  · intro x hx
    trivial
  · intro x y hx hy hxy
    induction ls generalizing x y with
    | nil => simp [HOL.LIST_TO_SET, MEM] at hx
    | cons a as ih =>
      simp [HOL.LIST_TO_SET, MEM] at hx hy
      simp [ALL_DISTINCT, MEM] at hdist
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · rfl
        · exfalso
          exact (hdist.1 y hy) hxy.symm
      · rcases hy with rfl | hy
        · exfalso
          exact (hdist.1 x hx) hxy
        · exact ih hdist.2 x y hx hy hxy
/- HOL4: INJ f (s ∪ t) UNIV ⇒ IMAGE f (s DIFF t) = (IMAGE f s DIFF IMAGE f t) -/
theorem IMAGE_DIFF {α β : Type} (f : α → β) (s t : HOL.set α) :
    HOL.INJ f (HOL.UNION s t) HOL.UNIV →
    HOL.IMAGE f (HOL.DIFF s t) = HOL.DIFF (HOL.IMAGE f s) (HOL.IMAGE f t) := by
  intro hinj
  funext y
  simp only [HOL.IMAGE, HOL.DIFF]
  apply propext
  constructor
  · rintro ⟨x, hxy, hs, hnt⟩
    constructor
    · exact ⟨x, hxy, hs⟩
    · intro ht
      rcases ht with ⟨z, hyz, hz⟩
      have hz' : f x = f z := hxy.symm.trans hyz
      have hxz : x = z := hinj.2 x z (by simp [HOL.UNION, hs]) (by simp [HOL.UNION, hz]) hz'
      exact hnt (hxz ▸ hz)
  · rintro ⟨⟨x, hxy, hs⟩, hnt⟩
    refine ⟨x, hxy, hs, ?_⟩
    intro htx
    apply hnt
    exact ⟨x, hxy, htx⟩
/- HOL4: set (FILTER P live) = set live DIFF (λx. ¬P x) -/
theorem set_FILTER {α : Type} (P : α → Prop) (live : List α) :
    HOL.LIST_TO_SET (FILTER P live) = HOL.DIFF (HOL.LIST_TO_SET live) (fun x => ¬ P x) := by
  funext x
  induction live with
  | nil => simp [HOL.LIST_TO_SET, HOL.DIFF, FILTER, MEM]
  | cons y ys ih =>
    by_cases hp : P y
    · simp only [HOL.LIST_TO_SET, HOL.DIFF, FILTER]
      rw [if_pos hp]
      simp only [List.mem_cons, not_not]
      have ih' : MEM x (FILTER P ys) ↔ MEM x ys ∧ P x := by
        simpa [HOL.LIST_TO_SET, HOL.DIFF] using ih
      apply propext
      constructor
      · intro h
        rcases h with rfl | h
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr (ih'.mp h).1, (ih'.mp h).2⟩
      · rintro ⟨hmem, hpx⟩
        rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (ih'.mpr ⟨hmem, hpx⟩)
    · simp only [HOL.LIST_TO_SET, HOL.DIFF, FILTER]
      rw [if_neg hp]
      simp only [List.mem_cons, not_not]
      have ih' : MEM x (FILTER P ys) ↔ MEM x ys ∧ P x := by
        simpa [HOL.LIST_TO_SET, HOL.DIFF] using ih
      apply propext
      constructor
      · intro h
        exact ⟨Or.inr (ih'.mp h).1, (ih'.mp h).2⟩
      · rintro ⟨hmem, hpx⟩
        rcases hmem with rfl | hmem
        · exact False.elim (hp hpx)
        · exact ih'.mpr ⟨hmem, hpx⟩
/- HOL4: (λx. MEM x (MAP f l)) = IMAGE f (set l) -/
theorem MEM_MAP_IMAGE {α β : Type} (f : α → β) (l : List α) :
    (fun x => MEM x (MAP f l)) = HOL.IMAGE f (HOL.LIST_TO_SET l) := by
  funext x
  simp only [HOL.IMAGE, HOL.LIST_TO_SET, List.mem_map]
  apply propext
  constructor
  · rintro ⟨a, ha, hax⟩
    exact ⟨a, hax.symm, ha⟩
  · rintro ⟨a, hxa, ha⟩
    exact ⟨a, ha, hxa.symm⟩
/- HOL4: domain (difference s t) = domain s DIFF domain t -/
theorem domain_difference {α β : Type} (s : spt α) (t : spt β) :
    sptree.domain (sptree.difference s t) = HOL.DIFF (sptree.domain s) (sptree.domain t) := by
  apply Aux.set_ext; intro x
  show _ ↔ (sptree.domain s x ∧ ¬ sptree.domain t x)
  rw [dom_iff, dom_iff, dom_iff, lookup_difference]
  cases sptree.lookup x t <;> simp
/- HOL4: s DIFF t ∪ t = s ∪ t -/
theorem UNION_DIFF_3 {α : Type} (s t : HOL.set α) :
    HOL.UNION (HOL.DIFF s t) t = HOL.UNION s t := by
  funext x
  by_cases hs : s x <;> by_cases ht : t x <;> simp [HOL.UNION, HOL.DIFF, hs, ht]
/- HOL4: ∀ls f live flive v. check_partial_col f ls live flive = SOME v ⇒ domain (FST v) = set ls ∪ domain live -/
theorem check_partial_col_domain (ls : List Nat) (f : Nat → Nat) (live flive : num_set) (v : num_set × num_set) :
    check_partial_col f ls live flive = some v →
    sptree.domain v.1 = HOL.UNION (HOL.LIST_TO_SET ls) (sptree.domain live) := by
  induction ls generalizing live flive with
  | nil =>
    intro h; cases h
    apply Aux.set_ext; intro x
    show _ ↔ (x ∈ [] ∨ _)
    simp
  | cons y ys ih =>
    intro h
    apply Aux.set_ext; intro x
    show _ ↔ (x ∈ y :: ys ∨ sptree.domain live x)
    rw [List.mem_cons]
    cases hl : sptree.lookup y live with
    | some u =>
      simp only [check_partial_col, hl] at h
      rw [ih _ _ h]
      show (x ∈ ys ∨ _) ↔ _
      have : sptree.domain live y := (dom_iff _ _).2 (by rw [hl]; simp)
      grind
    | none =>
      simp only [check_partial_col, hl] at h
      cases hf : sptree.lookup (f y) flive with
      | some u => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        rw [ih _ _ h]
        show (x ∈ ys ∨ sptree.domain _ x) ↔ _
        rw [dom_insert]; grind

theorem _root_.Aux.M12PartE.check_col_some {f : Nat → Nat} {t a b : num_set}
    (h : check_col f t = some (a, b)) : a = t := by
  unfold check_col at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h
/- HOL4: ∀ct f live flive live' flive'. check_clash_tree f ct live flive = SOME (live',flive') ⇒ domain live' ⊆ domain live ∪ {x | in_clash_tree ct x} -/
theorem check_clash_tree_domain (ct : clash_tree) (f : Nat → Nat) (live flive live' flive' : num_set) :
    check_clash_tree f ct live flive = some (live',flive') →
    HOL.SUBSET (sptree.domain live') (HOL.UNION (sptree.domain live) (fun x => in_clash_tree ct x)) := by
  induction ct generalizing live flive live' flive' with
  | Delta w r =>
    intro h x hx
    simp only [check_clash_tree] at h
    cases h1 : check_partial_col f w live flive with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      have := check_partial_col_domain _ _ _ _ _ h
      rw [this] at hx
      rcases hx with hx | hx
      · exact Or.inr (Or.inr hx)
      · rw [domain_numset_list_delete] at hx; exact Or.inl hx.1
  | Set t =>
    intro h x hx
    simp only [check_clash_tree] at h
    rw [check_col_some h] at hx
    exact Or.inr hx
  | Branch o t1 t2 ih1 ih2 =>
    intro h x hx
    simp only [check_clash_tree] at h
    cases h1 : check_clash_tree f t1 live flive with
    | none => rw [h1] at h; cases h
    | some p =>
      obtain ⟨a1, b1⟩ := p
      rw [h1] at h; simp only at h
      cases h2 : check_clash_tree f t2 live flive with
      | none => rw [h2] at h; cases h
      | some p =>
        obtain ⟨a2, b2⟩ := p
        rw [h2] at h; simp only at h
        cases o with
        | none =>
          have := check_partial_col_domain _ _ _ _ _ h
          rw [this] at hx
          rcases hx with hx | hx
          · have hx := (mem_keys _ _).1 hx
            rw [domain_difference] at hx
            rcases ih2 _ _ _ _ h2 x hx.1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
          · rcases ih1 _ _ _ _ h1 x hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        | some t =>
          rw [check_col_some h] at hx
          exact Or.inr (Or.inr (Or.inr hx))
  | Seq t1 t2 ih1 ih2 =>
    intro h x hx
    simp only [check_clash_tree] at h
    cases h2 : check_clash_tree f t2 live flive with
    | none => rw [h2] at h; cases h
    | some p =>
      obtain ⟨a2, b2⟩ := p
      rw [h2] at h; simp only at h
      rcases ih1 _ _ _ _ h x hx with h | h
      · rcases ih2 _ _ _ _ h2 x h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
theorem _root_.Aux.M12PartE.clique_inj {L : List Nat} {G : List (List Nat)} {col : Nat → Nat} (hq : is_clique L G)
    (hc : colouring_satisfactory col G) {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) (h : col a = col b) : a = b := by
  by_cases e : a = b
  · exact e
  · have he := hq a b ⟨ha, hb, e⟩
    exact hc a he.1 b he.2 h

theorem _root_.Aux.M12PartE.bind_ok {α β : Type} {x : M ra_state α state_exn} {f : α → M ra_state β state_exn}
    {s s1 : ra_state} {a : α} (h : x s = (M_success a, s1)) : st_ex_bind x f s = f a s1 := by
  simp only [ml_monadBase.st_ex_bind, h]

/-- One `check_partial_col` step against a clique that contains all the images. -/
theorem _root_.Aux.M12PartE.pc_step {col ta : Nat → Nat} {ls : List Nat} {live flive : num_set} {L : List Nat}
    {G : List (List Nat)} (hq : is_clique L G) (hc : colouring_satisfactory col G)
    (h1 : ∀ x, x ∈ ls → ta x ∈ L) (h2 : ∀ x, sptree.domain live x → ta x ∈ L)
    (hinj : ∀ x y, (x ∈ ls ∨ sptree.domain live x) → (y ∈ ls ∨ sptree.domain live y) → ta x = ta y → x = y)
    (hf : sptree.domain flive = HOL.IMAGE (col ∘ ta) (sptree.domain live)) :
    ∃ a b, check_partial_col (col ∘ ta) ls live flive = some (a, b) ∧
      (∀ x, sptree.domain a x ↔ x ∈ ls ∨ sptree.domain live x) ∧
      sptree.domain b = HOL.IMAGE (col ∘ ta) (sptree.domain a) := by
  have hm : ∀ x, (x ∈ ls ∨ sptree.domain live x) → ta x ∈ L := fun x h => h.elim (h1 x) (h2 x)
  obtain ⟨a, b, e, hb⟩ := check_partial_col_success ls live flive (col ∘ ta)
    ⟨hf, fun _ _ => trivial, fun x y hx hy hxy => hinj x y hx hy (clique_inj hq hc (hm x hx) (hm y hy) hxy)⟩
  exact ⟨a, b, e, fun x => iff_of_eq (congrFun (check_partial_col_domain _ _ _ _ _ e) x), hb⟩

/-- One `check_col` step against a clique that is the image of the domain. -/
theorem _root_.Aux.M12PartE.cc_step {col ta : Nat → Nat} {t : num_set} {G : List (List Nat)}
    (hq : is_clique (MAP ta (MAP Prod.fst (sptree.toAList t))) G) (hc : colouring_satisfactory col G)
    (hinj : ∀ x y, sptree.domain t x → sptree.domain t y → ta x = ta y → x = y) :
    ∃ b, check_col (col ∘ ta) t = some (t, b) ∧
      (∀ y, y ∈ MAP ta (MAP Prod.fst (sptree.toAList t)) ↔ ∃ x, y = ta x ∧ sptree.domain t x) ∧
      sptree.domain b = HOL.IMAGE (col ∘ ta) (sptree.domain t) := by
  have hn : MAP (fun p : Nat × Unit => (col ∘ ta) p.1) (sptree.toAList t) =
      ((sptree.toAList t).map Prod.fst).map (col ∘ ta) := by simp [Function.comp_def]
  have hd : ALL_DISTINCT (MAP (fun p : Nat × Unit => (col ∘ ta) p.1) (sptree.toAList t)) := by
    rw [hn, Aux.ALL_DISTINCT_iff]
    refine nodup_map_on (nodup_toAList t) fun x y hx hy hxy => ?_
    exact hinj x y ((mem_keys _ _).1 hx) ((mem_keys _ _).1 hy)
      (clique_inj hq hc (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) hxy)
  refine ⟨_, by unfold check_col; exact if_pos hd, fun y => ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, (mem_keys _ _).1 hx⟩
    · rintro ⟨x, rfl, hx⟩; exact ⟨x, (mem_keys _ _).2 hx, rfl⟩
  · apply Aux.set_ext; intro y
    rw [dom_fromAList_unit, hn, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, (mem_keys _ _).1 hx⟩
    · rintro ⟨x, rfl, hx⟩; exact ⟨x, (mem_keys _ _).2 hx, rfl⟩

/-- Existence of a successful run of `mk_graph` together with the correctness of the check. -/
theorem _root_.Aux.M12PartE.mk_graph_spec (ta : Nat → Nat) (ct : clash_tree) : ∀ (ll : List Nat) (s : ra_state),
    good_ra_state s → (∀ x, in_clash_tree ct x → ta x < s.dim) →
    (∀ x y, in_clash_tree ct x → in_clash_tree ct y → ta x = ta y → x = y) →
    is_clique ll s.adj_ls → ALL_DISTINCT ll → EVERY (fun y => y < s.dim) ll →
    ∃ l' s', mk_graph ta ct ll s = (M_success l', s') ∧ good_ra_state s' ∧ is_clique l' s'.adj_ls ∧
      s' = {s with adj_ls := s'.adj_ls} ∧ EVERY (fun y => y < s.dim) l' ∧ ALL_DISTINCT l' ∧
      (∀ y, y ∈ l' → y ∈ ll ∨ ∃ x, y = ta x ∧ in_clash_tree ct x) ∧ is_subgraph s.adj_ls s'.adj_ls ∧
      ∀ (col : Nat → Nat) (live flive : num_set), colouring_satisfactory col s'.adj_ls →
        (∀ x y, (in_clash_tree ct x ∨ sptree.domain live x) → (in_clash_tree ct y ∨ sptree.domain live y) →
          ta x = ta y → x = y) →
        (∀ y, y ∈ ll ↔ ∃ x, y = ta x ∧ sptree.domain live x) →
        sptree.domain flive = HOL.IMAGE (col ∘ ta) (sptree.domain live) →
        ∃ livein flivein, check_clash_tree (col ∘ ta) ct live flive = some (livein, flivein) ∧
          (∀ y, y ∈ l' ↔ ∃ x, y = ta x ∧ sptree.domain livein x) ∧
          sptree.domain flivein = HOL.IMAGE (col ∘ ta) (sptree.domain livein) := by
  induction ct with
  | Delta w r =>
    intro ll s hg hbd _ hq hd hb
    obtain ⟨c1, s1, e1, g1, d1, f1, hs1, q1, sub1⟩ := extend_clique_succeeds (MAP ta w) ll s
      ⟨hg, hq, (Aux.EVERY_iff _ _).2 fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact hbd x (Or.inl hx), hd, hb⟩
    have dm1 := adj_dim f1
    have m1 : ∀ z, z ∈ c1 ↔ z ∈ ll ∨ z ∈ MAP ta w := fun z =>
      (iff_of_eq (congrFun hs1 z)).trans List.mem_append
    rw [Aux.EVERY_iff] at hb
    have b1 : ∀ z, z ∈ c1 → z < s.dim := by
      intro z hz
      rcases (m1 z).1 hz with hz | hz
      · exact hb z hz
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact hbd x (Or.inl hx)
    obtain ⟨c2, s2, e2, g2, d2, f2, hs2, q2, sub2⟩ := extend_clique_succeeds (MAP ta r)
      (FILTER (fun x => ¬ MEM x (MAP ta w)) c1) s1
      ⟨g1, is_clique_FILTER _ _ _ q1, (Aux.EVERY_iff _ _).2 fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; rw [dm1]; exact hbd x (Or.inr hx),
        by rw [Aux.ALL_DISTINCT_iff, Aux.FILTER_eq]; exact ((Aux.ALL_DISTINCT_iff _).1 d1).filter _,
        (Aux.EVERY_iff _ _).2 fun z hz => by rw [dm1]; exact b1 z ((mem_FILTER _ _ _).1 hz).1⟩
    have m2 : ∀ z, z ∈ c2 ↔ (z ∈ c1 ∧ ¬ z ∈ MAP ta w) ∨ z ∈ MAP ta r := fun z =>
      (iff_of_eq (congrFun hs2 z)).trans (List.mem_append.trans (or_congr (mem_FILTER _ _ _) Iff.rfl))
    refine ⟨c2, s2, (bind_ok e1).trans e2, g2, q2, adj_trans f1 f2, (Aux.EVERY_iff _ _).2 fun z hz => ?_,
      d2, fun z hz => ?_, is_subgraph_trans _ _ _ ⟨sub1, sub2⟩, ?_⟩
    · rcases (m2 z).1 hz with hz | hz
      · exact b1 z hz.1
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact hbd x (Or.inr hx)
    · rcases (m2 z).1 hz with hz | hz
      · exact Or.inl (((m1 z).1 hz.1).resolve_right hz.2)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact Or.inr ⟨x, rfl, Or.inr hx⟩
    · intro col live flive hcs hinj hrel hf
      have cs1 := colouring_satisfactory_subgraph col _ _ ⟨hcs, sub2⟩
      have i1 : ∀ x, x ∈ w → ta x ∈ c1 := fun x hx => (m1 _).2 (Or.inr (List.mem_map_of_mem hx))
      have i2 : ∀ x, sptree.domain live x → ta x ∈ c1 := fun x hx => (m1 _).2 (Or.inl ((hrel _).2 ⟨x, rfl, hx⟩))
      obtain ⟨a1, x1, k1, _, _⟩ := pc_step (ls := w) q1 cs1 i1 i2
        (fun x y hx hy => hinj x y (hx.imp Or.inl id) (hy.imp Or.inl id)) hf
      have dl : ∀ x, sptree.domain (numset_list_delete w live) x ↔ sptree.domain live x ∧ ¬ x ∈ w := fun x =>
        iff_of_eq (congrFun (domain_numset_list_delete w live) x)
      have nw : ∀ x, sptree.domain live x → ¬ x ∈ w → ¬ ta x ∈ MAP ta w := by
        intro x hx hw hm
        obtain ⟨v, hv, hv2⟩ := List.mem_map.1 hm
        have := hinj v x (Or.inl (Or.inl hv)) (Or.inr hx) hv2
        exact hw (this ▸ hv)
      obtain ⟨a2, x2, k2, h2, h3⟩ := pc_step (ls := r) (live := numset_list_delete w live)
        (flive := numset_list_delete (MAP (col ∘ ta) w) flive) q2 hcs
        (fun x hx => (m2 _).2 (Or.inr (List.mem_map_of_mem hx)))
        (fun x hx => by
          rw [dl] at hx
          exact (m2 _).2 (Or.inl ⟨i2 x hx.1, nw x hx.1 hx.2⟩))
        (fun x y hx hy => hinj x y (hx.imp Or.inr fun h => ((dl x).1 h).1) (hy.imp Or.inr fun h => ((dl y).1 h).1))
        (by
          apply Aux.set_ext; intro y
          rw [domain_numset_list_delete]
          constructor
          · rintro ⟨hy, hyw⟩
            rw [hf] at hy
            obtain ⟨x, rfl, hx⟩ := hy
            exact ⟨x, rfl, (dl x).2 ⟨hx, fun hw => hyw (List.mem_map_of_mem hw)⟩⟩
          · rintro ⟨x, rfl, hx⟩
            rw [dl] at hx
            refine ⟨by rw [hf]; exact ⟨x, rfl, hx.1⟩, fun hm => ?_⟩
            obtain ⟨v, hv, hv2⟩ := List.mem_map.1 hm
            have := clique_inj q1 cs1 (i1 v hv) (i2 x hx.1) hv2
            exact nw x hx.1 hx.2 (this ▸ List.mem_map_of_mem hv))
      refine ⟨a2, x2, by simp only [check_clash_tree, k1]; exact k2, fun y => ?_, h3⟩
      rw [m2]
      constructor
      · rintro (⟨hy, hyw⟩ | hy)
        · obtain ⟨x, rfl, hx⟩ := (hrel y).1 (((m1 y).1 hy).resolve_right hyw)
          exact ⟨x, rfl, (h2 x).2 (Or.inr ((dl x).2 ⟨hx, fun hw => hyw (List.mem_map_of_mem hw)⟩))⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact ⟨x, rfl, (h2 x).2 (Or.inl hx)⟩
      · rintro ⟨x, rfl, hx⟩
        rcases (h2 x).1 hx with hx | hx
        · exact Or.inr (List.mem_map_of_mem hx)
        · rw [dl] at hx; exact Or.inl ⟨i2 x hx.1, nw x hx.1 hx.2⟩
  | Set t =>
    intro ll s hg hbd hinj0 _ _ _
    have hb : ∀ z, z ∈ MAP ta (MAP Prod.fst (sptree.toAList t)) → ∃ x, z = ta x ∧ in_clash_tree (Set t) x := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact ⟨x, rfl, (mem_keys _ _).1 hx⟩
    have hb' : EVERY (fun y => y < s.dim) (MAP ta (MAP Prod.fst (sptree.toAList t))) :=
      (Aux.EVERY_iff _ _).2 fun z hz => by obtain ⟨x, rfl, hx⟩ := hb z hz; exact hbd x hx
    obtain ⟨s1, e1, g1, f1, q1, sub1⟩ := clique_insert_edge_succeeds _ s ⟨hg, hb'⟩
    refine ⟨_, s1, bind_ok e1, g1, q1, f1, hb', ?_, fun z hz => Or.inr (hb z hz), sub1, ?_⟩
    · rw [Aux.ALL_DISTINCT_iff]
      exact nodup_map_on (nodup_toAList t) fun x y hx hy => hinj0 x y ((mem_keys _ _).1 hx) ((mem_keys _ _).1 hy)
    · intro col live flive hcs _ _ _
      obtain ⟨b, k1, k2, k3⟩ := cc_step q1 hcs hinj0
      exact ⟨t, b, k1, k2, k3⟩
  | Branch o t1 t2 ih1 ih2 =>
    intro ll s hg hbd hinj0 hq hd hb
    obtain ⟨l1, s1, e1, g1, q1, f1, b1, d1, m1, sub1, k1⟩ := ih1 ll s hg (fun x hx => hbd x (Or.inl hx))
      (fun x y hx hy => hinj0 x y (Or.inl hx) (Or.inl hy)) hq hd hb
    have dm1 := adj_dim f1
    obtain ⟨l2, s2, e2, g2, q2, f2, b2, d2, m2, sub2, k2⟩ := ih2 ll s1 g1
      (fun x hx => by rw [dm1]; exact hbd x (Or.inr (Or.inl hx)))
      (fun x y hx hy => hinj0 x y (Or.inr (Or.inl hx)) (Or.inr (Or.inl hy)))
      (is_clique_subgraph _ _ _ ⟨hq, sub1⟩) hd (by rw [dm1]; exact hb)
    have dm2 : s2.dim = s.dim := (adj_dim f2).trans dm1
    cases o with
    | none =>
      obtain ⟨c3, s3, e3, g3, d3, f3, hs3, q3, sub3⟩ := extend_clique_succeeds l1 l2 s2
        ⟨g2, q2, by rw [dm2]; exact b1, d2, by rw [dm2, ← dm1]; exact b2⟩
      have m3 : ∀ z, z ∈ c3 ↔ z ∈ l2 ∨ z ∈ l1 := fun z => (iff_of_eq (congrFun hs3 z)).trans List.mem_append
      rw [Aux.EVERY_iff] at b1 b2
      refine ⟨c3, s3, (bind_ok e1).trans ((bind_ok e2).trans e3), g3, q3, adj_trans f1 (adj_trans f2 f3),
        (Aux.EVERY_iff _ _).2 fun z hz => ?_, d3, fun z hz => ?_,
        fun a b h => sub3 a b (sub2 a b (sub1 a b h)), ?_⟩
      · rcases (m3 z).1 hz with hz | hz
        · rw [← dm1]; exact b2 z hz
        · exact b1 z hz
      · rcases (m3 z).1 hz with hz | hz
        · rcases m2 z hz with h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, Or.inr (Or.inl hx)⟩
        · rcases m1 z hz with h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, Or.inl hx⟩
      · intro col live flive hcs hinj hrel hf
        have cs2 := colouring_satisfactory_subgraph col _ _ ⟨hcs, sub3⟩
        have cs1 := colouring_satisfactory_subgraph col _ _ ⟨cs2, sub2⟩
        obtain ⟨a1, x1, c1, r1, h1⟩ := k1 col live flive cs1
          (fun x y hx hy => hinj x y (hx.imp Or.inl id) (hy.imp Or.inl id)) hrel hf
        obtain ⟨a2, x2, c2, r2, h2⟩ := k2 col live flive cs2
          (fun x y hx hy => hinj x y (hx.imp (fun h => Or.inr (Or.inl h)) id)
            (hy.imp (fun h => Or.inr (Or.inl h)) id)) hrel hf
        have dl : ∀ x, x ∈ MAP Prod.fst (sptree.toAList (sptree.difference a2 a1)) ↔
            sptree.domain a2 x ∧ ¬ sptree.domain a1 x := fun x =>
          (mem_keys _ _).trans (iff_of_eq (congrFun (domain_difference a2 a1) x))
        have i1 : ∀ x, sptree.domain a1 x → in_clash_tree (Branch none t1 t2) x ∨ sptree.domain live x :=
          fun x hx => (check_clash_tree_domain _ _ _ _ _ _ c1 x hx).elim Or.inr fun h => Or.inl (Or.inl h)
        have i2 : ∀ x, sptree.domain a2 x → in_clash_tree (Branch none t1 t2) x ∨ sptree.domain live x :=
          fun x hx => (check_clash_tree_domain _ _ _ _ _ _ c2 x hx).elim Or.inr
            fun h => Or.inl (Or.inr (Or.inl h))
        have i3 : ∀ x, (x ∈ MAP Prod.fst (sptree.toAList (sptree.difference a2 a1)) ∨ sptree.domain a1 x) →
            in_clash_tree (Branch none t1 t2) x ∨ sptree.domain live x :=
          fun x hx => hx.elim (fun h => i2 x ((dl x).1 h).1) (i1 x)
        obtain ⟨a3, x3, c3', r3, h3⟩ := pc_step q3 hcs
          (fun x hx => (m3 _).2 (Or.inl ((r2 _).2 ⟨x, rfl, ((dl x).1 hx).1⟩)))
          (fun x hx => (m3 _).2 (Or.inr ((r1 _).2 ⟨x, rfl, hx⟩)))
          (fun x y hx hy => hinj x y (i3 x hx) (i3 y hy)) h1
        refine ⟨a3, x3, by simp only [check_clash_tree, c1, c2]; exact c3', fun y => ?_, h3⟩
        rw [m3, r1, r2]
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
          · refine ⟨x, rfl, (r3 x).2 ?_⟩
            by_cases h : sptree.domain a1 x
            · exact Or.inr h
            · exact Or.inl ((dl x).2 ⟨hx, h⟩)
          · exact ⟨x, rfl, (r3 x).2 (Or.inr hx)⟩
        · rintro ⟨x, rfl, hx⟩
          rcases (r3 x).1 hx with hx | hx
          · exact Or.inl ⟨x, rfl, ((dl x).1 hx).1⟩
          · exact Or.inr ⟨x, rfl, hx⟩
    | some t =>
      have hk : ∀ z, z ∈ MAP ta (MAP Prod.fst (sptree.toAList t)) →
          ∃ x, z = ta x ∧ in_clash_tree (Branch (some t) t1 t2) x := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        exact ⟨x, rfl, Or.inr (Or.inr ((mem_keys _ _).1 hx))⟩
      have hb' : EVERY (fun y => y < s.dim) (MAP ta (MAP Prod.fst (sptree.toAList t))) :=
        (Aux.EVERY_iff _ _).2 fun z hz => by obtain ⟨x, rfl, hx⟩ := hk z hz; exact hbd x hx
      have hinj1 : ∀ x y, sptree.domain t x → sptree.domain t y → ta x = ta y → x = y := fun x y hx hy =>
        hinj0 x y (Or.inr (Or.inr hx)) (Or.inr (Or.inr hy))
      obtain ⟨s3, e3, g3, f3, q3, sub3⟩ := clique_insert_edge_succeeds _ s2 ⟨g2, dm2.symm ▸ hb'⟩
      refine ⟨_, s3, (bind_ok e1).trans ((bind_ok e2).trans (bind_ok e3)), g3, q3,
        adj_trans f1 (adj_trans f2 f3), hb', ?_, fun z hz => Or.inr (hk z hz),
        fun a b h => sub3 a b (sub2 a b (sub1 a b h)), ?_⟩
      · rw [Aux.ALL_DISTINCT_iff]
        exact nodup_map_on (nodup_toAList t) fun x y hx hy =>
          hinj1 x y ((mem_keys _ _).1 hx) ((mem_keys _ _).1 hy)
      · intro col live flive hcs hinj hrel hf
        have cs2 := colouring_satisfactory_subgraph col _ _ ⟨hcs, sub3⟩
        have cs1 := colouring_satisfactory_subgraph col _ _ ⟨cs2, sub2⟩
        obtain ⟨a1, x1, c1, r1, h1⟩ := k1 col live flive cs1
          (fun x y hx hy => hinj x y (hx.imp Or.inl id) (hy.imp Or.inl id)) hrel hf
        obtain ⟨a2, x2, c2, r2, h2⟩ := k2 col live flive cs2
          (fun x y hx hy => hinj x y (hx.imp (fun h => Or.inr (Or.inl h)) id)
            (hy.imp (fun h => Or.inr (Or.inl h)) id)) hrel hf
        obtain ⟨b, j1, j2, j3⟩ := cc_step q3 hcs hinj1
        exact ⟨t, b, by simp only [check_clash_tree, c1, c2]; exact j1, j2, j3⟩
  | Seq t1 t2 ih1 ih2 =>
    intro ll s hg hbd hinj0 hq hd hb
    obtain ⟨l2, s2, e2, g2, q2, f2, b2, d2, m2, sub2, k2⟩ := ih2 ll s hg (fun x hx => hbd x (Or.inr hx))
      (fun x y hx hy => hinj0 x y (Or.inr hx) (Or.inr hy)) hq hd hb
    have dm2 := adj_dim f2
    obtain ⟨l1, s1, e1, g1, q1, f1, b1, d1, m1, sub1, k1⟩ := ih1 l2 s2 g2
      (fun x hx => by rw [dm2]; exact hbd x (Or.inl hx))
      (fun x y hx hy => hinj0 x y (Or.inl hx) (Or.inl hy)) q2 d2 (by rw [dm2]; exact b2)
    refine ⟨l1, s1, (bind_ok e2).trans e1, g1, q1, adj_trans f2 f1, by rw [← dm2]; exact b1, d1, fun z hz => ?_,
      fun a b h => sub1 a b (sub2 a b h), ?_⟩
    · rcases m1 z hz with h | ⟨x, h, hx⟩
      · rcases m2 z h with h | ⟨x, h, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inr hx⟩
      · exact Or.inr ⟨x, h, Or.inl hx⟩
    · intro col live flive hcs hinj hrel hf
      have cs2 := colouring_satisfactory_subgraph col _ _ ⟨hcs, sub1⟩
      obtain ⟨a2, x2, c2, r2, h2⟩ := k2 col live flive cs2
        (fun x y hx hy => hinj x y (hx.imp Or.inr id) (hy.imp Or.inr id)) hrel hf
      have i2 : ∀ x, (in_clash_tree t1 x ∨ sptree.domain a2 x) → in_clash_tree (Seq t1 t2) x ∨ sptree.domain live x :=
        fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) fun h =>
          (check_clash_tree_domain _ _ _ _ _ _ c2 x h).elim Or.inr fun h => Or.inl (Or.inr h)
      obtain ⟨a1, x1, c1, r1, h1⟩ := k1 col a2 x2 hcs (fun x y hx hy => hinj x y (i2 x hx) (i2 y hy)) r2 h2
      exact ⟨a1, x1, by simp only [check_clash_tree, c2]; exact c1, r1, h1⟩

/- HOL4: ∀ct ta livelist s. good_ra_state s ∧ (∀x. in_clash_tree ct x ⇒ ta x < s.dim) ∧ INJ ta {x | in_clash_tree ct x} (count (LENGTH s.adj_ls)) ∧ is_clique livelist s.adj_ls ∧ ALL_DISTINCT livelist ∧ EVERY (λy. y < s.dim) livelist ⇒ ∃livein s'. mk_graph ta ct livelist s = (M_success livein,s') ∧ good_ra_state s' ∧ is_clique livein s'.adj_ls ∧ s' = s with adj_ls := s'.adj_ls ∧ EVERY (λy. y < s.dim) livein ∧ ALL_DISTINCT livein ∧ set livein ⊆ set livelist ∪ IMAGE ta {x | in_clash_tree ct x} ∧ is_subgraph s.adj_ls s'.adj_ls -/
theorem mk_graph_succeeds (ct : clash_tree) (ta : Nat → Nat) (livelist : List Nat) (s : ra_state) :
    good_ra_state s ∧ (∀ x, in_clash_tree ct x → ta x < s.dim) ∧
      HOL.INJ ta (fun x => in_clash_tree ct x) (HOL.count (LENGTH s.adj_ls)) ∧
      is_clique livelist s.adj_ls ∧ ALL_DISTINCT livelist ∧ EVERY (fun y => y < s.dim) livelist →
    ∃ livein s', mk_graph ta ct livelist s = (M_success livein,s') ∧ good_ra_state s' ∧
      is_clique livein s'.adj_ls ∧ s' = {s with adj_ls := s'.adj_ls} ∧ EVERY (fun y => y < s.dim) livein ∧
      ALL_DISTINCT livein ∧ HOL.SUBSET (HOL.LIST_TO_SET livein)
        (HOL.UNION (HOL.LIST_TO_SET livelist) (HOL.IMAGE ta (fun x => in_clash_tree ct x))) ∧
      is_subgraph s.adj_ls s'.adj_ls := by
  rintro ⟨hg, hbd, ⟨_, hinj⟩, hq, hd, hb⟩
  obtain ⟨l', s', h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := mk_graph_spec ta ct livelist s hg hbd hinj hq hd hb
  exact ⟨l', s', h1, h2, h3, h4, h5, h6, h7, h8⟩
/- HOL4: ∀ct ta livelist s livelist' s' col live flive.
  mk_graph ta ct livelist s = (M_success livelist',s') ∧ colouring_satisfactory col s'.adj_ls ∧
  INJ ta ({x | in_clash_tree ct x} ∪ domain live) (count (LENGTH s.adj_ls)) ∧
  IMAGE ta (domain live) = set livelist ∧ ALL_DISTINCT livelist ∧
  EVERY (λy. y < s.dim) livelist ∧ is_clique livelist s.adj_ls ∧ good_ra_state s ∧
  domain flive = IMAGE (col ∘ ta) (domain live) ⇒
  ∃livein flivein. check_clash_tree (col ∘ ta) ct live flive = SOME (livein,flivein) ∧
  IMAGE ta (domain livein) = set livelist' ∧ domain flivein = IMAGE (col ∘ ta) (domain livein) -/
theorem mk_graph_check_clash_tree (ct : clash_tree) (ta col : Nat → Nat)
    (livelist : List Nat) (s : ra_state) (livelist' : List Nat) (s' : ra_state)
    (live flive : num_set) :
    mk_graph ta ct livelist s = (M_success livelist', s') ∧
    colouring_satisfactory col s'.adj_ls ∧
    HOL.INJ ta (HOL.UNION (fun x => in_clash_tree ct x) (sptree.domain live))
      (HOL.count (LENGTH s.adj_ls)) ∧
    HOL.IMAGE ta (sptree.domain live) = HOL.LIST_TO_SET livelist ∧
    ALL_DISTINCT livelist ∧ EVERY (fun y => y < s.dim) livelist ∧
    is_clique livelist s.adj_ls ∧ good_ra_state s ∧
    sptree.domain flive = HOL.IMAGE (col ∘ ta) (sptree.domain live) →
    ∃ livein flivein,
      check_clash_tree (col ∘ ta) ct live flive = some (livein, flivein) ∧
      HOL.IMAGE ta (sptree.domain livein) = HOL.LIST_TO_SET livelist' ∧
      sptree.domain flivein = HOL.IMAGE (col ∘ ta) (sptree.domain livein) := by
  rintro ⟨hrun, hcs, ⟨hbd, hinj⟩, hrel, hd, hb, hq, hg, hf⟩
  obtain ⟨l1, s1, h1, _, _, _, _, _, _, _, h9⟩ := mk_graph_spec ta ct livelist s hg
    (fun x hx => Nat.lt_of_lt_of_eq (hbd x (Or.inl hx)) hg.1)
    (fun x y hx hy => hinj x y (Or.inl hx) (Or.inl hy)) hq hd hb
  rw [hrun] at h1
  cases h1
  obtain ⟨livein, flivein, k1, k2, k3⟩ := h9 col live flive hcs hinj
    (fun y => (iff_of_eq (congrFun hrel y)).symm) hf
  exact ⟨livein, flivein, k1, Aux.set_ext fun y => (k2 y).symm, k3⟩
/- HOL4: ∀forced:(num,num)alist f s. good_ra_state s ∧ EVERY (λx,y. f x < s.dim ∧ f y < s.dim) forced ⇒ ∃s'. extend_graph f forced s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with adj_ls := s'.adj_ls ∧ ∀a b. has_edge s'.adj_ls a b ⇔ (∃x y. f x=a ∧ f y=b ∧ MEM (y,x) forced) ∨ (∃x y. f x=a ∧ f y=b ∧ MEM (x,y) forced) ∨ has_edge s.adj_ls a b -/
theorem extend_graph_succeeds (forced : List (Nat × Nat)) (f : Nat → Nat) (s : ra_state) :
    good_ra_state s ∧ EVERY (fun p => f p.1 < s.dim ∧ f p.2 < s.dim) forced →
    ∃ s', extend_graph f forced s = (M_success (),s') ∧ good_ra_state s' ∧
      s' = {s with adj_ls := s'.adj_ls} ∧ ∀ a b,
        has_edge s'.adj_ls a b ↔
          (∃ x y, f x = a ∧ f y = b ∧ MEM (y,x) forced) ∨
          (∃ x y, f x = a ∧ f y = b ∧ MEM (x,y) forced) ∨ has_edge s.adj_ls a b := by
  induction forced generalizing s with
  | nil => rintro ⟨hg, _⟩; exact ⟨s, rfl, hg, rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rintro ⟨hg, ⟨hx, hy⟩, hps⟩
    obtain ⟨s1, e1, g1, f1, h1⟩ := insert_edge_succeeds s (f y) (f x) ⟨hg, hy, hx⟩
    have d := adj_dim f1
    obtain ⟨s2, e2, g2, f2, h2⟩ := ih s1 ⟨g1, d ▸ hps⟩
    refine ⟨s2, (bind_ok e1).trans e2, g2, adj_trans f1 f2, fun a b => ?_⟩
    rw [h2, h1]
    constructor
    · rintro (⟨u, v, h⟩ | ⟨u, v, h⟩ | h | h | h)
      · exact Or.inl ⟨u, v, h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩
      · exact Or.inr (Or.inl ⟨u, v, h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩)
      · exact Or.inr (Or.inl ⟨x, y, h.1.symm, h.2.symm, List.mem_cons_self⟩)
      · exact Or.inl ⟨y, x, h.1.symm, h.2.symm, List.mem_cons_self⟩
      · exact Or.inr (Or.inr h)
    · rintro (⟨u, v, h3, h4, h⟩ | ⟨u, v, h3, h4, h⟩ | h)
      · rcases List.mem_cons.1 h with h | h
        · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.symm, h4.symm⟩)))
        · exact Or.inl ⟨u, v, h3, h4, h⟩
      · rcases List.mem_cons.1 h with h | h
        · cases h; exact Or.inr (Or.inr (Or.inl ⟨h3.symm, h4.symm⟩))
        · exact Or.inr (Or.inl ⟨u, v, h3, h4, h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem _root_.Aux.M12PartE.tags_foreach (T : Nat → tag) (F : Nat → M ra_state Unit state_exn)
    (hF : ∀ i (s : ra_state), i < s.node_tag.length →
      F i s = (M_success (), {s with node_tag := LUPDATE (T i) i s.node_tag})) :
    ∀ (ls : List Nat) (s : ra_state), good_ra_state s → (∀ i, i ∈ ls → i < s.dim) →
      ∃ s', st_ex_FOREACH ls F s = (M_success (), s') ∧ good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} ∧
        ∀ x, x < s.dim → EL x s'.node_tag = if x ∈ ls then T x else EL x s.node_tag := by
  intro ls
  induction ls with
  | nil => intro s hg _; exact ⟨s, rfl, hg, rfl, fun x _ => by simp⟩
  | cons i is ih =>
    intro s hg hb
    have li := (good_len hg (hb i List.mem_cons_self)).2.1
    have e1 := hF i s li
    obtain ⟨s2, e2, g2, f2, h2⟩ := ih {s with node_tag := LUPDATE (T i) i s.node_tag}
      (good_tag hg _ (len_LUPDATE _ _ _)) (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    refine ⟨s2, ?_, g2, f2, fun x hx => ?_⟩
    · simp only [st_ex_FOREACH, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind, e1]; exact e2
    · rw [h2 x hx, EL_LUPDATE]
      by_cases h : x = i
      · subst h; simp [li]
      · simp [h]

theorem _root_.Aux.M12PartE.upd_tag (i : Nat) (t : tag) (s : ra_state) (h : i < s.node_tag.length) :
    update_node_tag i t s = (M_success (), {s with node_tag := LUPDATE t i s.node_tag}) := by
  rw [update_node_tag_eqn, if_pos h]

/-- The tag chosen by `mk_tags`. -/
def _root_.Aux.M12PartE.tagOf (fs : num_set) (v : Nat) : tag :=
  if v % 4 = 1 then (match sptree.lookup v fs with | none => Atemp | some _ => Stemp)
  else if v % 4 = 3 then Stemp else Fixed (v / 2)

theorem _root_.Aux.M12PartE.tagOf_spec (fs : num_set) (v : Nat) :
    if is_phy_var v then tagOf fs v = Fixed (v / 2)
    else if is_stack_var v then tagOf fs v = Stemp
    else tagOf fs v = Atemp ∨ tagOf fs v = Stemp := by
  unfold is_phy_var is_stack_var tagOf
  by_cases h1 : v % 2 = 0
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : v % 4 = 3
    · rw [if_pos h2, if_neg (by omega), if_pos h2]
    · rw [if_neg h2, if_pos (by omega)]
      cases sptree.lookup v fs
      · exact Or.inl rfl
      · exact Or.inr rfl
/- HOL4: ∀ls s fa. good_ra_state s ∧ EVERY (λv. v < s.dim) ls ⇒ ∃s'. st_ex_FOREACH ls (λi. if fa i MOD 4 = 1 then case lookup (fa i) fs of NONE => update_node_tag i Atemp | SOME () => update_node_tag i Stemp else if fa i MOD 4 = 3 then update_node_tag i Stemp else update_node_tag i (Fixed (fa i DIV 2))) s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with node_tag := s'.node_tag ∧ ∀x. x < s.dim ⇒ if MEM x ls then if is_phy_var (fa x) then EL x s'.node_tag = Fixed (fa x DIV 2) else if is_stack_var (fa x) then EL x s'.node_tag = Stemp else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp else EL x s'.node_tag = EL x s.node_tag -/
theorem mk_tags_st_ex_FOREACH_lem (ls : List Nat) (s : ra_state) (fa : Nat → Nat) (fs : num_set) :
    good_ra_state s ∧ EVERY (fun v => v < s.dim) ls →
    ∃ s', st_ex_FOREACH ls (fun i =>
      if fa i % 4 = 1 then match sptree.lookup (fa i) fs with
        | none => update_node_tag i Atemp | some _ => update_node_tag i Stemp
      else if fa i % 4 = 3 then update_node_tag i Stemp else update_node_tag i (Fixed (fa i / 2))) s =
        (M_success (),s') ∧ good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} ∧
      ∀ x, x < s.dim → if MEM x ls then
        if is_phy_var (fa x) then EL x s'.node_tag = Fixed (fa x / 2)
        else if is_stack_var (fa x) then EL x s'.node_tag = Stemp
        else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp
      else EL x s'.node_tag = EL x s.node_tag := by
  rintro ⟨hg, hb⟩
  obtain ⟨s', h1, h2, h3, h4⟩ := tags_foreach (fun i => tagOf fs (fa i)) (fun i =>
      if fa i % 4 = 1 then match sptree.lookup (fa i) fs with
        | none => update_node_tag i Atemp | some _ => update_node_tag i Stemp
      else if fa i % 4 = 3 then update_node_tag i Stemp else update_node_tag i (Fixed (fa i / 2)))
    (by
      intro i s hi
      simp only [tagOf]
      by_cases h1 : fa i % 4 = 1
      · simp only [if_pos h1]
        cases sptree.lookup (fa i) fs <;> exact upd_tag _ _ _ hi
      · simp only [if_neg h1]
        by_cases h2 : fa i % 4 = 3
        · simp only [if_pos h2]; exact upd_tag _ _ _ hi
        · simp only [if_neg h2]; exact upd_tag _ _ _ hi)
    ls s hg ((Aux.EVERY_iff _ _).1 hb)
  refine ⟨s', h1, h2, h3, fun x hx => ?_⟩
  have h5 := h4 x hx
  by_cases hm : MEM x ls
  · rw [if_pos hm] at h5 ⊢
    rw [h5]; exact tagOf_spec fs (fa x)
  · rw [if_neg hm] at h5 ⊢; exact h5
/- HOL4: good_ra_state s ∧ n = s.dim ⇒ ∃s'. mk_tags n fs fa s = (M_success (),s') ∧ good_ra_state s' ∧ s' = s with node_tag := s'.node_tag ∧ ∀x y. x < n ∧ y = fa x ⇒ if is_phy_var y then EL x s'.node_tag = Fixed (y DIV 2) else if is_stack_var y then EL x s'.node_tag = Stemp else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp -/
theorem mk_tags_succeeds (s : ra_state) (n : Nat) (fs : num_set) (fa : Nat → Nat) :
    good_ra_state s ∧ n = s.dim →
    ∃ s', mk_tags n fs fa s = (M_success (),s') ∧ good_ra_state s' ∧ s' = {s with node_tag := s'.node_tag} ∧
      ∀ x y, x < n ∧ y = fa x →
        if is_phy_var y then EL x s'.node_tag = Fixed (y / 2)
        else if is_stack_var y then EL x s'.node_tag = Stemp
        else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp := by
  rintro ⟨hg, rfl⟩
  have key := tags_foreach (fun i => tagOf fs (fa i)) (fun i =>
      if fa i % 4 = 1 then match sptree.lookup (fa i) fs with
        | none => update_node_tag i Atemp | some () => update_node_tag i Stemp
      else if fa i % 4 = 3 then update_node_tag i Stemp else update_node_tag i (Fixed (fa i / 2)))
    (by
      intro i s hi
      simp only [tagOf]
      by_cases h1 : fa i % 4 = 1
      · simp only [if_pos h1]
        cases sptree.lookup (fa i) fs <;> exact upd_tag _ _ _ hi
      · simp only [if_neg h1]
        by_cases h2 : fa i % 4 = 3
        · simp only [if_pos h2]; exact upd_tag _ _ _ hi
        · simp only [if_neg h2]; exact upd_tag _ _ _ hi)
    (GENLIST id s.dim) s hg (fun i hi => (mem_GENLIST_id _ _).1 hi)
  obtain ⟨s', h1, h2, h3, h4⟩ := key
  refine ⟨s', h1, h2, h3, ?_⟩
  rintro x y ⟨hx, rfl⟩
  have h5 := h4 x hx
  rw [if_pos ((mem_GENLIST_id _ _).2 hx)] at h5
  rw [h5]; exact tagOf_spec fs (fa x)
/- HOL4: 2 * x DIV 2 = x -/
theorem TWOxDIV2 (x : Nat) : 2 * x / 2 = x := by omega
/- HOL4: ∀ls s.
  EVERY (λ(k,v). v < LENGTH s.node_tag) ls ⇒
  st_ex_MAP (λ(k,v). do t <- node_tag_sub v; return (k,extract_tag t) od) ls s =
  (M_success(MAP (λ(k,v). (k,extract_tag (EL v s.node_tag))) ls),s) -/
theorem extract_color_st_ex_MAP_lem {α : Type} :
    ∀ (ls : List (α × Nat)) (s : ra_state),
      EVERY (fun p => p.2 < LENGTH s.node_tag) ls →
      st_ex_MAP (fun p => st_ex_bind (node_tag_sub p.2)
        (fun t => st_ex_return (p.1, extract_tag t))) ls s =
        (M_success (MAP (fun p => (p.1, extract_tag (EL p.2 s.node_tag))) ls), s) := by
  intro ls s h
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := h
    simp only [st_ex_MAP, ml_monadBase.st_ex_bind, ml_monadBase.st_ex_return, node_tag_sub_eqn, if_pos hp,
      List.map_cons]
    have := ih hps
    simp only [ml_monadBase.st_ex_bind, ml_monadBase.st_ex_return] at this
    simp only [this]
/- HOL4: good_ra_state s ∧
  (∀x y. lookup x ta = SOME y ==> y < s.dim) /\
  wf ta ==>
  extract_color ta s =
  (M_success (map (λv. extract_tag (EL v s.node_tag)) ta ),s) -/
theorem extract_color_succeeds (s : ra_state) (ta : spt Nat) :
    good_ra_state s ∧ (∀ x y, sptree.lookup x ta = some y → y < s.dim) ∧
      sptree.wf ta → extract_color ta s =
        (M_success (sptree.map (fun v => extract_tag (EL v s.node_tag)) ta), s) := by
  rintro ⟨hg, hb, hw⟩
  have h := extract_color_st_ex_MAP_lem (sptree.toAList ta) s ((Aux.EVERY_iff _ _).2 fun p hp =>
    (good_len hg (hb p.1 p.2 ((mem_toAList _ _ _).1 hp))).2.1)
  have h2 : extract_color ta s = (M_success (sptree.fromAList _), s) := bind_ok h
  rw [h2, fromAList_map_toAList (fun v => extract_tag (EL v s.node_tag)) ta hw]
/- HOL4: good_ra_state s ∧ n < s.dim ⇒
  ∃b. is_not_coalesced n s = (M_success b, s) -/
theorem is_not_coalesced_succeeds (s : ra_state) (n : Nat) :
    good_ra_state s ∧ n < s.dim →
      ∃ b, is_not_coalesced n s = (M_success b, s) := by
  rintro ⟨hg, hn⟩
  exact Ok_st' (Ok_is_not_coalesced (good_len hg hn).2.2.2.1 fun _ => rfl)
/- HOL4: ∀atemps k lss lss' s.
  good_ra_state s ⇒
  ?ts fs. st_ex_PARTITION (split_degree s.dim k) atemps lss lss' s =
    (M_success (ts,fs),s) ∧
  EVERY (λx. MEM x (lss) ∨ MEM x atemps ) ts ∧
  EVERY (λx. MEM x (lss') ∨ MEM x atemps ) fs -/
theorem st_ex_PARTITION_split_degree :
    ∀ (atemps : List Nat) (k : Nat) (lss lss' : List Nat) (s : ra_state),
      good_ra_state s → ∃ ts fs,
        st_ex_PARTITION (split_degree s.dim k) atemps lss lss' s = (M_success (ts, fs), s) ∧
        EVERY (fun x => MEM x lss ∨ MEM x atemps) ts ∧
        EVERY (fun x => MEM x lss' ∨ MEM x atemps) fs := by
  intro atemps k lss lss' s hg
  obtain ⟨⟨ts, fs⟩, s', e, rfl, h1, h2⟩ := Ok_PARTITION (P := split_degree s.dim k) s atemps lss lss'
    (fun x _ => Ok_split_degree (fun h => ⟨(good_len hg h).2.2.2.1, (good_len hg h).2.2.1⟩) fun _ => rfl)
  exact ⟨ts, fs, e, (Aux.EVERY_iff _ _).2 h1, (Aux.EVERY_iff _ _).2 h2⟩
/- HOL4: ∀atemps lss lss' s.
  EVERY (λx. x < LENGTH s.move_related) atemps ⇒
  ?ts fs. st_ex_PARTITION move_related_sub atemps lss lss' s =
    (M_success (ts,fs),s) ∧
  EVERY (λx. MEM x lss ∨ MEM x atemps ) ts ∧
  EVERY (λx. MEM x lss' ∨ MEM x atemps ) fs -/
theorem st_ex_PARTITION_move_related_sub :
    ∀ (atemps lss lss' : List Nat) (s : ra_state),
      EVERY (fun x => x < LENGTH s.move_related) atemps → ∃ ts fs,
        st_ex_PARTITION reg_alloc.move_related_sub atemps lss lss' s = (M_success (ts, fs), s) ∧
        EVERY (fun x => MEM x lss ∨ MEM x atemps) ts ∧
        EVERY (fun x => MEM x lss' ∨ MEM x atemps) fs := by
  intro atemps lss lss' s hb
  rw [Aux.EVERY_iff] at hb
  obtain ⟨⟨ts, fs⟩, s', e, rfl, h1, h2⟩ := Ok_PARTITION (P := reg_alloc.move_related_sub) s atemps lss lss'
    (fun x hx => Ok_move_related_sub (hb x hx) rfl)
  exact ⟨ts, fs, e, (Aux.EVERY_iff _ _).2 h1, (Aux.EVERY_iff _ _).2 h2⟩

/-- Only the degrees changed, and their number did not. -/
def _root_.Aux.M12PartE.DegInv (s s' : ra_state) : Prop :=
  ∃ d, s' = {s with degrees := d} ∧ d.length = s.degrees.length

theorem _root_.Aux.M12PartE.ok_dec_deg {s s' : ra_state} {n : Nat} (h : DegInv s s') (hn : n < s.degrees.length) :
    Ok (dec_deg n) s' (fun _ s2 => DegInv s s2) := by
  obtain ⟨d, rfl, hd⟩ := h
  have hn' : n < d.length := by rw [hd]; exact hn
  exact Ok_bind (Ok_degrees_sub hn' (Ok_update_degrees hn' ⟨_, rfl, (len_LUPDATE _ _ _).trans hd⟩))

theorem _root_.Aux.M12PartE.ok_dec_degs {s s' : ra_state} {ls : List Nat} (h : DegInv s s')
    (hn : ∀ n, n ∈ ls → n < s.degrees.length) :
    Ok (st_ex_FOREACH ls dec_deg) s' (fun _ s2 => DegInv s s2) :=
  Ok_FOREACH (DegInv s) ls s' (fun x hx _ h' => ok_dec_deg h' (hn x hx)) h

theorem _root_.Aux.M12PartE.ok_dec_degree {s s' : ra_state} {n : Nat} (hg : good_ra_state s) (h : DegInv s s') :
    Ok (dec_degree n) s' (fun _ s2 => DegInv s s2) := by
  obtain ⟨d, rfl, hd⟩ := h
  refine Ok_bind (Ok_eq (a := s.dim) (s' := {s with degrees := d}) rfl ?_)
  refine Ok_ite (fun hn => ?_) (fun _ => Ok_ret ⟨d, rfl, hd⟩)
  refine Ok_bind (Ok_adj_ls_sub (good_len hg hn).1 ?_)
  exact ok_dec_degs ⟨d, rfl, hd⟩ fun v hv => (good_len hg (good_adj_lt hg hn hv)).2.2.1
/- HOL4: ∀ls s.
  EVERY (λv. v < s.dim) ls ∧ good_ra_state s ⇒
  ∃d. st_ex_FOREACH ls dec_deg s = (M_success (),s with degrees :=d) ∧
  LENGTH d = LENGTH s.degrees -/
theorem dec_deg_success : ∀ (ls : List Nat) (s : ra_state),
    EVERY (fun v => v < s.dim) ls ∧ good_ra_state s → ∃ d,
      st_ex_FOREACH ls dec_deg s = (M_success (), {s with degrees := d}) ∧
      LENGTH d = LENGTH s.degrees := by
  rintro ls s ⟨hb, hg⟩
  obtain ⟨⟨⟩, s', e, d, rfl, hd⟩ := ok_dec_degs (ls := ls) (s := s) (s' := s) ⟨s.degrees, rfl, rfl⟩
    fun n hn => (good_len hg ((Aux.EVERY_iff _ _).1 hb n hn)).2.2.1
  exact ⟨d, e, hd⟩
/- HOL4: ∀ls s.
  good_ra_state s ⇒ ∃d.
  st_ex_FOREACH ls dec_degree s = (M_success (),s with degrees :=d)∧
  LENGTH d = LENGTH s.degrees -/
theorem dec_degree_success : ∀ (ls : List Nat) (s : ra_state),
    good_ra_state s → ∃ d,
      st_ex_FOREACH ls dec_degree s = (M_success (), {s with degrees := d}) ∧
      LENGTH d = LENGTH s.degrees := by
  intro ls s hg
  obtain ⟨⟨⟩, s', e, d, rfl, hd⟩ := Ok_FOREACH (DegInv s) (f := dec_degree) ls s
    (fun x _ _ h' => ok_dec_degree hg h') ⟨s.degrees, rfl, rfl⟩
  exact ⟨d, e, hd⟩
/- HOL4: ∀xs ys. MEM x (smerge xs ys) ⇔ MEM x xs ∨ MEM x ys -/
theorem MEM_smerge {α : Type} (x : Nat × α) : ∀ xs ys,
    MEM x (smerge xs ys) ↔ MEM x xs ∨ MEM x ys := by
  intro xs
  induction xs with
  | nil => intro ys; simp [smerge, MEM]
  | cons p ps ih =>
    intro ys
    induction ys with
    | nil => simp [smerge, MEM]
    | cons q qs ihys =>
      by_cases hpq : p.1 ≥ q.1
      · rw [smerge]
        simp [hpq, MEM, ih, Prod.eta, or_assoc, or_left_comm, or_comm]
      · rw [smerge]
        simp [hpq, MEM, ihys, Prod.eta, or_assoc, or_left_comm, or_comm]
/- HOL4: EVERY (λx. x < LENGTH s.adj_ls) ls ⇒ ∃s'.
  revive_moves ls s = (M_success(),s') ∧
  s' = s with <| avail_moves_wl:=s'.avail_moves_wl;
    unavail_moves_wl := s'.unavail_moves_wl |> ∧
  EVERY (λx. MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.avail_moves_wl ∧
  EVERY (λx. MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.unavail_moves_wl -/
theorem revive_moves_success (s : ra_state) (ls : List Nat) :
    EVERY (fun x => x < LENGTH s.adj_ls) ls → ∃ s',
      revive_moves ls s = (M_success (), s') ∧
      s' = {s with avail_moves_wl := s'.avail_moves_wl, unavail_moves_wl := s'.unavail_moves_wl} ∧
      EVERY (fun x => MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.avail_moves_wl ∧
      EVERY (fun x => MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.unavail_moves_wl := by
  intro hb
  apply Ok_unit
  refine Ok_bind (Ok_eq (st_ex_MAP_adj_ls_sub ls s hb) ?_)
  refine Ok_bind (Ok_eq (a := s.unavail_moves_wl) (s' := s) rfl ?_)
  refine Ok_bind (Ok_eq (a := s.avail_moves_wl) (s' := s) rfl ?_)
  have hP := fun x => mem_PARTITION (fun p : Nat × Nat × Nat => EXISTS (fun ls => sorted_mem p.2.1 ls ∨ sorted_mem p.2.2 ls)
    (MAP (fun i => EL i s.adj_ls) ls)) x s.unavail_moves_wl
  refine ⟨(), _, rfl, rfl, (Aux.EVERY_iff _ _).2 fun x hx => ?_, (Aux.EVERY_iff _ _).2 fun x hx => ?_⟩
  · rcases (MEM_smerge x _ _).1 hx with hx | hx
    · exact List.mem_append_right _ (((hP x).1.1 ((mllist.sort_MEM _ _ _).1 hx)).1)
    · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (((hP x).2.1 hx).1)

/-- The relation kept by every step of the heuristics. -/
def _root_.Aux.M12PartE.Inv (s s' : ra_state) : Prop :=
  good_ra_state s' ∧ is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag

theorem _root_.Aux.M12PartE.Inv.rfl' {s : ra_state} (h : good_ra_state s) : Inv s s :=
  ⟨h, is_subgraph_refl _, rfl, rfl⟩

theorem _root_.Aux.M12PartE.Inv.deg {s0 s : ra_state} (h : Inv s0 s) {d : List Nat} (hd : d.length = s.degrees.length) :
    Inv s0 {s with degrees := d} := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h'⟩ := h
  exact ⟨⟨h1, h2, hd.trans h3, h4⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.coal {s0 s : ra_state} (h : Inv s0 s) {d : List Nat} (hd : d.length = s.coalesced.length)
    (hb : EVERY (fun v => v < s.dim) d) : Inv s0 {s with coalesced := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, hd.trans h4, h5, hb, h7⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.mr {s0 s : ra_state} (h : Inv s0 s) {d : List Prop}
    (hd : d.length = s.move_related.length) : Inv s0 {s with move_related := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, hd.trans h5, h6⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.simp {s0 s : ra_state} (h : Inv s0 s) {d : List Nat} (hd : ∀ v, v ∈ d → v < s.dim) :
    Inv s0 {s with simp_wl := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, (Aux.EVERY_iff _ _).2 hd, h10⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.spill {s0 s : ra_state} (h : Inv s0 s) {d : List Nat} (hd : ∀ v, v ∈ d → v < s.dim) :
    Inv s0 {s with spill_wl := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (Aux.EVERY_iff _ _).2 hd, h11⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.freeze {s0 s : ra_state} (h : Inv s0 s) {d : List Nat} (hd : ∀ v, v ∈ d → v < s.dim) :
    Inv s0 {s with freeze_wl := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, (Aux.EVERY_iff _ _).2 hd, h12⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.avail {s0 s : ra_state} (h : Inv s0 s) {d : List (Nat × Nat × Nat)}
    (hd : ∀ p, p ∈ d → p.2.1 < s.dim ∧ p.2.2 < s.dim) : Inv s0 {s with avail_moves_wl := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, (Aux.EVERY_iff _ _).2 hd, h13⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.unavail {s0 s : ra_state} (h : Inv s0 s) {d : List (Nat × Nat × Nat)}
    (hd : ∀ p, p ∈ d → p.2.1 < s.dim ∧ p.2.2 < s.dim) : Inv s0 {s with unavail_moves_wl := d} := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h'⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, (Aux.EVERY_iff _ _).2 hd, h14⟩, h'⟩

theorem _root_.Aux.M12PartE.Inv.stack {s0 s : ra_state} (h : Inv s0 s) (d : List Nat) :
    Inv s0 {s with stack := d} := h

theorem _root_.Aux.M12PartE.Inv.adj {s0 s s' : ra_state} (h : Inv s0 s) (hg : good_ra_state s')
    (hf : s' = {s with adj_ls := s'.adj_ls}) (hs : is_subgraph s.adj_ls s'.adj_ls) : Inv s0 s' :=
  ⟨hg, fun a b e => hs a b (h.2.1 a b e), h.2.2.1.trans (adj_dim hf).symm, h.2.2.2.trans (by rw [hf])⟩

/-- Bounds of the work lists of a good state. -/
theorem _root_.Aux.M12PartE.good_wl {s : ra_state} (h : good_ra_state s) :
    (∀ v, v ∈ s.simp_wl → v < s.dim) ∧ (∀ v, v ∈ s.spill_wl → v < s.dim) ∧ (∀ v, v ∈ s.freeze_wl → v < s.dim) ∧
    (∀ p, p ∈ s.avail_moves_wl → p.2.1 < s.dim ∧ p.2.2 < s.dim) ∧
    (∀ p, p ∈ s.unavail_moves_wl → p.2.1 < s.dim ∧ p.2.2 < s.dim) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨(Aux.EVERY_iff _ _).1 h9, (Aux.EVERY_iff _ _).1 h10, (Aux.EVERY_iff _ _).1 h11,
    (Aux.EVERY_iff _ _).1 h12, (Aux.EVERY_iff _ _).1 h13⟩

theorem _root_.Aux.M12PartE.ok_revive {s0 s : ra_state} (h : Inv s0 s) {ls : List Nat} (hb : ∀ v, v ∈ ls → v < s.dim) :
    Ok (revive_moves ls) s (fun _ s' => Inv s0 s' ∧ s'.dim = s.dim ∧ s'.spill_wl = s.spill_wl ∧
      s'.simp_wl = s.simp_wl ∧ s'.freeze_wl = s.freeze_wl) := by
  obtain ⟨s', e, f, h1, h2⟩ := revive_moves_success s ls
    ((Aux.EVERY_iff _ _).2 fun x hx => (good_len h.1 (hb x hx)).1)
  obtain ⟨_, _, _, w4, w5⟩ := good_wl h.1
  have w : ∀ p, p ∈ s.avail_moves_wl ++ s.unavail_moves_wl → p.2.1 < s.dim ∧ p.2.2 < s.dim := fun p hp =>
    (List.mem_append.1 hp).elim (w4 p) (w5 p)
  refine Ok_eq e ?_
  rw [Aux.EVERY_iff] at h1 h2
  rw [f]
  exact ⟨(h.avail fun p hp => w p (h1 p hp)).unavail fun p hp => w p (h2 p hp), rfl, rfl, rfl, rfl⟩

theorem _root_.Aux.M12PartE.ok_unspill {s0 s : ra_state} (h : Inv s0 s) (k : Nat) :
    Ok (unspill k) s (fun _ s' => Inv s0 s') := by
  refine Ok_bind (Ok_eq (a := s.dim) (s' := s) rfl ?_)
  refine Ok_bind (Ok_eq (a := s.spill_wl) (s' := s) rfl ?_)
  obtain ⟨ts, fs, e, h1, h2⟩ := st_ex_PARTITION_split_degree s.spill_wl k [] [] s h.1
  rw [Aux.EVERY_iff] at h1 h2
  obtain ⟨_, w2, _⟩ := good_wl h.1
  have b1 : ∀ v, v ∈ ts → v < s.dim := fun v hv => w2 v ((h1 v hv).resolve_left List.not_mem_nil)
  have b2 : ∀ v, v ∈ fs → v < s.dim := fun v hv => w2 v ((h2 v hv).resolve_left List.not_mem_nil)
  refine Ok_bind (Ok_eq e ?_)
  refine Ok_seq ((ok_revive h b1).mono ?_)
  rintro _ s1 ⟨i1, d1, _, _, _⟩
  rw [← d1] at b1 b2
  obtain ⟨tt, ff, e2, h3, h4⟩ := st_ex_PARTITION_move_related_sub ts [] [] s1
    ((Aux.EVERY_iff _ _).2 fun v hv => (good_len i1.1 (b1 v hv)).2.2.2.2)
  rw [Aux.EVERY_iff] at h3 h4
  refine Ok_bind (Ok_eq e2 ?_)
  obtain ⟨u1, _, u3, _⟩ := good_wl i1.1
  have i2 := i1.spill b2
  have i3 := i2.simp (d := ff ++ s1.simp_wl) fun v hv => (List.mem_append.1 hv).elim
    (fun hv => b1 v ((h4 v hv).resolve_left List.not_mem_nil)) (u1 v)
  have i4 := i3.freeze (d := tt ++ s1.freeze_wl) fun v hv => (List.mem_append.1 hv).elim
    (fun hv => b1 v ((h3 v hv).resolve_left List.not_mem_nil)) (u3 v)
  exact ⟨(), _, rfl, i4⟩

theorem _root_.Aux.M12PartE.ok_push {s0 s : ra_state} (h : Inv s0 s) {x : Nat} (hx : x < s.dim) :
    Ok (push_stack x) s (fun _ s' => Inv s0 s' ∧
      ∃ d mr st, s' = {s with degrees := d, move_related := mr, stack := st} ∧
        d.length = s.degrees.length ∧ mr.length = s.move_related.length) := by
  obtain ⟨_, _, l3, _, l5⟩ := good_len h.1 hx
  refine Ok_bind (Ok_eq (a := s.stack) (s' := s) rfl ?_)
  refine Ok_seq (Ok_update_degrees l3 (Ok_seq (Ok_update_move_related l5 ?_)))
  exact ⟨(), _, rfl, ((h.deg (len_LUPDATE _ _ _)).mr (len_LUPDATE _ _ _)).stack _,
    _, _, _, rfl, len_LUPDATE _ _ _, len_LUPDATE _ _ _⟩

theorem _root_.Aux.M12PartE.ok_pushes {s0 s : ra_state} (h : Inv s0 s) {ls : List Nat} (hx : ∀ x, x ∈ ls → x < s.dim) :
    Ok (st_ex_FOREACH ls push_stack) s (fun _ s' => Inv s0 s' ∧
      ∃ d mr st, s' = {s with degrees := d, move_related := mr, stack := st} ∧
        d.length = s.degrees.length ∧ mr.length = s.move_related.length) := by
  refine Ok_FOREACH (fun s' => Inv s0 s' ∧ ∃ d mr st, s' = {s with degrees := d, move_related := mr, stack := st} ∧
        d.length = s.degrees.length ∧ mr.length = s.move_related.length) ls s ?_
        ⟨h, s.degrees, s.move_related, s.stack, rfl, rfl, rfl⟩
  rintro x hm s1 ⟨i1, d, mr, st, rfl, h1, h2⟩
  refine (ok_push i1 (hx x hm)).mono ?_
  rintro _ s2 ⟨i2, d', mr', st', rfl, h1', h2'⟩
  exact ⟨i2, d', mr', st', rfl, h1'.trans h1, h2'.trans h2⟩

/-- `dec_degree` keeps the invariant. -/
theorem _root_.Aux.M12PartE.ok_dec1 {s0 s : ra_state} (h : Inv s0 s) (n : Nat) :
    Ok (dec_degree n) s (fun _ s' => Inv s0 s' ∧ DegInv s s') := by
  refine (ok_dec_degree h.1 (s := s) ⟨s.degrees, rfl, rfl⟩).mono ?_
  rintro _ s' ⟨d, rfl, hd⟩
  exact ⟨h.deg hd, d, rfl, hd⟩
/- HOL4: ∀k s. good_ra_state s ⇒ ∃s' b.
  unspill k s = (M_success (),s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem unspill_success {α : Type} [Nonempty α] : ∀ (k : Nat) (s : ra_state),
    good_ra_state s → ∃ s', ∃ _b : α,
      unspill k s = (M_success (), s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro k s hg
  obtain ⟨⟨⟩, s', e, h⟩ := ok_unspill (Inv.rfl' hg) k
  exact ⟨s', Classical.ofNonempty, e, h⟩
/- HOL4: ∀ls s. EVERY (λx. x < s.dim) ls ∧ good_ra_state s ⇒ ∃d mr st.
  st_ex_FOREACH ls push_stack s = (M_success (),
    s with <| degrees:=d; move_related:=mr;stack:=st |>)∧
  LENGTH d = LENGTH s.degrees ∧ LENGTH mr = LENGTH s.move_related -/
theorem push_stack_success : ∀ (ls : List Nat) (s : ra_state),
    EVERY (fun x => x < s.dim) ls ∧ good_ra_state s → ∃ d mr st,
      st_ex_FOREACH ls push_stack s =
        (M_success (), {s with degrees := d, move_related := mr, stack := st}) ∧
      LENGTH d = LENGTH s.degrees ∧ LENGTH mr = LENGTH s.move_related := by
  rintro ls s ⟨hb, hg⟩
  obtain ⟨⟨⟩, s', e, _, d, mr, st, rfl, h1, h2⟩ := ok_pushes (Inv.rfl' hg) ((Aux.EVERY_iff _ _).1 hb)
  exact ⟨d, mr, st, e, h1, h2⟩

theorem _root_.Aux.M12PartE.ok_simplify {s0 s : ra_state} (h : Inv s0 s) (k : Nat) :
    Ok (do_simplify k) s (fun _ s' => Inv s0 s') := by
  refine Ok_bind (Ok_eq (a := s.simp_wl) (s' := s) rfl ?_)
  refine Ok_ite (fun _ => Ok_ret h) (fun _ => ?_)
  obtain ⟨d, e, hd⟩ := dec_degree_success s.simp_wl s h.1
  refine Ok_seq (Ok_eq e ?_)
  refine Ok_seq ((ok_pushes (h.deg hd) (good_wl h.1).1).mono ?_)
  rintro _ s1 ⟨i1, _⟩
  refine Ok_seq (Ok_eq (a := ()) (s' := {s1 with simp_wl := []}) rfl ?_)
  refine Ok_bind ((ok_unspill (i1.simp (d := []) (by simp)) k).mono ?_)
  exact fun _ s2 i2 => Ok_ret i2
/- HOL4: ∀s. good_ra_state s ⇒ ∃s' b.
  do_simplify k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_simplify_success (k : Nat) : ∀ (s : ra_state),
    good_ra_state s → ∃ s' b,
      do_simplify k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro s hg
  obtain ⟨b, s', e, h⟩ := ok_simplify (Inv.rfl' hg) k
  exact ⟨s', b, e, h⟩
/- HOL4: ∀ls acc s.
  EVERY (λx. x < LENGTH s.coalesced) ls ∧
  EVERY (λx. x < LENGTH s.coalesced) acc ⇒
  ?ts fs. st_ex_FILTER is_not_coalesced ls acc s = (M_success ts,s) ∧
  EVERY (λx. x < LENGTH s.coalesced) ts -/
theorem st_ex_FILTER_is_not_coalesced {α : Type} [Nonempty α] :
    ∀ (ls acc : List Nat) (s : ra_state),
      EVERY (fun x => x < LENGTH s.coalesced) ls ∧
      EVERY (fun x => x < LENGTH s.coalesced) acc → ∃ ts, ∃ _fs : α,
        st_ex_FILTER is_not_coalesced ls acc s = (M_success ts, s) ∧
        EVERY (fun x => x < LENGTH s.coalesced) ts := by
  rintro ls acc s ⟨h1, h2⟩
  rw [Aux.EVERY_iff] at h1 h2
  obtain ⟨ts, s', e, rfl, h⟩ := Ok_FILTER (P := is_not_coalesced) (fun _ => True) s ls acc
    (fun x hx => Ok_is_not_coalesced (h1 x hx) fun _ => ⟨rfl, fun _ => trivial⟩)
  exact ⟨ts, Classical.ofNonempty, e, (Aux.EVERY_iff _ _).2 fun x hx =>
    (h x hx).elim (h2 x) fun h => h1 x h.1⟩
/- HOL4: ∀x y s. good_ra_state s ∧ x < s.dim ∧ y < s.dim ⇒ ∃b.
  consistency_ok x y s = (M_success b,s) ∧ (b ⇒ x < s.dim ∧ y < s.dim) -/
theorem consistency_ok_success : ∀ (x y : Nat) (s : ra_state),
    good_ra_state s ∧ x < s.dim ∧ y < s.dim → ∃ b,
      consistency_ok x y s = (M_success b, s) ∧ (b → x < s.dim ∧ y < s.dim) := by
  rintro x y s ⟨hg, hx, hy⟩
  obtain ⟨_, lx2, _, _, lx5⟩ := good_len hg hx
  obtain ⟨ly1, ly2, _, _, ly5⟩ := good_len hg hy
  apply Ok_st
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, False.elim⟩) (fun _ => ?_)
  refine Ok_bind (Ok_adj_ls_sub ly1 ?_)
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, False.elim⟩) (fun _ => ?_)
  refine Ok_bind (Ok_is_Fixed lx2 fun _ => Ok_bind (Ok_is_Fixed ly2 fun _ => ?_))
  exact Ok_bind (Ok_move_related_sub lx5 (Ok_bind (Ok_move_related_sub ly5 (Ok_ret ⟨rfl, fun _ => ⟨hx, hy⟩⟩))))
/- HOL4: ∀ls acc s.
  good_ra_state s ∧ EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ls ⇒
  ?ts. st_ex_FILTER (λ(_,x,y). consistency_ok x y) ls acc s = (M_success ts,s) ∧
  EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim ∨ MEM (p,(x,y)) acc) ts -/
theorem st_ex_FILTER_consistency_ok :
    ∀ (ls acc : List (Nat × Nat × Nat)) (s : ra_state),
      good_ra_state s ∧ EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) ls → ∃ ts,
        st_ex_FILTER (fun p => consistency_ok p.2.1 p.2.2) ls acc s = (M_success ts, s) ∧
        EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim ∨ MEM p acc) ts := by
  rintro ls acc s ⟨hg, h1⟩
  rw [Aux.EVERY_iff] at h1
  obtain ⟨ts, s', e, rfl, h⟩ := Ok_FILTER (P := fun p : Nat × Nat × Nat => consistency_ok p.2.1 p.2.2)
    (fun _ => True) s ls acc (fun p hp => by
      obtain ⟨b, e, _⟩ := consistency_ok_success p.2.1 p.2.2 s ⟨hg, h1 p hp⟩
      exact Ok_eq e ⟨rfl, fun _ => trivial⟩)
  exact ⟨ts, e, (Aux.EVERY_iff _ _).2 fun x hx => (h x hx).elim Or.inr fun h => Or.inl (h1 x h.1)⟩
/- HOL4: ∀ls acc s.
  EVERY (λx. x < LENGTH s.node_tag) ls ∧ EVERY (λx. x < LENGTH s.node_tag) acc ⇒
  ?ts fs. st_ex_FILTER (considered_var k) ls acc s = (M_success ts,s) ∧
  EVERY (λx. x < LENGTH s.node_tag) ts -/
theorem st_ex_FILTER_considered_var {α : Type} [Nonempty α] (k : Nat) :
    ∀ (ls acc : List Nat) (s : ra_state),
      EVERY (fun x => x < LENGTH s.node_tag) ls ∧
      EVERY (fun x => x < LENGTH s.node_tag) acc → ∃ ts, ∃ _fs : α,
        st_ex_FILTER (considered_var k) ls acc s = (M_success ts, s) ∧
        EVERY (fun x => x < LENGTH s.node_tag) ts := by
  rintro ls acc s ⟨h1, h2⟩
  rw [Aux.EVERY_iff] at h1 h2
  obtain ⟨ts, s', e, rfl, h⟩ := Ok_FILTER (P := considered_var k) (fun _ => True) s ls acc
    (fun x hx => Ok_considered_var (h1 x hx) fun _ => ⟨rfl, fun _ => trivial⟩)
  exact ⟨ts, Classical.ofNonempty, e, (Aux.EVERY_iff _ _).2 fun x hx =>
    (h x hx).elim (h2 x) fun h => h1 x h.1⟩

theorem _root_.Aux.M12PartE.ok_filter_cv {s : ra_state} (hg : good_ra_state s) (k : Nat) {ls : List Nat}
    (hb : ∀ v, v ∈ ls → v < s.dim) : Ok (st_ex_FILTER (considered_var k) ls []) s
      (fun ts s' => s' = s ∧ ∀ v, v ∈ ts → v < s.dim) := by
  refine (Ok_FILTER (P := considered_var k) (fun _ => True) s ls [] fun x hx =>
    Ok_considered_var (good_len hg (hb x hx)).2.1 fun _ => ⟨rfl, fun _ => trivial⟩).mono ?_
  rintro ts s' ⟨rfl, h⟩
  exact ⟨rfl, fun v hv => (h v hv).elim (fun h => absurd h List.not_mem_nil) fun h => hb v h.1⟩

theorem _root_.Aux.M12PartE.ok_map_deg {s : ra_state} (hg : good_ra_state s) (k : Nat) {ls : List Nat}
    (hb : ∀ v, v ∈ ls → v < s.dim) : Ok (st_ex_MAP (deg_or_inf k) ls) s (fun _ s' => s' = s) :=
  Ok_MAP s ls fun x hx => Ok_deg_or_inf (good_len hg (hb x hx)).2.1 (good_len hg (hb x hx)).2.2.1 fun _ => rfl
/- HOL4: good_ra_state s ∧ x < s.dim ∧ y < s.dim ⇒ ∃opt.
  bg_ok k x y s = (M_success opt, s) ∧ case opt of NONE => T
  | SOME (case1,case2) =>
    EVERY (\v. v < s.dim) case1 ∧ EVERY (\v.v<s.dim) case2 -/
theorem bg_ok_success (s : ra_state) (x y k : Nat) :
    good_ra_state s ∧ x < s.dim ∧ y < s.dim → ∃ opt,
      bg_ok k x y s = (M_success opt, s) ∧
      (match opt with
      | none => True
      | some (case1, case2) =>
        EVERY (fun v => v < s.dim) case1 ∧ EVERY (fun v => v < s.dim) case2) := by
  rintro ⟨hg, hx, hy⟩
  apply Ok_st
  refine Ok_bind (Ok_adj_ls_sub (good_len hg hx).1 (Ok_bind (Ok_adj_ls_sub (good_len hg hy).1 ?_)))
  have hP := fun v => mem_PARTITION (fun v => sorted_mem v (EL x s.adj_ls)) v (EL y s.adj_ls)
  refine Ok_bind ((ok_filter_cv hg k (fun v hv => good_adj_lt hg hy ((hP v).1.1 hv).1)).mono ?_)
  rintro c1 _ ⟨rfl, b1⟩
  refine Ok_bind ((ok_filter_cv hg k (fun v hv => good_adj_lt hg hy ((hP v).2.1 hv).1)).mono ?_)
  rintro c2 _ ⟨rfl, b2⟩
  refine Ok_bind ((ok_map_deg hg k b2).mono ?_)
  rintro ds _ rfl
  have fin := And.intro ((Aux.EVERY_iff _ _).2 b1) ((Aux.EVERY_iff _ _).2 b2)
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, fin⟩) (fun _ => ?_)
  refine Ok_bind ((ok_filter_cv hg k (fun v hv => good_adj_lt hg hx ((mem_FILTER _ _ _).1 hv).1)).mono ?_)
  rintro c3 _ ⟨rfl, b3⟩
  refine Ok_bind ((ok_map_deg hg (k + 1) b1).mono ?_)
  rintro ds1 _ rfl
  refine Ok_bind ((ok_map_deg hg k b3).mono ?_)
  rintro ds3 _ rfl
  exact Ok_ite (fun _ => Ok_ret ⟨rfl, fin⟩) (fun _ => Ok_ret ⟨rfl, trivial⟩)
/- HOL4: ∀x s. x < s.dim ∧ good_ra_state s ⇒ ∃y s' coal.
  coalesce_parent x s = (M_success y, s') ∧ y < s.dim ∧
  good_ra_state s' ∧ s' = s with coalesced:=coal -/
theorem coalesce_parent_success : ∀ (x : Nat) (s : ra_state),
    x < s.dim ∧ good_ra_state s → ∃ y s' coal,
      coalesce_parent x s = (M_success y, s') ∧ y < s.dim ∧
      good_ra_state s' ∧ s' = {s with coalesced := coal} := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rintro s ⟨hx, hg⟩
    have hc := good_coal_lt hg hx
    have key : Ok (coalesce_parent x) s (fun y s' => ∃ coal, y < s.dim ∧ good_ra_state s' ∧
        s' = {s with coalesced := coal}) := by
      rw [coalesce_parent]
      refine Ok_bind (Ok_coalesced_sub (good_len hg hx).2.2.2.1 ?_)
      refine Ok_bind (Ok_is_Fixed (good_len hg hc).2.1 fun b => ?_)
      refine Ok_ite (fun _ => Ok_ret ⟨s.coalesced, hc, hg, rfl⟩) (fun _ => ?_)
      refine Ok_ite (fun _ => Ok_ret ⟨s.coalesced, hx, hg, rfl⟩) (fun h => ?_)
      obtain ⟨y, s', coal, e, hy, hg', hs'⟩ := ih _ (Nat.lt_of_not_le h) s ⟨hc, hg⟩
      refine Ok_bind (Ok_eq e ?_)
      have hx' : x < s'.dim := by rw [hs']; exact hx
      have hy' : y < s'.dim := by rw [hs']; exact hy
      refine Ok_bind (Ok_update_coalesced (good_len hg' hx').2.2.2.1 (Ok_ret ⟨LUPDATE y x s'.coalesced, hy, ?_, ?_⟩))
      · exact ((Inv.rfl' hg').coal (len_LUPDATE _ _ _) (EVERY_LUPDATE _ hg'.2.2.2.2.2.1 hy')).1
      · rw [hs']
    obtain ⟨y, s', e, coal, h⟩ := key
    exact ⟨y, s', coal, e, h⟩
/- HOL4: x < s.dim ∧ y < s.dim ∧ good_ra_state s ⇒ ∃x2 y2.
  canonize_move x y s = (M_success(x2,y2),s) ∧ x2 < s.dim ∧ y2 < s.dim -/
theorem canonize_move_success (x y : Nat) (s : ra_state) :
    x < s.dim ∧ y < s.dim ∧ good_ra_state s → ∃ x2 y2,
      canonize_move x y s = (M_success (x2, y2), s) ∧ x2 < s.dim ∧ y2 < s.dim := by
  rintro ⟨hx, hy, hg⟩
  have key : Ok (canonize_move x y) s (fun p s' => s' = s ∧ p.1 < s.dim ∧ p.2 < s.dim) := by
    refine Ok_bind (Ok_is_Fixed (good_len hg hx).2.1 fun _ => Ok_bind (Ok_is_Fixed (good_len hg hy).2.1 fun _ => ?_))
    refine Ok_ite (fun _ => Ok_ret ⟨rfl, hy, hx⟩) (fun _ => Ok_ite (fun _ => Ok_ret ⟨rfl, hx, hy⟩) fun _ => ?_)
    exact Ok_ite (fun _ => Ok_ret ⟨rfl, hx, hy⟩) (fun _ => Ok_ret ⟨rfl, hy, hx⟩)
  obtain ⟨⟨x2, y2⟩, s', e, rfl, h⟩ := key
  exact ⟨x2, y2, e, h⟩
/- HOL4: ∀ls acc s.
  good_ra_state s ∧ EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ls ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) acc ⇒ ∃ores ys s' coal.
  st_ex_FIRST consistency_ok (bg_ok k) ls acc s = (M_success (ores,ys),s') ∧
  good_ra_state s' ∧ s' = s with coalesced:=coal ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ys ∧
  case ores of SOME((x,y),(case1,case2),rest) => x < s.dim ∧ y < s.dim ∧
    EVERY (\v. v < s.dim) case1 ∧ EVERY (\v. v < s.dim) case2 ∧
    EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) rest | _ => T -/
theorem st_ex_FIRST_consistency_ok_bg_ok (k : Nat) :
    ∀ (ls acc : List (Nat × Nat × Nat)) (s : ra_state),
      good_ra_state s ∧ EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) ls ∧
      EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) acc → ∃ ores ys s' coal,
        st_ex_FIRST consistency_ok (bg_ok k) ls acc s = (M_success (ores, ys), s') ∧
        good_ra_state s' ∧ s' = {s with coalesced := coal} ∧
        EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) ys ∧
        (match ores with
        | some ((x, y), (case1, case2), rest) => x < s.dim ∧ y < s.dim ∧
          EVERY (fun v => v < s.dim) case1 ∧ EVERY (fun v => v < s.dim) case2 ∧
          EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) rest
        | none => True) := by
  intro ls
  induction ls with
  | nil => rintro acc s ⟨hg, _, ha⟩; exact ⟨none, acc, s, s.coalesced, rfl, hg, rfl, ha, trivial⟩
  | cons m ms ih =>
    obtain ⟨p, x, y⟩ := m
    rintro acc s ⟨hg, ⟨⟨hx, hy⟩, hms⟩, ha⟩
    have key : Ok (st_ex_FIRST consistency_ok (bg_ok k) ((p, x, y) :: ms) acc) s (fun r s' => ∃ coal,
        good_ra_state s' ∧ s' = {s with coalesced := coal} ∧
        EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) r.2 ∧
        (match r.1 with
        | some ((x, y), (case1, case2), rest) => x < s.dim ∧ y < s.dim ∧
          EVERY (fun v => v < s.dim) case1 ∧ EVERY (fun v => v < s.dim) case2 ∧
          EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) rest
        | none => True)) := by
      obtain ⟨x1, s1, c1, e1, hx1, hg1, f1⟩ := coalesce_parent_success x s ⟨hx, hg⟩
      obtain ⟨y1, s2, c2, e2, hy1, hg2, f2⟩ := coalesce_parent_success y s1 ⟨by rw [f1]; exact hy, hg1⟩
      have hd1 : s1.dim = s.dim := by rw [f1]
      have hf : s2 = {s with coalesced := c2} := by rw [f2, f1]
      have hd : s2.dim = s.dim := by rw [hf]
      have hx2 : x1 < s2.dim := by rw [hd]; exact hx1
      have hy2 : y1 < s2.dim := by rw [hd, ← hd1]; exact hy1
      have rc : ∀ acc', EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) acc' →
          Ok (st_ex_FIRST consistency_ok (bg_ok k) ms acc') s2 (fun r s' => ∃ coal,
            good_ra_state s' ∧ s' = {s with coalesced := coal} ∧
            EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) r.2 ∧
            (match r.1 with
            | some ((x, y), (case1, case2), rest) => x < s.dim ∧ y < s.dim ∧
              EVERY (fun v => v < s.dim) case1 ∧ EVERY (fun v => v < s.dim) case2 ∧
              EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) rest
            | none => True)) := by
        intro acc' h
        obtain ⟨ores, ys, s', coal, e, g, f, h1, h2⟩ :=
          ih acc' s2 ⟨hg2, by rw [hd]; exact hms, by rw [hd]; exact h⟩
        rw [hd] at h1
        refine Ok_eq e ⟨coal, g, by rw [f, hf], h1, ?_⟩
        cases ores with
        | none => trivial
        | some r => obtain ⟨⟨a, b⟩, ⟨c, d⟩, r⟩ := r; simp only [hd] at h2; exact h2
      refine Ok_bind (Ok_eq e1 (Ok_bind (Ok_eq e2 ?_)))
      obtain ⟨b, e3, _⟩ := consistency_ok_success x1 y1 s2 ⟨hg2, hx2, hy2⟩
      refine Ok_bind (Ok_eq e3 ?_)
      refine Ok_ite (fun _ => rc acc ha) (fun _ => ?_)
      obtain ⟨x3, y3, e4, hx3, hy3⟩ := canonize_move_success x1 y1 s2 ⟨hx2, hy2, hg2⟩
      refine Ok_bind (Ok_eq e4 ?_)
      obtain ⟨opt, e5, h5⟩ := bg_ok_success (k := k) (x := x3) (y := y3) (s := s2) ⟨hg2, hx3, hy3⟩
      refine Ok_bind (Ok_eq e5 ?_)
      rw [hd] at hx3 hy3
      cases opt with
      | none => exact rc _ ⟨⟨hx3, hy3⟩, ha⟩
      | some pr =>
        obtain ⟨d1, d2⟩ := pr
        simp only [hd] at h5
        exact Ok_ret ⟨c2, hg2, hf, ha, hx3, hy3, h5.1, h5.2, hms⟩
    obtain ⟨⟨ores, ys⟩, s', e, coal, h⟩ := key
    exact ⟨ores, ys, s', coal, e, h⟩

theorem _root_.Aux.M12PartE.ok_inc_deg {s0 s : ra_state} (h : Inv s0 s) {n : Nat} (hn : n < s.dim) (d : Nat) :
    Ok (inc_deg n d) s (fun _ s' => Inv s0 s' ∧ s'.dim = s.dim) := by
  obtain ⟨_, _, l3, _, _⟩ := good_len h.1 hn
  exact Ok_bind (Ok_degrees_sub l3 (Ok_update_degrees l3 ⟨h.deg (len_LUPDATE _ _ _), rfl⟩))

theorem _root_.Aux.M12PartE.ok_coalesce_real {s0 s : ra_state} (h : Inv s0 s) {x y : Nat} {c1 c2 : List Nat}
    (hy : y < s.dim) (hx : x < s.dim) (h1 : EVERY (fun v => v < s.dim) c1) (h2 : EVERY (fun v => v < s.dim) c2) :
    Ok (do_coalesce_real x y c1 c2) s (fun _ s' => Inv s0 s' ∧ s'.dim = s.dim) := by
  have rest : ∀ s1, Inv s0 s1 → s1.dim = s.dim → Ok (st_ex_bind (list_insert_edge x c2) fun _ =>
      st_ex_bind (st_ex_FOREACH c1 dec_deg) fun _ => push_stack y) s1 (fun _ s' => Inv s0 s' ∧ s'.dim = s.dim) := by
    intro s1 i1 d1
    obtain ⟨s2, e2, g2, f2, he⟩ := list_insert_edge_succeeds c2 x s1 ⟨i1.1, by rw [d1]; exact hx, by rw [d1]; exact h2⟩
    have i2 : Inv s0 s2 := i1.adj g2 f2 fun a b h => (he a b).2 (Or.inr (Or.inr h))
    have d2 : s2.dim = s.dim := (adj_dim f2).trans d1
    refine Ok_bind (Ok_eq e2 ?_)
    obtain ⟨d, e3, hl⟩ := dec_deg_success c1 s2 ⟨by rw [d2]; exact h1, i2.1⟩
    refine Ok_bind (Ok_eq e3 ?_)
    refine (ok_push (i2.deg hl) (x := y) (by show y < s2.dim; rw [d2]; exact hy)).mono ?_
    rintro _ s4 ⟨i4, _, _, _, rfl, _⟩
    exact ⟨i4, d2⟩
  have i1 : Inv s0 {s with coalesced := LUPDATE x y s.coalesced} :=
    h.coal (len_LUPDATE _ _ _) (EVERY_LUPDATE _ h.1.2.2.2.2.2.1 hx)
  refine Ok_bind (Ok_update_coalesced (good_len h.1 hy).2.2.2.1 ?_)
  refine Ok_bind (Ok_is_Fixed (good_len h.1 hx).2.1 fun b => ?_)
  refine Ok_ite (fun _ => ?_) (fun _ => ?_)
  · exact Ok_bind (Ok_ret (rest _ i1 rfl))
  · refine Ok_bind ((ok_inc_deg i1 hx _).mono ?_)
    rintro _ s2 ⟨i2, d2⟩
    exact rest s2 i2 d2
/- HOL4: ∀x y case1 case2 s.
  y < s.dim ∧ x < s.dim ∧ EVERY (\v. v < s.dim) case1 ∧
  EVERY (\v. v < s.dim) case2 ∧ good_ra_state s ⇒ ∃s'.
  do_coalesce_real x y case1 case2 s = (M_success (),s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_coalesce_real_success : ∀ (x y : Nat) (case1 case2 : List Nat) (s : ra_state),
    y < s.dim ∧ x < s.dim ∧ EVERY (fun v => v < s.dim) case1 ∧
    EVERY (fun v => v < s.dim) case2 ∧ good_ra_state s → ∃ s',
      do_coalesce_real x y case1 case2 s = (M_success (), s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  rintro x y c1 c2 s ⟨hy, hx, h1, h2, hg⟩
  obtain ⟨⟨⟩, s', e, h, _⟩ := ok_coalesce_real (Inv.rfl' hg) hy hx h1 h2
  exact ⟨s', e, h⟩

theorem _root_.Aux.M12PartE.ok_respill {s0 s : ra_state} (h : Inv s0 s) (k : Nat) {x : Nat} (hx : x < s.dim) :
    Ok (respill k x) s (fun _ s' => Inv s0 s') := by
  refine Ok_bind (Ok_degrees_sub (good_len h.1 hx).2.2.1 ?_)
  refine Ok_ite (fun _ => Ok_ret h) (fun _ => ?_)
  refine Ok_bind (Ok_eq (a := s.freeze_wl) (s' := s) rfl ?_)
  refine Ok_ite (fun _ => ?_) (fun _ => Ok_ret h)
  obtain ⟨_, w2, w3, _⟩ := good_wl h.1
  have i1 : Inv s0 {s with spill_wl := [x] ++ s.spill_wl} := h.spill fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · rw [List.mem_singleton.1 hv]; exact hx
    · exact w2 v hv
  refine Ok_bind (Ok_eq (a := ()) (s' := {s with spill_wl := [x] ++ s.spill_wl}) rfl ?_)
  exact Ok_eq (a := ()) (s' := {s with spill_wl := [x] ++ s.spill_wl, freeze_wl := FILTER (fun y => y ≠ x) s.freeze_wl})
    rfl (i1.freeze fun v hv => w3 v ((mem_FILTER _ _ _).1 hv).1)

theorem _root_.Aux.M12PartE.ok_coalesce {s0 s : ra_state} (h : Inv s0 s) (k : Nat) :
    Ok (do_coalesce k) s (fun _ s' => Inv s0 s') := by
  unfold do_coalesce
  refine Ok_bind (Ok_eq (m := get_avail_moves_wl) (a := s.avail_moves_wl) (s' := s) rfl ?_)
  obtain ⟨_, _, _, w4, w5⟩ := good_wl h.1
  obtain ⟨ores, ys, s1, coal, e, g1, f1, h1, h2⟩ := st_ex_FIRST_consistency_ok_bg_ok k s.avail_moves_wl [] s
    ⟨h.1, (Aux.EVERY_iff _ _).2 w4, trivial⟩
  rw [Aux.EVERY_iff] at h1
  refine Ok_bind (Ok_eq e ?_)
  have i1 : Inv s0 s1 := by
    have : is_subgraph s0.adj_ls s1.adj_ls ∧ s0.dim = s1.dim ∧ s0.node_tag = s1.node_tag := by
      rw [f1]; exact h.2
    exact ⟨g1, this⟩
  have d1 : s1.dim = s.dim := by rw [f1]
  have u1 : s1.unavail_moves_wl = s.unavail_moves_wl := by rw [f1]
  have i2 : Inv s0 {s1 with unavail_moves_wl := ys ++ s1.unavail_moves_wl} := i1.unavail fun p hp => by
    rw [d1]; rw [u1] at hp
    exact (List.mem_append.1 hp).elim (h1 p) (w5 p)
  refine Ok_bind (Ok_eq (a := ()) (s' := {s1 with unavail_moves_wl := ys ++ s1.unavail_moves_wl}) rfl ?_)
  cases ores with
  | none =>
    refine Ok_bind (Ok_eq (a := ())
      (s' := {s1 with unavail_moves_wl := ys ++ s1.unavail_moves_wl, avail_moves_wl := []}) rfl ?_)
    exact Ok_ret (i2.avail (by simp))
  | some r =>
    obtain ⟨⟨x, y⟩, ⟨c1, c2⟩, ms⟩ := r
    simp only [← d1] at h2
    obtain ⟨hx, hy, hc1, hc2, hms⟩ := h2
    refine Ok_bind (Ok_eq (a := ())
      (s' := {s1 with unavail_moves_wl := ys ++ s1.unavail_moves_wl, avail_moves_wl := ms}) rfl ?_)
    have i3 := i2.avail (d := ms) ((Aux.EVERY_iff _ _).1 hms)
    refine Ok_bind ((ok_coalesce_real i3 hy hx hc1 hc2).mono ?_)
    rintro _ s4 ⟨i4, d4⟩
    refine Ok_bind ((ok_unspill i4 k).mono ?_)
    intro _ s5 i5
    have d5 : s5.dim = s1.dim := i5.2.2.1.symm.trans (i4.2.2.1.trans d4)
    refine Ok_bind ((ok_respill i5 k (x := x) (by rw [d5]; exact hx)).mono ?_)
    exact fun _ s6 i6 => Ok_ret i6
/- HOL4: ∀s. good_ra_state s ⇒ ∃s' b.
  do_coalesce k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_coalesce_success (k : Nat) : ∀ (s : ra_state),
    good_ra_state s → ∃ s' b,
      do_coalesce k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro s hg
  obtain ⟨b, s', e, h⟩ := ok_coalesce (Inv.rfl' hg) k
  exact ⟨s', b, e, h⟩
/- HOL4: ∀ls s b. EVERY (λv. v < LENGTH s.move_related) ls ⇒ ∃lss.
  st_ex_FOREACH ls (\x. update_move_related x b) s = (M_success (),s with move_related := lss) ∧
  LENGTH lss = LENGTH s.move_related -/
theorem st_ex_FOREACH_update_move_related : ∀ (ls : List Nat) (s : ra_state) (b : Prop),
    EVERY (fun v => v < LENGTH s.move_related) ls → ∃ lss,
      st_ex_FOREACH ls (fun x => update_move_related x b) s =
        (M_success (), {s with move_related := lss}) ∧ LENGTH lss = LENGTH s.move_related := by
  intro ls s b hb
  rw [Aux.EVERY_iff] at hb
  obtain ⟨⟨⟩, s', e, mv, rfl, h⟩ := Ok_FOREACH
    (fun s' => ∃ mv, s' = {s with move_related := mv} ∧ mv.length = s.move_related.length)
    (f := fun x => update_move_related x b) ls s (fun x hx s1 h1 => by
      obtain ⟨mv, rfl, h⟩ := h1
      exact Ok_update_move_related (Nat.lt_of_lt_of_eq (hb x hx) h.symm) ⟨_, rfl, (len_LUPDATE _ _ _).trans h⟩)
    ⟨s.move_related, rfl, rfl⟩
  exact ⟨mv, e, h⟩

theorem _root_.Aux.M12PartE.ok_reset {α : Type} {s : ra_state} (hg : good_ra_state s) {ls : List (α × Nat × Nat)}
    (hb : ∀ p, p ∈ ls → p.2.1 < s.dim ∧ p.2.2 < s.dim) :
    Ok (reset_move_related ls) s (fun _ s' => ∃ mv, s' = {s with move_related := mv} ∧
      mv.length = s.move_related.length) := by
  unfold reset_move_related
  refine Ok_bind (Ok_eq (m := get_dim) (a := s.dim) (s' := s) rfl ?_)
  obtain ⟨mv, e, h⟩ := st_ex_FOREACH_update_move_related (COUNT_LIST s.dim) s False
    ((Aux.EVERY_iff _ _).2 fun x hx => (good_len hg ((mem_COUNT_LIST _ _).1 hx)).2.2.2.2)
  refine Ok_bind (Ok_eq e ?_)
  refine Ok_FOREACH (fun s' => ∃ mv, s' = {s with move_related := mv} ∧ mv.length = s.move_related.length) ls _ ?_
    ⟨mv, rfl, h⟩
  rintro ⟨p, x, y⟩ hp s1 ⟨mv, rfl, h⟩
  obtain ⟨hx, hy⟩ := hb _ hp
  obtain ⟨_, lx2, _, _, lx5⟩ := good_len hg hx
  obtain ⟨_, ly2, _, _, ly5⟩ := good_len hg hy
  refine Ok_bind (Ok_is_Fixed lx2 fun b1 => Ok_bind (Ok_is_Fixed ly2 fun b2 => ?_))
  have h' := (len_LUPDATE (¬ b1) x mv).trans h
  refine Ok_bind (Ok_update_move_related (Nat.lt_of_lt_of_eq lx5 h.symm) ?_)
  exact Ok_update_move_related (Nat.lt_of_lt_of_eq ly5 h'.symm) ⟨_, rfl, (len_LUPDATE _ _ _).trans h'⟩
/- HOL4: ∀ls s.
  good_ra_state s ∧ EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim) ls ⇒ ∃mv.
  reset_move_related ls s = (M_success (), s with move_related:= mv) ∧ LENGTH mv = s.dim -/
theorem reset_move_related_success {α : Type} :
    ∀ (ls : List (α × Nat × Nat)) (s : ra_state),
      good_ra_state s ∧ EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) ls → ∃ mv,
        reset_move_related ls s = (M_success (), {s with move_related := mv}) ∧
        LENGTH mv = s.dim := by
  rintro ls s ⟨hg, hb⟩
  obtain ⟨⟨⟩, s', e, mv, rfl, h⟩ := ok_reset hg ((Aux.EVERY_iff _ _).1 hb)
  exact ⟨mv, e, h.trans hg.2.2.2.2.1⟩

theorem _root_.Aux.M12PartE.ok_filter_nc {s : ra_state} (hg : good_ra_state s) {ls : List Nat}
    (hb : ∀ v, v ∈ ls → v < s.dim) : Ok (st_ex_FILTER is_not_coalesced ls []) s
      (fun ts s' => s' = s ∧ ∀ v, v ∈ ts → v < s.dim) := by
  refine (Ok_FILTER (P := is_not_coalesced) (fun _ => True) s ls [] fun x hx =>
    Ok_is_not_coalesced (good_len hg (hb x hx)).2.2.2.1 fun _ => ⟨rfl, fun _ => trivial⟩).mono ?_
  rintro ts s' ⟨rfl, h⟩
  exact ⟨rfl, fun v hv => (h v hv).elim (fun h => absurd h List.not_mem_nil) fun h => hb v h.1⟩

theorem _root_.Aux.M12PartE.ok_part_mr {s : ra_state} (hg : good_ra_state s) {ls : List Nat}
    (hb : ∀ v, v ∈ ls → v < s.dim) : Ok (st_ex_PARTITION reg_alloc.move_related_sub ls [] []) s
      (fun r s' => s' = s ∧ (∀ v, v ∈ r.1 → v < s.dim) ∧ (∀ v, v ∈ r.2 → v < s.dim)) := by
  refine (Ok_PARTITION (P := reg_alloc.move_related_sub) s ls [] []
    (fun x hx => Ok_move_related_sub (good_len hg (hb x hx)).2.2.2.2 rfl)).mono ?_
  rintro r s' ⟨rfl, h1, h2⟩
  exact ⟨rfl, fun v hv => hb v ((h1 v hv).resolve_left List.not_mem_nil),
    fun v hv => hb v ((h2 v hv).resolve_left List.not_mem_nil)⟩

theorem _root_.Aux.M12PartE.ok_prefreeze {s0 s : ra_state} (h : Inv s0 s) (k : Nat) :
    Ok (do_prefreeze k) s (fun _ s' => Inv s0 s') := by
  obtain ⟨_, w2, w3, _, w5⟩ := good_wl h.1
  unfold do_prefreeze
  refine Ok_bind (Ok_eq (m := get_freeze_wl) (a := s.freeze_wl) (s' := s) rfl ?_)
  obtain ⟨fwl, s, e1, rfl, b1⟩ := ok_filter_nc h.1 w3
  refine Ok_bind (Ok_eq e1 ?_)
  refine Ok_bind (Ok_eq (m := get_spill_wl) (a := s.spill_wl) (s' := s) rfl ?_)
  obtain ⟨swl, s, e2, rfl, b2⟩ := ok_filter_nc h.1 w2
  refine Ok_bind (Ok_eq e2 ?_)
  refine Ok_bind (Ok_eq (m := set_spill_wl swl) (a := ()) (s' := {s with spill_wl := swl}) rfl ?_)
  have i1 := h.spill b2
  refine Ok_bind (Ok_eq (m := get_unavail_moves_wl) (a := s.unavail_moves_wl) (s' := {s with spill_wl := swl}) rfl ?_)
  refine Ok_bind ((Ok_FILTER (fun _ => True) {s with spill_wl := swl} s.unavail_moves_wl [] ?_).mono ?_)
  · rintro ⟨p, x, y⟩ hp
    obtain ⟨b, e, _⟩ := consistency_ok_success x y {s with spill_wl := swl} ⟨i1.1, w5 _ hp⟩
    exact Ok_eq e ⟨rfl, fun _ => trivial⟩
  rintro uam _ ⟨rfl, b3⟩
  have b3' : ∀ p, p ∈ uam → p.2.1 < s.dim ∧ p.2.2 < s.dim := fun p hp =>
    (b3 p hp).elim (fun h => absurd h List.not_mem_nil) fun h => w5 p h.1
  refine Ok_bind ((ok_reset i1.1 b3').mono ?_)
  rintro _ _ ⟨mv, rfl, hmv⟩
  have i2 := (i1.mr hmv).unavail (d := uam) b3'
  refine Ok_bind (Ok_eq (a := ()) (s' := {s with spill_wl := swl, move_related := mv, unavail_moves_wl := uam}) rfl ?_)
  refine Ok_bind ((ok_part_mr i2.1 (ls := fwl) b1).mono ?_)
  rintro ⟨lf, ls⟩ _ ⟨rfl, b4, b5⟩
  have i3 := i2.simp (d := ls ++ s.simp_wl) fun v hv => (List.mem_append.1 hv).elim (b5 v) ((good_wl h.1).1 v)
  refine Ok_bind (Ok_eq (m := add_simp_wl ls) (a := ()) rfl ?_)
  refine Ok_bind (Ok_eq (m := set_freeze_wl lf) (a := ()) rfl ?_)
  exact ok_simplify (i3.freeze b4) k
/- HOL4: ∀s. good_ra_state s ⇒ ∃s' b.
  do_prefreeze k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_prefreeze_success (k : Nat) : ∀ (s : ra_state),
    good_ra_state s → ∃ s' b,
      do_prefreeze k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro s hg
  obtain ⟨b, s', e, h⟩ := ok_prefreeze (Inv.rfl' hg) k
  exact ⟨s', b, e, h⟩

/-- Removing one node from the graph, the common part of `do_freeze` and `do_spill`. -/
theorem _root_.Aux.M12PartE.ok_remove {s0 s : ra_state} (h : Inv s0 s) {x : Nat} (hx : x < s.dim) :
    Ok (st_ex_bind (dec_degree x) fun _ => push_stack x) s (fun _ s' => Inv s0 s' ∧ s'.dim = s.dim) := by
  refine Ok_bind ((ok_dec1 h x).mono ?_)
  rintro _ _ ⟨i1, d, rfl, _⟩
  refine (ok_push i1 hx).mono ?_
  rintro _ _ ⟨i2, _, _, _, rfl, _⟩
  exact ⟨i2, rfl⟩

theorem _root_.Aux.M12PartE.ok_freeze {s0 s : ra_state} (h : Inv s0 s) (k : Nat) :
    Ok (do_freeze k) s (fun _ s' => Inv s0 s') := by
  obtain ⟨_, _, w3, _⟩ := good_wl h.1
  unfold do_freeze
  refine Ok_bind (Ok_eq (m := get_freeze_wl) (a := s.freeze_wl) (s' := s) rfl ?_)
  generalize s.freeze_wl = fl at w3 ⊢
  cases fl with
  | nil => exact Ok_ret h
  | cons x xs =>
    refine Ok_bind ((ok_dec1 h x).mono ?_)
    rintro _ _ ⟨i1, d, rfl, _⟩
    refine Ok_bind ((ok_push i1 (w3 x (by simp))).mono ?_)
    rintro _ _ ⟨i2, d2, mr, st, rfl, _⟩
    refine Ok_bind (Ok_eq (a := ()) (s' := {s with degrees := d2, move_related := mr, stack := st, freeze_wl := xs}) rfl ?_)
    refine Ok_bind ((ok_unspill (i2.freeze (d := xs) fun v hv => w3 v (by simp [hv])) k).mono ?_)
    exact fun _ _ i3 => Ok_ret i3
/- HOL4: ∀s. good_ra_state s ⇒ ∃s' b.
  do_freeze k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_freeze_success (k : Nat) : ∀ (s : ra_state),
    good_ra_state s → ∃ s' b,
      do_freeze k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro s hg
  obtain ⟨b, s', e, h⟩ := ok_freeze (Inv.rfl' hg) k
  exact ⟨s', b, e, h⟩
/- HOL4: ∀ls s k v acc.
  good_ra_state s ∧ EVERY (λv. v < s.dim) acc ∧ k < s.dim ⇒ ∃x y.
  st_ex_list_MIN_cost scost ls (s.dim) k v acc s = (M_success (x,y),s) ∧
  x < s.dim ∧ EVERY (λv. v < s.dim) y -/
theorem st_ex_list_MIN_cost_success (scost : spt Nat) :
    ∀ (ls : List Nat) (s : ra_state) (k v : Nat) (acc : List Nat),
      good_ra_state s ∧ EVERY (fun v => v < s.dim) acc ∧ k < s.dim → ∃ x y,
        st_ex_list_MIN_cost scost ls s.dim k v acc s = (M_success (x, y), s) ∧
        x < s.dim ∧ EVERY (fun v => v < s.dim) y := by
  intro ls
  induction ls with
  | nil => rintro s k v acc ⟨hg, ha, hk⟩; exact ⟨k, acc, rfl, hk, ha⟩
  | cons x xs ih =>
    rintro s k v acc ⟨hg, ha, hk⟩
    have rc : ∀ k v acc, EVERY (fun v => v < s.dim) acc → k < s.dim →
        Ok (st_ex_list_MIN_cost scost xs s.dim k v acc) s
          (fun p s' => s' = s ∧ p.1 < s.dim ∧ EVERY (fun v => v < s.dim) p.2) := by
      intro k v acc ha hk
      obtain ⟨a, b, e, h⟩ := ih s k v acc ⟨hg, ha, hk⟩
      exact Ok_eq e ⟨rfl, h⟩
    have key : Ok (st_ex_list_MIN_cost scost (x :: xs) s.dim k v acc) s
        (fun p s' => s' = s ∧ p.1 < s.dim ∧ EVERY (fun v => v < s.dim) p.2) := by
      refine Ok_ite (fun hx => Ok_bind (Ok_degrees_sub (good_len hg hx).2.2.1 ?_)) (fun _ => rc _ _ _ ha hk)
      exact Ok_ite (fun _ => rc _ _ _ ⟨hk, ha⟩ hx) (fun _ => rc _ _ _ ⟨hx, ha⟩ hk)
    obtain ⟨⟨a, b⟩, _, e, rfl, h⟩ := key
    exact ⟨a, b, e, h⟩
/- HOL4: ∀ls s k v acc.
  good_ra_state s ∧ EVERY (λv. v < s.dim) acc ∧ k < s.dim ⇒ ∃x y.
  st_ex_list_MAX_deg ls (s.dim) k v acc s = (M_success (x,y),s) ∧
  x < s.dim ∧ EVERY (λv. v < s.dim) y -/
theorem st_ex_list_MAX_deg_success :
    ∀ (ls : List Nat) (s : ra_state) (k v : Nat) (acc : List Nat),
      good_ra_state s ∧ EVERY (fun v => v < s.dim) acc ∧ k < s.dim → ∃ x y,
        st_ex_list_MAX_deg ls s.dim k v acc s = (M_success (x, y), s) ∧
        x < s.dim ∧ EVERY (fun v => v < s.dim) y := by
  intro ls
  induction ls with
  | nil => rintro s k v acc ⟨hg, ha, hk⟩; exact ⟨k, acc, rfl, hk, ha⟩
  | cons x xs ih =>
    rintro s k v acc ⟨hg, ha, hk⟩
    have rc : ∀ k v acc, EVERY (fun v => v < s.dim) acc → k < s.dim →
        Ok (st_ex_list_MAX_deg xs s.dim k v acc) s
          (fun p s' => s' = s ∧ p.1 < s.dim ∧ EVERY (fun v => v < s.dim) p.2) := by
      intro k v acc ha hk
      obtain ⟨a, b, e, h⟩ := ih s k v acc ⟨hg, ha, hk⟩
      exact Ok_eq e ⟨rfl, h⟩
    have key : Ok (st_ex_list_MAX_deg (x :: xs) s.dim k v acc) s
        (fun p s' => s' = s ∧ p.1 < s.dim ∧ EVERY (fun v => v < s.dim) p.2) := by
      refine Ok_ite (fun hx => Ok_bind (Ok_degrees_sub (good_len hg hx).2.2.1 ?_)) (fun _ => rc _ _ _ ha hk)
      exact Ok_ite (fun _ => rc _ _ _ ⟨hk, ha⟩ hx) (fun _ => rc _ _ _ ⟨hx, ha⟩ hk)
    obtain ⟨⟨a, b⟩, _, e, rfl, h⟩ := key
    exact ⟨a, b, e, h⟩

theorem _root_.Aux.M12PartE.ok_spill {s0 s : ra_state} (h : Inv s0 s) (scost : Option (spt Nat)) (k : Nat) :
    Ok (do_spill scost k) s (fun _ s' => Inv s0 s') := by
  obtain ⟨_, w2, _⟩ := good_wl h.1
  unfold do_spill
  refine Ok_bind (Ok_eq (m := get_spill_wl) (a := s.spill_wl) (s' := s) rfl ?_)
  refine Ok_bind (Ok_eq (m := get_dim) (a := s.dim) (s' := s) rfl ?_)
  generalize s.spill_wl = fl at w2 ⊢
  cases fl with
  | nil => exact Ok_ret h
  | cons x xs =>
    have hx : x < s.dim := w2 x (by simp)
    refine Ok_bind (Ok_degrees_sub (good_len h.1 hx).2.2.1 ?_)
    have tail : ∀ y ys, y < s.dim → EVERY (fun v => v < s.dim) ys →
        Ok (st_ex_bind (dec_degree y) fun _ => st_ex_bind (push_stack y) fun _ =>
          st_ex_bind (set_spill_wl ys) fun _ => st_ex_bind (unspill k) fun _ => st_ex_return True) s
          (fun _ s' => Inv s0 s') := by
      intro y ys hy hys
      refine Ok_bind ((ok_dec1 h y).mono ?_)
      rintro _ _ ⟨i1, d, rfl, _⟩
      refine Ok_bind ((ok_push i1 hy).mono ?_)
      rintro _ _ ⟨i2, d2, mr, st, rfl, _⟩
      refine Ok_bind (Ok_eq (a := ()) (s' := {s with degrees := d2, move_related := mr, stack := st, spill_wl := ys}) rfl ?_)
      refine Ok_bind ((ok_unspill (i2.spill (d := ys) ((Aux.EVERY_iff _ _).1 hys)) k).mono ?_)
      exact fun _ _ i3 => Ok_ret i3
    cases scost with
    | none =>
      obtain ⟨y, ys, e, hy, hys⟩ := st_ex_list_MAX_deg_success xs s x (EL x s.degrees) [] ⟨h.1, trivial, hx⟩
      exact Ok_bind (Ok_eq e (tail y ys hy hys))
    | some sc =>
      obtain ⟨y, ys, e, hy, hys⟩ := st_ex_list_MIN_cost_success sc xs s x
        (safe_div (misc.lookup_any x sc 0) (EL x s.degrees)) [] ⟨h.1, trivial, hx⟩
      exact Ok_bind (Ok_eq e (tail y ys hy hys))
/- HOL4: ∀s. good_ra_state s ⇒ ∃s' b.
  do_spill scost k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_spill_success (scost : Option (spt Nat)) (k : Nat) : ∀ (s : ra_state),
    good_ra_state s → ∃ s' b,
      do_spill scost k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro s hg
  obtain ⟨b, s', e, h⟩ := ok_spill (Inv.rfl' hg) scost k
  exact ⟨s', b, e, h⟩

theorem _root_.Aux.M12PartE.ok_step {s0 s : ra_state} (h : Inv s0 s) (scost : Option (spt Nat)) (k : Nat) :
    Ok (do_step scost k) s (fun _ s' => Inv s0 s') := by
  refine Ok_bind ((ok_simplify h k).mono fun _ _ i => ?_)
  refine Ok_ite (fun _ => Ok_ret i) (fun _ => ?_)
  refine Ok_bind ((ok_coalesce i k).mono fun _ _ i => ?_)
  refine Ok_ite (fun _ => Ok_ret i) (fun _ => ?_)
  refine Ok_bind ((ok_prefreeze i k).mono fun _ _ i => ?_)
  refine Ok_ite (fun _ => Ok_ret i) (fun _ => ?_)
  refine Ok_bind ((ok_freeze i k).mono fun _ _ i => ?_)
  exact Ok_ite (fun _ => Ok_ret i) (fun _ => ok_spill i scost k)

theorem _root_.Aux.M12PartE.ok_rpt (scost : Option (spt Nat)) (k : Nat) {s0 : ra_state} : ∀ (n : Nat) (s : ra_state),
    Inv s0 s → Ok (rpt_do_step scost k n) s (fun _ s' => Inv s0 s')
  | 0, _, h => Ok_ret h
  | n + 1, _, h => Ok_bind ((ok_step h scost k).mono fun _ _ i =>
      Ok_ite (fun _ => ok_rpt scost k n _ i) (fun _ => Ok_ret i))
/- HOL4: ∀scost k s. good_ra_state s ⇒ ∃b s'.
  do_step scost k s = (M_success b,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem do_step_success : ∀ (scost : Option (spt Nat)) (k : Nat) (s : ra_state),
    good_ra_state s → ∃ b s',
      do_step scost k s = (M_success b, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro scost k s hg
  exact ok_step (Inv.rfl' hg) scost k
/- HOL4: ∀n s k sc. good_ra_state s ⇒ ∃s'.
  rpt_do_step scost k n s = (M_success (),s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag -/
theorem rpt_do_step_success {α : Type} (scost : Option (spt Nat)) :
    ∀ (n : Nat) (s : ra_state) (k : Nat) (_sc : α),
      good_ra_state s → ∃ s',
        rpt_do_step scost k n s = (M_success (), s') ∧ good_ra_state s' ∧
        is_subgraph s.adj_ls s'.adj_ls ∧ s.dim = s'.dim ∧ s.node_tag = s'.node_tag := by
  intro n s k _ hg
  exact Ok_unit (ok_rpt scost k n s (Inv.rfl' hg))
/- HOL4: ∀x y s. good_ra_state s ⇒ ∃b.
  full_consistency_ok k x y s = (M_success b,s) ∧ (b ⇒ x < s.dim ∧ y < s.dim) -/
theorem full_consistency_ok_success (k : Nat) : ∀ (x y : Nat) (s : ra_state),
    good_ra_state s → ∃ b,
      full_consistency_ok k x y s = (M_success b, s) ∧ (b → x < s.dim ∧ y < s.dim) := by
  intro x y s hg
  apply Ok_st
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, False.elim⟩) (fun _ => ?_)
  refine Ok_bind (Ok_eq (a := s.dim) (s' := s) rfl ?_)
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, False.elim⟩) (fun hn => ?_)
  have hx : x < s.dim := by omega
  have hy : y < s.dim := by omega
  have lx := (good_len hg hx).2.1
  have ly := (good_len hg hy).2.1
  refine Ok_bind (Ok_adj_ls_sub (good_len hg hy).1 ?_)
  refine Ok_ite (fun _ => Ok_ret ⟨rfl, False.elim⟩) (fun _ => ?_)
  refine Ok_bind (Ok_is_Fixed_k lx fun _ => Ok_bind (Ok_is_Fixed_k ly fun _ => ?_))
  exact Ok_bind (Ok_is_Atemp lx fun _ => Ok_bind (Ok_is_Atemp ly fun _ => Ok_ret ⟨rfl, fun _ => ⟨hx, hy⟩⟩))
/- HOL4: ∀ls acc s. good_ra_state s ⇒
  ?ts. st_ex_FILTER (λ(_,x,y). full_consistency_ok k x y) ls acc s = (M_success ts,s) ∧
  EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim ∨ MEM (p,(x,y)) acc) ts -/
theorem st_ex_FILTER_full_consistency_ok {α : Type} (k : Nat) :
    ∀ (ls acc : List (α × Nat × Nat)) (s : ra_state),
      good_ra_state s → ∃ ts,
        st_ex_FILTER (fun p => full_consistency_ok k p.2.1 p.2.2) ls acc s = (M_success ts, s) ∧
        EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim ∨ MEM p acc) ts := by
  intro ls acc s hg
  obtain ⟨ts, _, e, rfl, h⟩ := Ok_FILTER (P := fun p : α × Nat × Nat => full_consistency_ok k p.2.1 p.2.2)
    (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) s ls acc (fun p _ => by
      obtain ⟨b, e, h⟩ := full_consistency_ok_success k p.2.1 p.2.2 s hg
      exact Ok_eq e ⟨rfl, h⟩)
  exact ⟨ts, e, (Aux.EVERY_iff _ _).2 fun x hx => (h x hx).elim Or.inr fun h => Or.inl h.2⟩

theorem _root_.Aux.M12PartE.ok_init {s0 s : ra_state} (h : Inv s0 s) {moves : List (Nat × Nat × Nat)} (k : Nat)
    (hm : ∀ p, p ∈ moves → p.2.1 < s.dim ∧ p.2.2 < s.dim) :
    Ok (init_alloc1_heu moves s.dim k) s (fun _ s' => Inv s0 s') := by
  have cl : ∀ x, x ∈ COUNT_LIST s.dim → x < s.dim := fun x hx => (mem_COUNT_LIST _ _).1 hx
  refine Ok_bind ((Ok_FILTER (P := is_Atemp) (fun _ => True) s (COUNT_LIST s.dim) [] fun x hx =>
    Ok_is_Atemp (good_len h.1 (cl x hx)).2.1 fun _ => ⟨rfl, fun _ => trivial⟩).mono ?_)
  rintro allocs s1 ⟨rfl, ha⟩
  have ha' : ∀ v, v ∈ allocs → v < s1.dim := fun v hv =>
    (ha v hv).elim (fun h => absurd h List.not_mem_nil) fun h => cl v h.1
  generalize hd : s1.dim = d at cl ha' hm ⊢
  refine Ok_bind ((Ok_FOREACH (fun s' => Inv s0 s' ∧ s'.dim = d) (COUNT_LIST d) s1 ?_ ⟨h, hd⟩).mono ?_)
  · rintro i hi s2 ⟨i2, d2⟩
    have hi' : i < s2.dim := by rw [d2]; exact cl i hi
    obtain ⟨l1, _, l3, _⟩ := good_len i2.1 hi'
    refine Ok_bind (Ok_adj_ls_sub l1 ?_)
    refine Ok_bind ((ok_filter_cv i2.1 k fun v hv => good_adj_lt i2.1 hi' hv).mono ?_)
    rintro fills _ ⟨rfl, _⟩
    exact Ok_update_degrees l3 ⟨i2.deg (len_LUPDATE _ _ _), d2⟩
  rintro _ s2 ⟨i2, d2⟩
  refine Ok_bind ((Ok_FOREACH (f := do_upd_coalesce) (fun s' => Inv s0 s' ∧ s'.dim = d) (COUNT_LIST d) s2 ?_ ⟨i2, d2⟩).mono ?_)
  · rintro i hi s3 ⟨i3, d3⟩
    have hi' : i < s3.dim := by rw [d3]; exact cl i hi
    exact Ok_update_coalesced (good_len i3.1 hi').2.2.2.1
      ⟨i3.coal (len_LUPDATE _ _ _) (EVERY_LUPDATE _ i3.1.2.2.2.2.2.1 (by rw [Nat.zero_add]; exact hi')), d3⟩
  rintro _ s3 ⟨i3, d3⟩
  have i4 := i3.avail (d := sort_moves moves) fun p hp => by
    rw [d3]; exact hm p ((mllist.sort_MEM _ _ _).1 hp)
  refine Ok_bind (Ok_eq (a := ()) (s' := {s3 with avail_moves_wl := sort_moves moves}) rfl ?_)
  refine Ok_bind ((ok_reset i4.1 (ls := moves) (by show ∀ p, p ∈ moves → p.2.1 < s3.dim ∧ p.2.2 < s3.dim; rw [d3]; exact hm)).mono ?_)
  rintro _ s5 ⟨mv, f5, hmv⟩
  have i5 := i4.mr hmv
  rw [← f5] at i5
  have d5 : s5.dim = d := by rw [f5]; exact d3
  clear f5 hmv i4
  obtain ⟨ltk, gtk, e6, h6, h7⟩ := st_ex_PARTITION_split_degree allocs k [] [] s5 i5.1
  rw [d5] at e6
  rw [Aux.EVERY_iff] at h6 h7
  refine Ok_bind (Ok_eq e6 ?_)
  have b6 : ∀ v, v ∈ ltk → v < s5.dim := fun v hv => by
    rw [d5]; exact ha' v ((h6 v hv).resolve_left List.not_mem_nil)
  have b7 : ∀ v, v ∈ gtk → v < s5.dim := fun v hv => by
    rw [d5]; exact ha' v ((h7 v hv).resolve_left List.not_mem_nil)
  refine Ok_bind ((ok_part_mr i5.1 b6).mono ?_)
  rintro ⟨lf, ls⟩ s5 ⟨rfl, b8, b9⟩
  refine Ok_bind (Ok_eq (a := ()) (s' := {s5 with spill_wl := gtk}) rfl ?_)
  refine Ok_bind (Ok_eq (a := ()) (s' := {s5 with spill_wl := gtk, simp_wl := ls}) rfl ?_)
  refine Ok_bind (Ok_eq (a := ()) (s' := {s5 with spill_wl := gtk, simp_wl := ls, freeze_wl := lf}) rfl ?_)
  exact Ok_ret (((i5.spill b7).simp (d := ls) b9).freeze (d := lf) b8)
/- HOL4: good_ra_state s ∧ EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) moves ⇒ ∃ls s'.
  do_alloc1 moves scost k s = (M_success ls,s') ∧ good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧ s'.dim = s.dim ∧ s'.node_tag = s.node_tag -/
theorem do_alloc1_success (s : ra_state) (moves : List (Nat × Nat × Nat))
    (scost : Option (spt Nat)) (k : Nat) :
    good_ra_state s ∧ EVERY (fun p => p.2.1 < s.dim ∧ p.2.2 < s.dim) moves → ∃ ls s',
      do_alloc1 moves scost k s = (M_success ls, s') ∧ good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧ s'.dim = s.dim ∧ s'.node_tag = s.node_tag := by
  rintro ⟨hg, hm⟩
  have key : Ok (do_alloc1 moves scost k) s (fun _ s' => Inv s s') := by
    unfold do_alloc1
    refine Ok_bind (Ok_eq (m := get_dim) (a := s.dim) (s' := s) rfl ?_)
    refine Ok_bind ((ok_init (Inv.rfl' hg) k ((Aux.EVERY_iff _ _).1 hm)).mono fun l s1 i1 => ?_)
    refine Ok_bind ((ok_rpt scost k l s1 i1).mono fun _ s2 i2 => ?_)
    exact Ok_eq (a := s2.stack) (s' := s2) rfl i2
  obtain ⟨ls, s', e, h1, h2, h3, h4⟩ := key
  exact ⟨ls, s', e, h1, h2, h3.symm, h4.symm⟩
/- HOL4: no_clash adjls node_tag ∧ LENGTH adjls = LENGTH node_tag ∧
  EVERY (λn. n ≠ Stemp ∧ n ≠ Atemp) node_tag ⇒
  colouring_satisfactory (λf. if f < LENGTH node_tag then extract_tag (EL f node_tag) else 0) adjls -/
theorem no_clash_colouring_satisfactory (adjls : List (List Nat)) (node_tag : List tag) :
    no_clash adjls node_tag ∧ LENGTH adjls = LENGTH node_tag ∧
    EVERY (fun n => n ≠ Stemp ∧ n ≠ Atemp) node_tag →
      colouring_satisfactory (fun f => if f < LENGTH node_tag then extract_tag (EL f node_tag) else 0) adjls := by
  rintro ⟨hc, hl, hE⟩ x hx y ⟨hy, hm⟩ heq
  rw [no_clash_iff] at hc
  rw [EVERY_EL] at hE
  have hx' : x < LENGTH node_tag := Nat.lt_of_lt_of_eq hx hl
  have hy' : y < LENGTH node_tag := Nat.lt_of_lt_of_eq hy hl
  have nt : ∀ z, z < LENGTH node_tag → ∃ n, EL z node_tag = Fixed n := by
    intro z hz
    have := hE z hz
    cases h : EL z node_tag with
    | Fixed n => exact ⟨n, rfl⟩
    | Atemp => exact absurd h this.2
    | Stemp => exact absurd h this.1
  obtain ⟨a, ha⟩ := nt x hx'
  obtain ⟨b, hb⟩ := nt y hy'
  simp only [if_pos hx', if_pos hy', ha, hb, extract_tag] at heq
  exact hc x y ⟨hx, hy, hm⟩ a b ha hb heq
/- HOL4: ∀ls f g t ft. (∀x. MEM x ls ⇒ f x = g x) ⇒
  check_partial_col f ls t ft = check_partial_col g ls t ft -/
theorem check_partial_col_same_dom (ls : List Nat) (f g : Nat → Nat) (t ft : num_set) :
    (∀ x, MEM x ls → f x = g x) →
      check_partial_col f ls t ft = check_partial_col g ls t ft := by
  induction ls generalizing t ft with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx := h x List.mem_cons_self
    have hs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [check_partial_col, hx, ih _ _ hs]

theorem _root_.Aux.M12PartE.check_col_same {f g : Nat → Nat} {t : num_set} (h : ∀ x, sptree.domain t x → f x = g x) :
    check_col f t = check_col g t := by
  have e : MAP (fun p : Nat × Unit => f p.1) (sptree.toAList t) = MAP (fun p => g p.1) (sptree.toAList t) :=
    List.map_congr_left fun p hp => h p.1 ((mem_keys _ _).1 (List.mem_map_of_mem hp))
  simp only [check_col, e]
/- HOL4: ∀ct f g live flive.
  (∀x. in_clash_tree ct x ∨ x ∈ domain live ⇒ f x = g x) ⇒
  check_clash_tree f ct live flive = check_clash_tree g ct live flive -/
theorem check_clash_tree_same_dom (ct : clash_tree) (f g : Nat → Nat) (live flive : num_set) :
    (∀ x, in_clash_tree ct x ∨ x ∈ sptree.domain live → f x = g x) →
      check_clash_tree f ct live flive = check_clash_tree g ct live flive := by
  induction ct generalizing live flive with
  | Delta w r =>
    intro h
    have e1 : MAP f w = MAP g w := List.map_congr_left fun x hx => h x (Or.inl (Or.inl hx))
    simp only [check_clash_tree]
    rw [check_partial_col_same_dom w f g live flive fun x hx => h x (Or.inl (Or.inl hx)), e1,
      check_partial_col_same_dom r f g _ _ fun x hx => h x (Or.inl (Or.inr hx))]
  | Set t => intro h; exact check_col_same fun x hx => h x (Or.inl hx)
  | Branch o t1 t2 ih1 ih2 =>
    intro h
    simp only [check_clash_tree]
    rw [ih1 live flive fun x hx => h x (hx.imp Or.inl id),
      ih2 live flive fun x hx => h x (hx.imp (fun h => Or.inr (Or.inl h)) id)]
    cases c1 : check_clash_tree g t1 live flive with
    | none => rfl
    | some p1 =>
      obtain ⟨a1, b1⟩ := p1
      cases c2 : check_clash_tree g t2 live flive with
      | none => rfl
      | some p2 =>
        obtain ⟨a2, b2⟩ := p2
        cases o with
        | none =>
          refine check_partial_col_same_dom _ f g _ _ fun x hx => ?_
          have hx := (mem_keys _ _).1 hx
          rw [domain_difference] at hx
          rcases check_clash_tree_domain _ _ _ _ _ _ c2 x hx.1 with hx | hx
          · exact h x (Or.inr hx)
          · exact h x (Or.inl (Or.inr (Or.inl hx)))
        | some t => exact check_col_same fun x hx => h x (Or.inl (Or.inr (Or.inr hx)))
  | Seq t1 t2 ih1 ih2 =>
    intro h
    simp only [check_clash_tree]
    rw [ih2 live flive fun x hx => h x (hx.imp Or.inr id)]
    cases c2 : check_clash_tree g t2 live flive with
    | none => rfl
    | some p2 =>
      obtain ⟨a2, b2⟩ := p2
      refine ih1 a2 b2 fun x hx => ?_
      rcases hx with hx | hx
      · exact h x (Or.inl (Or.inl hx))
      · rcases check_clash_tree_domain _ _ _ _ _ _ c2 x hx with hx | hx
        · exact h x (Or.inr hx)
        · exact h x (Or.inl (Or.inr hx))
/- HOL4: a ≠ NONE ⇔ a = SOME () -/
theorem opt_split (a : Option Unit) : a ≠ none ↔ a = some () := by
  cases a <;> simp
/- HOL4: ∀x. INJ g UNIV UNIV ∧ domain gt = IMAGE g (domain ft) ⇒
  lookup (g x) gt = lookup x ft -/
theorem INJ_IMG_lookup (x : Nat) (g : Nat → Nat) (gt ft : num_set) :
    HOL.INJ g HOL.UNIV HOL.UNIV ∧ sptree.domain gt = HOL.IMAGE g (sptree.domain ft) →
      sptree.lookup (g x) gt = sptree.lookup x ft := by
  rintro ⟨⟨_, hi⟩, hd⟩
  refine num_set_ext gt ft (g x) x ?_
  rw [hd]
  constructor
  · rintro ⟨y, e, hy⟩
    have := hi x y trivial trivial e
    rw [this]; exact hy
  · intro h; exact ⟨x, rfl, h⟩
/- HOL4: ∀ls t ft gt.
  INJ g UNIV UNIV ∧ domain gt = IMAGE g (domain ft) ⇒
  case check_partial_col f ls t ft of
    NONE => check_partial_col (g ∘ f) ls t gt = NONE
  | SOME (tt,ftt) => ∃gtt. check_partial_col (g ∘ f) ls t gt = SOME (tt,gtt) ∧
    domain gtt = IMAGE g (domain ftt) -/
theorem check_partial_col_INJ (ls : List Nat) (f g : Nat → Nat) (t ft gt : num_set) :
    HOL.INJ g HOL.UNIV HOL.UNIV ∧ sptree.domain gt = HOL.IMAGE g (sptree.domain ft) →
      match check_partial_col f ls t ft with
      | none => check_partial_col (g ∘ f) ls t gt = none
      | some (tt, ftt) => ∃ gtt,
          check_partial_col (g ∘ f) ls t gt = some (tt, gtt) ∧
          sptree.domain gtt = HOL.IMAGE g (sptree.domain ftt) := by
  induction ls generalizing t ft gt with
  | nil => rintro ⟨hi, hd⟩; exact ⟨gt, rfl, hd⟩
  | cons x xs ih =>
    rintro ⟨hi, hd⟩
    have hl : sptree.lookup ((g ∘ f) x) gt = sptree.lookup (f x) ft := INJ_IMG_lookup (f x) g gt ft ⟨hi, hd⟩
    cases h1 : sptree.lookup x t with
    | some v =>
      have a : check_partial_col f (x :: xs) t ft = check_partial_col f xs t ft := by
        simp only [check_partial_col, h1]
      have b : check_partial_col (g ∘ f) (x :: xs) t gt = check_partial_col (g ∘ f) xs t gt := by
        simp only [check_partial_col, h1]
      rw [a, b]; exact ih t ft gt ⟨hi, hd⟩
    | none =>
      cases h2 : sptree.lookup (f x) ft with
      | some v =>
        rw [h2] at hl
        have a : check_partial_col f (x :: xs) t ft = none := by
          simp only [check_partial_col, h1, h2]
        rw [a]
        show check_partial_col (g ∘ f) (x :: xs) t gt = none
        simp only [check_partial_col, h1, hl]
      | none =>
        rw [h2] at hl
        have a : check_partial_col f (x :: xs) t ft =
            check_partial_col f xs (sptree.insert x () t) (sptree.insert (f x) () ft) := by
          simp only [check_partial_col, h1, h2]
        have b : check_partial_col (g ∘ f) (x :: xs) t gt =
            check_partial_col (g ∘ f) xs (sptree.insert x () t) (sptree.insert ((g ∘ f) x) () gt) := by
          simp only [check_partial_col, h1, hl]
        rw [a, b]
        refine ih _ _ _ ⟨hi, ?_⟩
        apply Aux.set_ext; intro y
        rw [dom_insert, hd]
        constructor
        · rintro (rfl | ⟨z, rfl, hz⟩)
          · exact ⟨f x, rfl, (dom_insert _ _ _ _).2 (Or.inl rfl)⟩
          · exact ⟨z, rfl, (dom_insert _ _ _ _).2 (Or.inr hz)⟩
        · rintro ⟨z, rfl, hz⟩
          rcases (dom_insert _ _ _ _).1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr ⟨z, rfl, hz⟩
/- HOL4: INJ g UNIV UNIV ⇒
  case check_col f s of
    NONE => check_col (g ∘ f) s = NONE
  | SOME (t,ft) => ∃gt. check_col (g ∘ f) s = SOME (t,gt) ∧
    domain gt = IMAGE g (domain ft) -/
theorem check_col_INJ {α : Type} (s : spt α) (f g : Nat → Nat) :
    HOL.INJ g HOL.UNIV HOL.UNIV →
      match check_col f s with
      | none => check_col (g ∘ f) s = none
      | some (t, ft) => ∃ gt,
          check_col (g ∘ f) s = some (t, gt) ∧
          sptree.domain gt = HOL.IMAGE g (sptree.domain ft) := by
  rintro ⟨_, hi⟩
  have hn : MAP (fun p : Nat × α => (g ∘ f) p.1) (sptree.toAList s) =
      (MAP (fun p : Nat × α => f p.1) (sptree.toAList s)).map g := by simp [Function.comp_def]
  by_cases h : ALL_DISTINCT (MAP (fun p : Nat × α => f p.1) (sptree.toAList s))
  · have h' : ALL_DISTINCT (MAP (fun p : Nat × α => (g ∘ f) p.1) (sptree.toAList s)) := by
      rw [hn, Aux.ALL_DISTINCT_iff]
      rw [Aux.ALL_DISTINCT_iff] at h
      exact nodup_map_on h fun x y _ _ e => hi x y trivial trivial e
    have a : check_col f s = some (s, sptree.fromAList (MAP (fun x => (x, ()))
        (MAP (fun p : Nat × α => f p.1) (sptree.toAList s)))) := if_pos h
    have b : check_col (g ∘ f) s = some (s, sptree.fromAList (MAP (fun x => (x, ()))
        (MAP (fun p : Nat × α => (g ∘ f) p.1) (sptree.toAList s)))) := if_pos h'
    rw [a]
    refine ⟨_, b, ?_⟩
    apply Aux.set_ext; intro y
    rw [dom_fromAList_unit, hn, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, (dom_fromAList_unit _ _).2 hx⟩
    · rintro ⟨x, rfl, hx⟩; exact ⟨x, (dom_fromAList_unit _ _).1 hx, rfl⟩
  · have h' : ¬ ALL_DISTINCT (MAP (fun p : Nat × α => (g ∘ f) p.1) (sptree.toAList s)) := by
      intro h'
      apply h
      rw [hn, Aux.ALL_DISTINCT_iff] at h'
      rw [Aux.ALL_DISTINCT_iff]
      unfold List.Nodup at h' ⊢
      rw [List.pairwise_map] at h'
      exact h'.imp fun hab e => hab (congrArg g e)
    have a : check_col f s = none := if_neg h
    have b : check_col (g ∘ f) s = none := if_neg h'
    rw [a]; exact b
/- HOL4: ∀ct f g live flive glive.
  INJ g UNIV UNIV ∧ domain glive = IMAGE g (domain flive) ⇒
  case check_clash_tree f ct live flive of NONE => check_clash_tree (g ∘ f) ct live glive = NONE
  | SOME (liveout,fliveout) => ∃gliveout.
    check_clash_tree (g ∘ f) ct live glive = SOME (liveout,gliveout) ∧
    domain gliveout = IMAGE g (domain fliveout) -/
theorem check_clash_tree_INJ (ct : clash_tree) (f g : Nat → Nat)
    (live flive glive : num_set) :
    HOL.INJ g HOL.UNIV HOL.UNIV ∧
    sptree.domain glive = HOL.IMAGE g (sptree.domain flive) →
      match check_clash_tree f ct live flive with
      | none => check_clash_tree (g ∘ f) ct live glive = none
      | some (liveout, fliveout) => ∃ gliveout,
          check_clash_tree (g ∘ f) ct live glive = some (liveout, gliveout) ∧
          sptree.domain gliveout = HOL.IMAGE g (sptree.domain fliveout) := by
  induction ct generalizing live flive glive with
  | Delta w r =>
    rintro ⟨hi, hd⟩
    have p1 := check_partial_col_INJ w f g live flive glive ⟨hi, hd⟩
    cases h1 : check_partial_col f w live flive with
    | none =>
      rw [h1] at p1
      have p1 : check_partial_col (g ∘ f) w live glive = none := p1
      have a : check_clash_tree f (Delta w r) live flive = none := by simp only [check_clash_tree, h1]
      rw [a]
      show check_clash_tree (g ∘ f) (Delta w r) live glive = none
      simp only [check_clash_tree, p1]
    | some v =>
      obtain ⟨t1, ft1⟩ := v
      rw [h1] at p1
      obtain ⟨gtt, p1, _⟩ := p1
      have a : check_clash_tree f (Delta w r) live flive =
          check_partial_col f r (numset_list_delete w live) (numset_list_delete (MAP f w) flive) := by
        simp only [check_clash_tree, h1]
      have b : check_clash_tree (g ∘ f) (Delta w r) live glive =
          check_partial_col (g ∘ f) r (numset_list_delete w live) (numset_list_delete (MAP (g ∘ f) w) glive) := by
        simp only [check_clash_tree, p1]
      rw [a, b]
      refine check_partial_col_INJ r f g _ _ _ ⟨hi, ?_⟩
      apply Aux.set_ext; intro y
      rw [domain_numset_list_delete, domain_numset_list_delete, hd]
      constructor
      · rintro ⟨⟨x, rfl, hx⟩, hn⟩
        refine ⟨x, rfl, hx, fun hm => hn ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨v, hv, rfl⟩
      · rintro ⟨x, rfl, hx, hn⟩
        refine ⟨⟨x, rfl, hx⟩, fun hm => hn ?_⟩
        obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨v, hv, hi.2 (f v) x trivial trivial e⟩
  | Set t =>
    rintro ⟨hi, _⟩
    have p := check_col_INJ t f g hi
    rw [show check_clash_tree f (Set t) live flive = check_col f t from rfl,
      show check_clash_tree (g ∘ f) (Set t) live glive = check_col (g ∘ f) t from rfl]
    cases h : check_col f t with
    | none => rw [h] at p; exact p
    | some v => obtain ⟨v1, v2⟩ := v; rw [h] at p; exact p
  | Branch o t1 t2 ih1 ih2 =>
    rintro ⟨hi, hd⟩
    have p1 := ih1 live flive glive ⟨hi, hd⟩
    have p2 := ih2 live flive glive ⟨hi, hd⟩
    cases h1 : check_clash_tree f t1 live flive with
    | none =>
      rw [h1] at p1
      have p1 : check_clash_tree (g ∘ f) t1 live glive = none := p1
      have a : check_clash_tree f (Branch o t1 t2) live flive = none := by simp only [check_clash_tree, h1]
      rw [a]
      show check_clash_tree (g ∘ f) (Branch o t1 t2) live glive = none
      simp only [check_clash_tree, p1]
    | some v =>
      obtain ⟨a1, b1⟩ := v
      rw [h1] at p1
      obtain ⟨g1, p1, d1⟩ := p1
      cases h2 : check_clash_tree f t2 live flive with
      | none =>
        rw [h2] at p2
        have p2 : check_clash_tree (g ∘ f) t2 live glive = none := p2
        have a : check_clash_tree f (Branch o t1 t2) live flive = none := by simp only [check_clash_tree, h1, h2]
        rw [a]
        show check_clash_tree (g ∘ f) (Branch o t1 t2) live glive = none
        simp only [check_clash_tree, p1, p2]
      | some v =>
        obtain ⟨a2, b2⟩ := v
        rw [h2] at p2
        obtain ⟨g2, p2, d2⟩ := p2
        cases o with
        | none =>
          have a : check_clash_tree f (Branch none t1 t2) live flive =
              check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference a2 a1))) a1 b1 := by
            simp only [check_clash_tree, h1, h2]
          have b : check_clash_tree (g ∘ f) (Branch none t1 t2) live glive =
              check_partial_col (g ∘ f) (MAP Prod.fst (sptree.toAList (sptree.difference a2 a1))) a1 g1 := by
            simp only [check_clash_tree, p1, p2]
          rw [a, b]; exact check_partial_col_INJ _ f g _ _ _ ⟨hi, d1⟩
        | some t =>
          have a : check_clash_tree f (Branch (some t) t1 t2) live flive = check_col f t := by
            simp only [check_clash_tree, h1, h2]
          have b : check_clash_tree (g ∘ f) (Branch (some t) t1 t2) live glive = check_col (g ∘ f) t := by
            simp only [check_clash_tree, p1, p2]
          have p := check_col_INJ t f g hi
          rw [a, b]
          cases h : check_col f t with
          | none => rw [h] at p; exact p
          | some v => obtain ⟨v1, v2⟩ := v; rw [h] at p; exact p
  | Seq t1 t2 ih1 ih2 =>
    rintro ⟨hi, hd⟩
    have p2 := ih2 live flive glive ⟨hi, hd⟩
    cases h2 : check_clash_tree f t2 live flive with
    | none =>
      rw [h2] at p2
      have p2 : check_clash_tree (g ∘ f) t2 live glive = none := p2
      have a : check_clash_tree f (Seq t1 t2) live flive = none := by simp only [check_clash_tree, h2]
      rw [a]
      show check_clash_tree (g ∘ f) (Seq t1 t2) live glive = none
      simp only [check_clash_tree, p2]
    | some v =>
      obtain ⟨a2, b2⟩ := v
      rw [h2] at p2
      obtain ⟨g2, p2, d2⟩ := p2
      have a : check_clash_tree f (Seq t1 t2) live flive = check_clash_tree f t1 a2 b2 := by
        simp only [check_clash_tree, h2]
      have b : check_clash_tree (g ∘ f) (Seq t1 t2) live glive = check_clash_tree (g ∘ f) t1 a2 g2 := by
        simp only [check_clash_tree, p2]
      rw [a, b]; exact ih1 a2 b2 g2 ⟨hi, d2⟩
/- HOL4: ∀x ks s. ∃res. neg_first_match_col k ks x s = (res,s) ∧
  case res of M_failure v => v = Subscript
  | M_success (SOME c) => ¬MEM c ks ∧ k ≤ c | _ => T -/
theorem neg_first_match_col_correct (k : Nat) (ks xs : List Nat) (s : ra_state) :
    ∃ res, neg_first_match_col k ks xs s = (res, s) ∧
      (match res with
      | M_failure e => e = Subscript
      | M_success (some c) => ¬ MEM c ks ∧ k ≤ c
      | _ => True) := by
  induction xs with
  | nil => exact ⟨M_success none, rfl, trivial⟩
  | cons y ys ih =>
    by_cases hy : y < s.node_tag.length
    · rw [show neg_first_match_col k ks (y :: ys) s = _ from bind_tag_ok hy]
      cases ht : EL y s.node_tag with
      | Fixed m =>
        by_cases hm : MEM m ks ∨ m < k
        · simpa only [if_pos hm] using ih
        · exact ⟨M_success (some m), by simp only [if_neg hm]; rfl, fun h => hm (Or.inl h),
            Nat.le_of_not_lt fun h => hm (Or.inr h)⟩
      | Atemp => exact ih
      | Stemp => exact ih
    · exact ⟨M_failure Subscript, bind_tag_fail hy, rfl⟩
/- HOL4: good_neg_pref k (neg_biased_pref k t) -/
theorem good_neg_pref_neg_biased_pref (k : Nat) (t : spt (List Nat)) :
    good_neg_pref k (neg_biased_pref k t) := by
  intro n ks s hg
  apply Ok_st
  unfold neg_biased_pref
  refine Ok_bind (Ok_eq (a := s.dim) (s' := s) rfl ?_)
  refine Ok_ite (fun hn => ?_) (fun _ => Ok_ret ⟨rfl, trivial⟩)
  have key : ∀ vs, Ok (handle_Subscript (neg_first_match_col k ks vs) (st_ex_return none)) s (fun a s' => s' = s ∧
      match a with | none => True | some c => ¬ MEM c ks ∧ k ≤ c) := ?_
  · dsimp only
    refine (key _).mono fun a s' h => ⟨h.1, ?_⟩
    cases a with
    | none => trivial
    | some k => exact h.2
  intro vs
  obtain ⟨res, h1, h2⟩ := neg_first_match_col_correct k ks vs s
  cases res with
  | M_success o =>
    refine ⟨o, s, ?_, rfl, ?_⟩
    · unfold handle_Subscript; rw [h1]
    · cases o with
      | none => trivial
      | some k => exact h2
  | M_failure e =>
    cases h2
    refine ⟨none, s, ?_, rfl, trivial⟩
    unfold handle_Subscript; rw [h1]; rfl

/-- What a `Fixed` tag chosen by `mk_tags` says about the variable. -/
theorem _root_.Aux.M12PartE.fixed_phy {v a : Nat} {t : tag}
    (h : if is_phy_var v then t = Fixed (v / 2) else if is_stack_var v then t = Stemp else t = Atemp ∨ t = Stemp)
    (e : t = Fixed a) : is_phy_var v ∧ a = v / 2 := by
  subst e
  by_cases hp : is_phy_var v
  · rw [if_pos hp] at h; cases h; exact ⟨hp, rfl⟩
  · rw [if_neg hp] at h
    by_cases hs : is_stack_var v
    · rw [if_pos hs] at h; cases h
    · rw [if_neg hs] at h; rcases h with h | h <;> cases h

theorem _root_.Aux.M12PartE.sp_default_some {t : spt Nat} {x y : Nat} (h : sptree.lookup x t = some y) :
    reg_alloc.sp_default t x = y := by simp only [reg_alloc.sp_default, h]

/-- The state from which `reg_alloc` starts is good. -/
theorem _root_.Aux.M12PartE.good_init {st : ra_state} {n : Nat} (h1 : st.adj_ls = REPLICATE n [])
    (h2 : st.node_tag = REPLICATE n Atemp) (h3 : st.degrees = REPLICATE n 0) (h4 : st.dim = n)
    (h5 : st.simp_wl = []) (h6 : st.spill_wl = []) (h7 : st.freeze_wl = []) (h8 : st.avail_moves_wl = [])
    (h9 : st.unavail_moves_wl = []) (h10 : st.coalesced = REPLICATE n 0) (h11 : st.move_related = REPLICATE n False) :
    good_ra_state st := by
  unfold good_ra_state
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  refine ⟨len_REPLICATE _ _, len_REPLICATE _ _, len_REPLICATE _ _, len_REPLICATE _ _, len_REPLICATE _ _,
    (Aux.EVERY_iff _ _).2 fun x hx => ?_, (Aux.EVERY_iff _ _).2 fun x hx => ?_,
    (Aux.EVERY_iff _ _).2 fun x hx => ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
  · have := List.length_pos_of_mem hx
    rw [len_REPLICATE] at this
    rw [mem_REPLICATE hx]; exact this
  · rw [mem_REPLICATE hx]; trivial
  · rw [mem_REPLICATE hx]; trivial
  · rintro x y ⟨hx, _, hm⟩
    have hx' := Nat.lt_of_lt_of_eq hx (len_REPLICATE _ _)
    rw [EL_REPLICATE _ hx'] at hm
    exact absurd hm List.not_mem_nil
/- HOL4: ∀alg scost k moves ct forced fs st ta fa n.
  mk_bij ct = (ta,fa,n) ⇒ st.adj_ls = REPLICATE n [] ⇒ st.node_tag = REPLICATE n Atemp ⇒
  st.degrees = REPLICATE n 0 ⇒ st.dim = n ⇒ st.simp_wl = [] ⇒ st.spill_wl = [] ⇒
  st.freeze_wl = [] ⇒ st.avail_moves_wl = [] ⇒ st.unavail_moves_wl = [] ⇒
  st.coalesced = REPLICATE n 0 ⇒ st.move_related = REPLICATE n F ⇒
  EVERY (λ(x,y). in_clash_tree ct x ∧ in_clash_tree ct y) forced ⇒
  ∃spcol st' livein flivein.
    do_reg_alloc alg scost k moves ct forced fs (ta,fa,n) st = (M_success spcol,st') ∧
    check_clash_tree (sp_default spcol) ct LN LN = SOME (livein,flivein) ∧
    (∀x. in_clash_tree ct x ⇒ x ∈ domain spcol ∧
      if is_phy_var x then sp_default spcol x = x DIV 2
      else if is_stack_var x then k ≤ sp_default spcol x else T) ∧
    (∀x. x ∈ domain spcol ⇒ in_clash_tree ct x) ∧
    EVERY (λ(x,y). sp_default spcol x = sp_default spcol y ⇒ x=y) forced -/
theorem do_reg_alloc_correct :
    ∀ (alg : algorithm) (scost : Option (spt Nat)) (k : Nat)
      (moves : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat))
      (fs : num_set) (st : ra_state) (ta fa : spt Nat) (n : Nat),
      reg_alloc.mk_bij ct = (ta, fa, n) → st.adj_ls = REPLICATE n [] →
      st.node_tag = REPLICATE n Atemp → st.degrees = REPLICATE n 0 → st.dim = n →
      st.simp_wl = [] → st.spill_wl = [] → st.freeze_wl = [] → st.avail_moves_wl = [] →
      st.unavail_moves_wl = [] → st.coalesced = REPLICATE n 0 →
      st.move_related = REPLICATE n False →
      EVERY (fun p => in_clash_tree ct p.1 ∧ in_clash_tree ct p.2) forced →
      ∃ spcol st' livein flivein,
        do_reg_alloc alg scost k moves ct forced fs (ta, fa, n) st = (M_success spcol, st') ∧
        check_clash_tree (reg_alloc.sp_default spcol) ct HOL.LN HOL.LN = some (livein, flivein) ∧
        (∀ x, in_clash_tree ct x → x ∈ sptree.domain spcol ∧
          if reg_alloc.is_phy_var x then reg_alloc.sp_default spcol x = x / 2
          else if reg_alloc.is_stack_var x then k ≤ reg_alloc.sp_default spcol x else True) ∧
        (∀ x, x ∈ sptree.domain spcol → in_clash_tree ct x) ∧
        EVERY (fun p => reg_alloc.sp_default spcol p.1 = reg_alloc.sp_default spcol p.2 → p.1 = p.2) forced := by
  intro alg scost k moves ct forced fs st ta fa n hbij h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hforced
  have g0 := good_init h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [Aux.EVERY_iff] at hforced
  -- the bijection
  have hB : BI (reg_alloc.mk_bij ct) := mb_ind BI lr_BI ct (HOL.LN, HOL.LN, 0)
    ⟨by simp [Aux.lookup_LN], by simp [Aux.lookup_LN]⟩
  have hW := mb_ind (fun t => sptree.wf t.1 ∧ sptree.wf t.2.1) lr_wf ct (HOL.LN, HOL.LN, 0) ⟨trivial, trivial⟩
  have hD : ∀ x, sptree.domain (reg_alloc.mk_bij ct).1 x ↔ in_clash_tree ct x := fun x =>
    (mb_dom ct (HOL.LN, HOL.LN, 0) x).trans ⟨fun h => h.resolve_left (dom_LN x), Or.inr⟩
  change sptree.wf (reg_alloc.mk_bij ct).1 ∧ _ at hW
  rw [hbij] at hB hW hD
  obtain ⟨B1, B2⟩ := hB
  replace hW : sptree.wf ta := hW.1
  replace hD : ∀ x, sptree.domain ta x ↔ in_clash_tree ct x := hD
  replace B1 : ∀ x y, sptree.lookup x ta = some y ↔ sptree.lookup y fa = some x := B1
  replace B2 : ∀ y, sptree.lookup y fa ≠ none ↔ y < n := B2
  have L : ∀ x y, sptree.lookup x ta = some y → y < n := fun x y h =>
    (B2 y).1 (by rw [(B1 x y).1 h]; simp)
  have T : ∀ x, in_clash_tree ct x → ∃ y, sptree.lookup x ta = some y ∧ reg_alloc.sp_default ta x = y ∧ y < n := by
    intro x hx
    have := (dom_iff _ _).1 ((hD x).2 hx)
    cases h : sptree.lookup x ta with
    | none => exact absurd h this
    | some y => exact ⟨y, rfl, sp_default_some h, L x y h⟩
  have Tlt : ∀ x, in_clash_tree ct x → reg_alloc.sp_default ta x < n := by
    intro x hx; obtain ⟨y, _, e, h⟩ := T x hx; rw [e]; exact h
  have Tinj : ∀ x y, in_clash_tree ct x → in_clash_tree ct y →
      reg_alloc.sp_default ta x = reg_alloc.sp_default ta y → x = y := by
    intro x y hx hy e
    obtain ⟨u, hu, eu, _⟩ := T x hx
    obtain ⟨v, hv, ev, _⟩ := T y hy
    have : u = v := eu.symm.trans (e.trans ev)
    subst this
    have := ((B1 _ _).1 hu).symm.trans ((B1 _ _).1 hv)
    exact Option.some.inj this
  -- the graph
  obtain ⟨l1, s1, e1, g1, _, f1, _, _, _, _, kk⟩ := mk_graph_spec (reg_alloc.sp_default ta) ct [] st g0
    (fun x hx => by rw [h4]; exact Tlt x hx) Tinj (fun x y h => absurd h.1 List.not_mem_nil) trivial trivial
  have d1 : s1.dim = n := (adj_dim f1).trans h4
  obtain ⟨s2, e2, g2, f2, E2⟩ := extend_graph_succeeds forced (reg_alloc.sp_default ta) s1 ⟨g1,
    (Aux.EVERY_iff _ _).2 fun p hp => by
      rw [d1]; exact ⟨Tlt _ (hforced p hp).1, Tlt _ (hforced p hp).2⟩⟩
  have d2 : s2.dim = n := (adj_dim f2).trans d1
  obtain ⟨s3, e3, g3, f3, t3⟩ := mk_tags_succeeds s2 n fs (reg_alloc.sp_default fa) ⟨g2, d2.symm⟩
  have d3 : s3.dim = n := (tag_dim f3).1.trans d2
  have e0 : init_ra_state ct forced fs (ta, fa, n) st = (M_success (), s3) :=
    (bind_ok e1).trans ((bind_ok e2).trans e3)
  -- the tags
  have tg : ∀ x y, sptree.lookup x ta = some y →
      if is_phy_var x then EL y s3.node_tag = Fixed (x / 2)
      else if is_stack_var x then EL y s3.node_tag = Stemp
      else EL y s3.node_tag = Atemp ∨ EL y s3.node_tag = Stemp := fun x y h =>
    t3 y x ⟨L x y h, (sp_default_some ((B1 x y).1 h)).symm⟩
  have fixinj : ∀ x y a, x < n → y < n → EL x s3.node_tag = Fixed a → EL y s3.node_tag = Fixed a → x = y := by
    intro x y a hx hy ex ey
    cases hu : sptree.lookup x fa with
    | none => exact absurd hu ((B2 x).2 hx)
    | some u =>
      cases hv : sptree.lookup y fa with
      | none => exact absurd hv ((B2 y).2 hy)
      | some v =>
        obtain ⟨p1, q1⟩ := fixed_phy (tg u x ((B1 _ _).2 hu)) ex
        obtain ⟨p2, q2⟩ := fixed_phy (tg v y ((B1 _ _).2 hv)) ey
        have : u = v := by unfold is_phy_var at p1 p2; omega
        subst this
        exact Option.some.inj (((B1 _ _).2 hu).symm.trans ((B1 _ _).2 hv))
  -- the heuristics
  obtain ⟨ts, e4, b4⟩ : ∃ ts, st_ex_FILTER (fun ((_, x, y) : Nat × Nat × Nat) => full_consistency_ok k x y)
      (MAP (update_move (reg_alloc.sp_default ta)) moves) [] s3 = (M_success ts, s3) ∧
      ∀ p, p ∈ ts → p.2.1 < s3.dim ∧ p.2.2 < s3.dim := by
    obtain ⟨ts, e, h⟩ := st_ex_FILTER_full_consistency_ok k
      (MAP (update_move (reg_alloc.sp_default ta)) moves) [] s3 g3
    exact ⟨ts, e, fun p hp => ((Aux.EVERY_iff _ _).1 h p hp).resolve_right List.not_mem_nil⟩
  obtain ⟨ls, s5, e5, g5, sub5, d5, t5⟩ := do_alloc1_success s3 (if alg = Simple then [] else ts) scost k ⟨g3, by
    split
    · trivial
    · exact (Aux.EVERY_iff _ _).2 b4⟩
  have d5' : s5.dim = n := d5.trans d3
  have nc5 : no_clash s5.adj_ls s5.node_tag := by
    rw [no_clash_iff, t5]
    rintro x y ⟨hx, hy, _⟩ a b ha hb rfl
    have hl : LENGTH s5.adj_ls = n := g5.1.trans d5'
    rw [hl] at hx hy
    exact fixinj x y a hx hy ha hb
  obtain ⟨s6, e6, nc6, g6, f6, noA, keep6⟩ := assign_Atemps_correct k ls
    (biased_pref (resort_moves (moves_to_sp (MAP (update_move (reg_alloc.sp_default ta)) moves) HOL.LN))) s5
    ⟨g5, good_pref_biased_pref _, nc5⟩
  obtain ⟨s7, e7, nc7, g7, f7, t7⟩ := assign_Stemps_correct k
    (neg_biased_pref k (resort_moves (moves_to_sp (MAP (update_move (reg_alloc.sp_default ta)) moves) HOL.LN))) s6
    ⟨g6, nc6, good_neg_pref_neg_biased_pref _ _⟩
  have d6 : s6.dim = n := (tag_dim f6).1.trans d5'
  have d7 : s7.dim = n := (tag_dim f7).1.trans d6
  have a7 : s7.adj_ls = s5.adj_ls := (tag_dim f7).2.trans (tag_dim f6).2
  have l5 : LENGTH s5.node_tag = n := g5.2.1.trans d5'
  have l6 : LENGTH s6.node_tag = n := g6.2.1.trans d6
  have l7 : LENGTH s7.node_tag = n := g7.2.1.trans d7
  have e8 := extract_color_succeeds s7 ta ⟨g7, fun x y h => by rw [d7]; exact L x y h, hW⟩
  have run : do_reg_alloc alg scost k moves ct forced fs (ta, fa, n) st =
      (M_success (sptree.map (fun v => extract_tag (EL v s7.node_tag)) ta), s7) := by
    unfold do_reg_alloc
    exact (bind_ok e0).trans ((bind_ok e4).trans ((bind_ok e5).trans ((bind_ok e6).trans ((bind_ok e7).trans e8))))
  -- the colouring
  have fx : EVERY (fun n => n ≠ Stemp ∧ n ≠ Atemp) s7.node_tag := by
    rw [EVERY_EL] at noA ⊢
    intro i hi
    have hi6 : i < LENGTH s6.node_tag := by rw [l6, ← l7]; exact hi
    have h := t7 i hi6
    by_cases hS : EL i s6.node_tag = Stemp
    · rw [if_pos hS] at h
      obtain ⟨k', hk, _⟩ := h
      rw [hk]; exact ⟨by simp, by simp⟩
    · rw [if_neg hS] at h
      rw [h]; exact ⟨hS, noA i hi6⟩
  have cs7 := no_clash_colouring_satisfactory s7.adj_ls s7.node_tag ⟨nc7, g7.1.trans g7.2.1.symm, fx⟩
  have sub2 : is_subgraph s2.adj_ls s7.adj_ls := by
    rw [a7, ← (tag_dim f3).2]; exact sub5
  have cs1 := colouring_satisfactory_subgraph _ s1.adj_ls s7.adj_ls
    ⟨cs7, fun a b h => sub2 a b ((E2 a b).2 (Or.inr (Or.inr h)))⟩
  obtain ⟨livein, flivein, c1, _, _⟩ := kk _ HOL.LN HOL.LN cs1
    (fun x y hx hy => Tinj x y (hx.resolve_right (dom_LN x)) (hy.resolve_right (dom_LN y)))
    (fun y => ⟨fun h => absurd h List.not_mem_nil, fun ⟨x, _, hx⟩ => absurd hx (dom_LN x)⟩)
    (Aux.set_ext fun y => ⟨fun h => absurd h (dom_LN y), fun ⟨x, _, hx⟩ => absurd hx (dom_LN x)⟩)
  generalize hcol : (fun f => if f < LENGTH s7.node_tag then extract_tag (EL f s7.node_tag) else 0) = col at cs7 cs1 c1
  have SC : ∀ x y, sptree.lookup x ta = some y →
      reg_alloc.sp_default (sptree.map (fun v => extract_tag (EL v s7.node_tag)) ta) x =
        extract_tag (EL y s7.node_tag) := fun x y h =>
    sp_default_some (by rw [Aux.lookup_map, h]; rfl)
  have SC2 : ∀ x, in_clash_tree ct x →
      reg_alloc.sp_default (sptree.map (fun v => extract_tag (EL v s7.node_tag)) ta) x =
        (col ∘ reg_alloc.sp_default ta) x := by
    intro x hx
    obtain ⟨y, hy, ey, hlt⟩ := T x hx
    rw [SC x y hy, ← hcol]
    show _ = if reg_alloc.sp_default ta x < LENGTH s7.node_tag then _ else _
    rw [ey, if_pos (by rw [l7]; exact hlt)]
  have DM : ∀ x, sptree.domain (sptree.map (fun v => extract_tag (EL v s7.node_tag)) ta) x ↔ in_clash_tree ct x := by
    intro x
    rw [← hD, dom_iff, dom_iff, Aux.lookup_map]
    cases sptree.lookup x ta <;> simp
  refine ⟨_, s7, livein, flivein, run, ?_, fun x hx => ⟨(DM x).2 hx, ?_⟩, fun x hx => (DM x).1 hx, ?_⟩
  · rw [check_clash_tree_same_dom ct _ _ HOL.LN HOL.LN fun x hx =>
      SC2 x (hx.resolve_right (dom_LN x))]
    exact c1
  · obtain ⟨y, hy, ey, hlt⟩ := T x hx
    rw [SC x y hy]
    have ht := tg x y hy
    have h6 := keep6 y
    have h7 := t7 y (by rw [l6]; exact hlt)
    rw [l5, t5] at h6
    by_cases hp : is_phy_var x
    · rw [if_pos hp] at ht ⊢
      have h6 := h6 ⟨hlt, by rw [ht]; simp⟩
      rw [ht] at h6
      rw [h6, if_neg (by simp)] at h7
      rw [h7]; rfl
    · rw [if_neg hp] at ht ⊢
      by_cases hs : is_stack_var x
      · rw [if_pos hs] at ht ⊢
        have h6 := h6 ⟨hlt, by rw [ht]; simp⟩
        rw [ht] at h6
        rw [if_pos h6] at h7
        obtain ⟨k', hk, hle⟩ := h7
        rw [hk]; exact hle
      · rw [if_neg hs]; trivial
  · rw [Aux.EVERY_iff]
    rintro ⟨x, y⟩ hp heq
    obtain ⟨hx, hy⟩ := hforced _ hp
    have heq : col (reg_alloc.sp_default ta x) = col (reg_alloc.sp_default ta y) :=
      (SC2 x hx).symm.trans (heq.trans (SC2 y hy))
    have he := sub2 _ _ ((E2 (reg_alloc.sp_default ta x) (reg_alloc.sp_default ta y)).2
      (Or.inr (Or.inl ⟨x, y, rfl, rfl, hp⟩)))
    exact Tinj x y hx hy (cs7 _ he.1 _ he.2 heq)
/- HOL4: ∀alg scost k moves ct forced fs.
  EVERY (λ(x,y). in_clash_tree ct x ∧ in_clash_tree ct y) forced ⇒
  ∃spcol livein flivein.
    reg_alloc alg scost k moves ct forced fs = M_success spcol ∧
    check_clash_tree (sp_default spcol) ct LN LN = SOME (livein,flivein) ∧
    (∀x. in_clash_tree ct x ⇒ x ∈ domain spcol ∧
      if is_phy_var x then sp_default spcol x = x DIV 2
      else if is_stack_var x then k ≤ sp_default spcol x else T) ∧
    (∀x. x ∈ domain spcol ⇒ in_clash_tree ct x) ∧
    EVERY (λ(x,y). sp_default spcol x = sp_default spcol y ⇒ x=y) forced -/
theorem reg_alloc_correct :
    ∀ (alg : algorithm) (scost : Option (spt Nat)) (k : Nat)
      (moves : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat))
      (fs : num_set),
      EVERY (fun p => in_clash_tree ct p.1 ∧ in_clash_tree ct p.2) forced →
      ∃ spcol livein flivein,
        reg_alloc.reg_alloc alg scost k moves ct forced fs = M_success spcol ∧
        check_clash_tree (reg_alloc.sp_default spcol) ct HOL.LN HOL.LN = some (livein, flivein) ∧
        (∀ x, in_clash_tree ct x → x ∈ sptree.domain spcol ∧
          if reg_alloc.is_phy_var x then reg_alloc.sp_default spcol x = x / 2
          else if reg_alloc.is_stack_var x then k ≤ reg_alloc.sp_default spcol x else True) ∧
        (∀ x, x ∈ sptree.domain spcol → in_clash_tree ct x) ∧
        EVERY (fun p => reg_alloc.sp_default spcol p.1 = reg_alloc.sp_default spcol p.2 → p.1 = p.2) forced := by
  intro alg scost k moves ct forced fs hforced
  obtain ⟨spcol, st', livein, flivein, run, h⟩ := do_reg_alloc_correct alg scost k moves ct forced fs
    (ra_state.mk (REPLICATE (reg_alloc.mk_bij ct).2.2 []) (REPLICATE (reg_alloc.mk_bij ct).2.2 Atemp)
      (REPLICATE (reg_alloc.mk_bij ct).2.2 0) (reg_alloc.mk_bij ct).2.2 [] [] [] [] []
      (REPLICATE (reg_alloc.mk_bij ct).2.2 0) (REPLICATE (reg_alloc.mk_bij ct).2.2 False) [])
    (reg_alloc.mk_bij ct).1 (reg_alloc.mk_bij ct).2.1 (reg_alloc.mk_bij ct).2.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hforced
  refine ⟨spcol, livein, flivein, ?_, h⟩
  unfold reg_alloc.reg_alloc reg_alloc_aux run_ira_state
  simp only [ml_monadBase.run]
  exact congrArg Prod.fst run

end reg_allocProof
