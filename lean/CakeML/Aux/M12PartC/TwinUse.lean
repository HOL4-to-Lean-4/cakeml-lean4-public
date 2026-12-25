import CakeML.Aux.M12PartC.Twin

/-! The three uses of `twin`: a larger clock, an agreeing pointer-equality oracle, and another
compile oracle. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

variable {α C F : Type}

/-! ### Install -/

theorem inst_res (a b c d e : Nat) (n : cutsets) (s : state α C F) :
    (evaluate (.Install a b c d e n,s)).1 = none ∨
      (evaluate (.Install a b c d e n,s)).1 = some .Error := by
  simp only [evaluate]
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

/-- the effect of `Install` on the oracles, and its independence of them -/
theorem inst_ov (a b c d e : Nat) (n : cutsets) (s : state α C F) (o : Option PO) (co : CO C)
    (h0 : co 0 = s.compile_oracle 0) (h1 : (co 1).1 = (s.compile_oracle 1).1) :
    evaluate (.Install a b c d e n,{s with ptr_eq_oracle := o, compile_oracle := co}) =
      ((evaluate (.Install a b c d e n,s)).1, { (evaluate (.Install a b c d e n,s)).2 with
        ptr_eq_oracle := if (evaluate (.Install a b c d e n,s)).1 = none
          then o.map (misc.shift_seq 1) else o
        compile_oracle := if (evaluate (.Install a b c d e n,s)).1 = none
          then misc.shift_seq 1 co else co }) := by
  have h1' : (misc.shift_seq 1 co 0).1 = (misc.shift_seq 1 s.compile_oracle 0).1 := h1
  have n1 : ∀ {β : Type} (x y : β), (if (some .Error : Option (result α)) = none then x else y) = y :=
    fun x y => if_neg (fun h => by cases h)
  have p1 : ∀ {β : Type} (x y : β), (if (none : Option (result α)) = none then x else y) = x :=
    fun x y => if_pos rfl
  simp only [evaluate, h0, h1',
    show ∀ x, get_var x ({s with ptr_eq_oracle := o, compile_oracle := co} : state α C F) = get_var x s from fun _ => rfl]
  cases cut_env n s.locals with
  | none => simp only [n1]
  | some env =>
  dsimp only
  generalize (code_buffer_install (get_var a s) (get_var b s) (get_var c s)
    (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer : Option (_ × buffer α (Fin 8))) = cbi
  rcases cbi with _ | ⟨bytes, cb⟩
  · simp only [n1]
  dsimp only
  rcases get_var d s with _ | (x | x)
  · simp only [n1]
  · rcases get_var e s with _ | (y | y)
    · simp only [n1]
    · dsimp only
      generalize (buffer_flush s.data_buffer x y : Option (_ × buffer α α)) = bf
      rcases bf with _ | ⟨data, db⟩
      · simp only [n1]
      dsimp only
      rcases s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 with _ | ⟨b', d', c'⟩
      · simp only [n1]
      · rcases h : (s.compile_oracle 0).2 with _ | ⟨⟨k, k'⟩, ps⟩
        · simp only [n1]
        · dsimp only
          split
          · simp only [p1, if_true]
          · simp only [n1]
    · simp only [n1]
  · simp only [n1]

/-! ### A larger clock -/

def wClk (α C F : Type) (k : Nat) : Twin α C F where
  X := Unit
  k := k
  o _ := id
  c _ := id
  S _ _ _ _ := True
  K _ _ _ := True
  J _ B1 a1 B2 a2 := tpf a1 a2 ∧ (B1.1 ≠ some .TimeOut → B2 = (B1.1, sh k 0 B1.2) ∧ a2 = a1)

theorem wClk_ok (k : Nat) : TwinOK (wClk α C F k) where
  unit _ := trivial
  ret _ _ _ _ _ _ _ _ := ⟨tpf_refl _, fun _ => ⟨rfl, rfl⟩⟩
  tmo _ a _ _ _ o2 _ _ _ h := by
    refine ⟨?_, fun h => (h rfl).elim⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact tpf_refl _
    · exact h
  bind := by
    rintro x B1 a1 B2 a2 O1 o1 O2 o2 n1 n2 ⟨h1, h2⟩ e1 e2 hc
    by_cases h : B1.1 = some .TimeOut
    · obtain ⟨rfl, rfl⟩ := e1.1 (Or.inr h)
      refine ⟨?_, fun h' => (h' h).elim⟩
      rcases e2.2 with rfl | ⟨c, hne, rfl⟩
      · exact h1
      · exact tpf_trans h1 (tpf_ea n2 hne)
    · obtain ⟨h3, h4⟩ := h2 h
      exact hc () trivial trivial h3 h4
  cons := by
    rintro x a y C1 c1 C2 c2 n1 n2 n3 _ ⟨h1, h2⟩
    refine ⟨tpf_cong n1 n2 h1, fun h => ?_⟩
    obtain ⟨h3, h4⟩ := h2 h
    exact ⟨h3, by rw [h4]⟩
  mt := Or.inr ⟨fun _ _ => rfl, fun _ _ => trivial, fun _ _ => trivial⟩

theorem T_clk {T : prog → state α C F → Tr} (hT : TrOK T) (p : prog) (s : state α C F) (k : Nat) :
    tpf (T p s) (T p (sh k 0 s)) ∧ ((evaluate (p,s)).1 ≠ some .TimeOut → T p (sh k 0 s) = T p s) := by
  have := twin hT (wClk α C F k) (wClk_ok k) ?_ ?_ p s () trivial
  · exact ⟨this.1, fun h => (this.2 h).2⟩
  · intro x a b c d e n s _
    have hr : (evaluate (.Install a b c d e n,s)).1 ≠ some .TimeOut := by
      rcases inst_res a b c d e n s with h | h <;> (rw [h]; intro h; cases h)
    have e1 := ev_shift (.Install a b c d e n) s k 0 (Nat.zero_le _) (fun h => (hr h).elim)
    have e2 : T (.Install a b c d e n) (sh k 0 s) = T (.Install a b c d e n) s := by
      rw [hT.install, hT.install, e1]
    show tpf _ (T (.Install a b c d e n) (sh k 0 s)) ∧ (_ → evaluate (.Install a b c d e n,sh k 0 s) = _ ∧
      T (.Install a b c d e n) (sh k 0 s) = _)
    rw [e2]
    exact ⟨tpf_refl _, fun _ => ⟨e1, rfl⟩⟩
  · intro x a b c d e s _
    have hr : (evaluate (.PtrEq a b c d e,s)).1 ≠ some .TimeOut := by
      simp only [evaluate]
      repeat' split
      all_goals (intro h; cases h)
    have e1 := ev_shift (.PtrEq a b c d e) s k 0 (Nat.zero_le _) (fun h => (hr h).elim)
    have e2 : T (.PtrEq a b c d e) (sh k 0 s) = T (.PtrEq a b c d e) s := by
      rw [hT.ptreq, hT.ptreq]; rfl
    show tpf _ (T (.PtrEq a b c d e) (sh k 0 s)) ∧ (_ → evaluate (.PtrEq a b c d e,sh k 0 s) = _ ∧
      T (.PtrEq a b c d e) (sh k 0 s) = _)
    rw [e2]
    exact ⟨tpf_refl _, fun _ => ⟨e1, rfl⟩⟩

/-! ### The pointer-equality oracle -/

def orS (o : Option PO) (r : PR α) : Prop := o = none ∧ ∀ m dm st w, r m dm st w w

def wOr (α C F : Type) : Twin α C F where
  X := PO
  k := 0
  o po _ := some po
  c _ := id
  S _ _ o r := orS o r
  K po a y := y = dtr a po
  J po B1 a1 B2 a2 := tag a1 po → a2 = a1 ∧ ∃ rest,
    B2 = (B1.1, {B1.2 with ptr_eq_oracle := some rest}) ∧
    (B1.1 ≠ some .Error → rest = dtr a1 po ∧ orS B1.2.ptr_eq_oracle B1.2.ptr_eq_rel)

theorem wOr_ok : TwinOK (wOr α C F) where
  unit po := by
    show po = dtr [[]] po
    funext e k
    by_cases h : e = 0 <;> simp [dtr, h]
  ret po a y r t _ hK hs := fun _ => ⟨rfl, y, rfl, fun _ => ⟨hK, hs⟩⟩
  tmo po a y t O2 o2 _ hK hs h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨h, _⟩
    · exact fun _ => ⟨rfl, y, rfl, fun _ => ⟨hK, hs⟩⟩
    · exact (h rfl).elim
  bind := by
    intro po B1 a1 B2 a2 O1 o1 O2 o2 n1 n2 h e1 e2 hc ht
    have ht1 : tag a1 po := by
      rcases e1.2 with rfl | ⟨c, hne, rfl⟩
      · exact ht
      · exact tag_ea1 n1 hne ht
    obtain ⟨h1, rest, h2, h3⟩ := h ht1
    by_cases hE : B1.1 = some .Error
    · obtain ⟨rfl, rfl⟩ := e1.1 (Or.inl hE)
      obtain ⟨rfl, rfl⟩ := e2.1 (Or.inl (by rw [h2]; exact hE))
      exact ⟨h1, rest, h2, h3⟩
    · obtain ⟨h4, h5⟩ := h3 hE
      subst h4
      exact hc _ rfl h5 h2 h1 ht
  cons := by
    intro po a y C1 c1 C2 c2 n1 n2 n3 hK h ht
    have hK : y = dtr a po := hK
    subst hK
    obtain ⟨h1, rest, h2, h3⟩ := h (tag_ea2 n1 n2 ht)
    refine ⟨by rw [h1], rest, h2, fun hE => ?_⟩
    obtain ⟨h4, h5⟩ := h3 hE
    exact ⟨by rw [h4, dtr_ea n1 n2], h5⟩
  mt := by
    refine Or.inl ⟨rfl, ?_⟩
    intro po s B1 a1 B2 a2 hs h ht
    obtain ⟨h1, rest, h2, h3⟩ := h ht
    refine ⟨h1, ?_⟩
    subst h2
    by_cases hB : B1.1 = some .TimeOut
    · refine ⟨po, ?_, ?_⟩
      · unfold mtO
        dsimp only
        rw [if_pos hB, if_pos hB]; rfl
      · unfold mtO
        rw [if_pos hB]; exact fun h => (h rfl).elim
    · refine ⟨rest, ?_, ?_⟩
      · unfold mtO
        dsimp only
        rw [if_neg hB, if_neg hB]; rfl
      · unfold mtO
        rw [if_neg hB]; exact h3

theorem T_or {T : prog → state α C F → Tr} (hT : TrOK T) (p : prog) (s : state α C F)
    (h1 : s.ptr_eq_oracle = none) (h2 : ∀ m dm st w, s.ptr_eq_rel m dm st w w) (po : PO)
    (ht : tag (T p s) po) : ∃ rest, evaluate (p,{s with ptr_eq_oracle := some po}) =
      ((evaluate (p,s)).1, {(evaluate (p,s)).2 with ptr_eq_oracle := some rest}) ∧
      ((evaluate (p,s)).1 ≠ some .Error → rest = dtr (T p s) po) := by
  have := twin hT (wOr α C F) wOr_ok ?_ ?_ p s po ⟨h1, h2⟩ ht
  · obtain ⟨_, rest, h3, h4⟩ := this
    exact ⟨rest, h3, fun h => (h4 h).1⟩
  · intro x a b c d e n s hs ht
    have e1 : evaluate (.Install a b c d e n,{s with ptr_eq_oracle := some x}) = _ :=
      inst_ov a b c d e n s (some x) s.compile_oracle rfl rfl
    have e0 : evaluate (.Install a b c d e n,s) = _ :=
      inst_ov a b c d e n s s.ptr_eq_oracle s.compile_oracle rfl rfl
    have eT : T (.Install a b c d e n) {s with ptr_eq_oracle := some x} = T (.Install a b c d e n) s := by
      rw [hT.install, hT.install, e1]
    show T (.Install a b c d e n) {s with ptr_eq_oracle := some x} = _ ∧ ∃ rest,
      evaluate (.Install a b c d e n,{s with ptr_eq_oracle := some x}) = _ ∧ _
    refine ⟨eT, ?_⟩
    rw [e1, hT.install]
    rcases inst_res a b c d e n s with hr | hr
    · refine ⟨misc.shift_seq 1 x, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [if_pos hr, if_pos hr, e0]
        simp only [if_pos hr]
        rfl
      · rw [if_pos hr]
        funext e k
        by_cases h : e = 0 <;> simp [dtr, misc.shift_seq, h, Nat.add_comm]
      · rw [e0]
        simp only [if_pos hr]
        obtain ⟨hs1, hs2⟩ := hs
        refine ⟨by rw [hs1]; rfl, ?_⟩
        rw [install_form]; exact hs2
    · have hn : (evaluate (.Install a b c d e n,s)).1 ≠ none := by rw [hr]; intro h; cases h
      refine ⟨x, ?_, fun h => (h hr).elim⟩
      rw [if_neg hn, if_neg hn, e0]
      simp only [if_neg hn]
  · intro x a b c d e s hs ht
    have eT : T (.PtrEq a b c d e) {s with ptr_eq_oracle := some x} = T (.PtrEq a b c d e) s := by
      rw [hT.ptreq, hT.ptreq]; rfl
    show T (.PtrEq a b c d e) {s with ptr_eq_oracle := some x} = _ ∧ ∃ rest,
      evaluate (.PtrEq a b c d e,{s with ptr_eq_oracle := some x}) = _ ∧ _
    refine ⟨eT, ?_⟩
    obtain ⟨hs1, hs2⟩ := hs
    rw [hT.ptreq] at ht ⊢
    simp only [evaluate, show ∀ v, get_var v ({s with ptr_eq_oracle := some x} : state α C F) = get_var v s from fun _ => rfl, hs1]
    revert ht
    rcases get_var b s with _ | (w1 | w1)
    · exact fun _ => ⟨x, rfl, fun h => (h rfl).elim⟩
    · rcases get_var c s with _ | (w2 | w2)
      · exact fun _ => ⟨x, rfl, fun h => (h rfl).elim⟩
      · intro ht
        dsimp only at ht ⊢
        have hw : (w1 = w2) = x 0 0 := (tag_iff _ _).1 ht 0 _ rfl 0 _ rfl
        have hr : (s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ x 0 0) = (w1 = w2) := by
          rw [← hw]
          apply propext
          constructor
          · exact fun h => h.2
          · intro h; subst h; exact ⟨hs2 _ _ _ _, rfl⟩
        refine ⟨HOL.UPDATE 0 (misc.shift_seq 1 (x 0)) x, ?_, fun _ => ⟨?_, hs1, hs2⟩⟩
        · by_cases h : w1 = w2
          · have h' : s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ x 0 0 := by rw [hr]; exact h
            simp only [if_pos h, if_pos h']; rfl
          · have h' : ¬ (s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ x 0 0) := by rw [hr]; exact h
            simp only [if_neg h, if_neg h']; rfl
        funext e k
        by_cases h : e = 0
        · simp [dtr, misc.shift_seq, HOL.UPDATE, h]
        · simp [dtr, misc.shift_seq, HOL.UPDATE, h, Ne.symm h]
      · exact fun _ => ⟨x, rfl, fun h => (h rfl).elim⟩
    · exact fun _ => ⟨x, rfl, fun h => (h rfl).elim⟩

/-! ### The compile oracle -/

/-- `n` rounds of agreement of two compile oracles -/
structure CoX (C : Type) where
  n : Nat
  co : CO C
  co' : CO C
  h1 : ∀ j, j < n → co j = co' j
  h2 : (co n).1 = (co' n).1

def CoX.shift {C : Type} (x : CoX C) (m : Nat) (h : m ≤ x.n) : CoX C where
  n := x.n - m
  co := misc.shift_seq m x.co
  co' := misc.shift_seq m x.co'
  h1 j hj := x.h1 (j + m) (by omega)
  h2 := by
    show (x.co (x.n - m + m)).1 = (x.co' (x.n - m + m)).1
    rw [Nat.sub_add_cancel h]; exact x.h2

def wCo (α C F : Type) : Twin α C F where
  X := CoX C
  k := 0
  o _ := id
  c x _ := x.co'
  S x co o _ := co = x.co ∧ o = none
  K x a y := ∃ h : a.length - 1 ≤ x.n, y = x.shift (a.length - 1) h
  J x B1 a1 B2 a2 := a1.take (x.n + 1) = a2.take (x.n + 1) ∧
    ((a1.length ≤ x.n + 1 ∧ B1.1 ≠ some .Error ∨ a2.length ≤ x.n + 1 ∧ B2.1 ≠ some .Error) →
      a1.length ≤ x.n + 1 ∧ a2 = a1 ∧
      B2 = (B1.1, {B1.2 with compile_oracle := misc.shift_seq (a1.length - 1) x.co'}) ∧
      B1.2.compile_oracle = misc.shift_seq (a1.length - 1) x.co ∧ B1.2.ptr_eq_oracle = none)

theorem CoX_eta {C : Type} (x y : CoX C) (h1 : x.n = y.n) (h2 : x.co = y.co) (h3 : x.co' = y.co') :
    x = y := by
  cases x; cases y; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

theorem wCo_ok : TwinOK (wCo α C F) where
  unit x := ⟨Nat.zero_le _, CoX_eta _ _ rfl rfl rfl⟩
  ret x a y r t n1 hK hs := by
    obtain ⟨h, rfl⟩ := hK
    exact ⟨rfl, fun _ => ⟨by omega, rfl, rfl, hs⟩⟩
  tmo x a y t O2 o2 n1 hK hs h := by
    obtain ⟨h', rfl⟩ := hK
    rcases h with ⟨rfl, rfl⟩ | ⟨h, _⟩
    · exact ⟨rfl, fun _ => ⟨by omega, rfl, rfl, hs⟩⟩
    · exact (h rfl).elim
  bind := by
    rintro x B1 a1 B2 a2 O1 o1 O2 o2 n1 n2 ⟨h1, h2⟩ e1 e2 hc
    by_cases hd : a1.length ≤ x.n + 1 ∧ B1.1 ≠ some .Error ∨ a2.length ≤ x.n + 1 ∧ B2.1 ≠ some .Error
    · obtain ⟨h3, h4, h5, h6, h7⟩ := h2 hd
      exact hc _ ⟨by omega, rfl⟩ ⟨h6, h7⟩ h5 h4
    · have hlong : ∀ (B : RS α C F) (a : Tr) (O : RS α C F) (o : Tr), a ≠ [] → ext B a O o →
          ¬ (a.length ≤ x.n + 1 ∧ B.1 ≠ some .Error) →
          o.take (x.n + 1) = a.take (x.n + 1) ∧ ¬ (o.length ≤ x.n + 1 ∧ O.1 ≠ some .Error) := by
        intro B a O o na e hn
        by_cases hE : B.1 = some .Error
        · obtain ⟨rfl, rfl⟩ := e.1 (Or.inl hE)
          exact ⟨rfl, hn⟩
        · have hl : ¬ a.length ≤ x.n + 1 := fun h => hn ⟨h, hE⟩
          rcases e.2 with rfl | ⟨c, nc, rfl⟩
          · exact ⟨rfl, fun h => hl h.1⟩
          · refine ⟨ea_long na (by omega), fun h => hl ?_⟩
            have := ea_len na nc
            have hc : c.length ≠ 0 := fun h => nc (List.eq_nil_of_length_eq_zero h)
            omega
      obtain ⟨k1, k2⟩ := hlong B1 a1 O1 o1 n1 e1 (fun h => hd (Or.inl h))
      obtain ⟨k3, k4⟩ := hlong B2 a2 O2 o2 n2 e2 (fun h => hd (Or.inr h))
      exact ⟨by rw [k1, k3, h1], fun h => (h.elim k2 k4).elim⟩
  cons := by
    rintro x a y C1 c1 C2 c2 n1 n2 n3 ⟨h, rfl⟩ ⟨h1, h2⟩
    have la : a.length ≠ 0 := fun h => n1 (List.eq_nil_of_length_eq_zero h)
    have lc1 : c1.length ≠ 0 := fun h => n2 (List.eq_nil_of_length_eq_zero h)
    have lc2 : c2.length ≠ 0 := fun h => n3 (List.eq_nil_of_length_eq_zero h)
    have e1 := ea_len n1 n2
    have e2 := ea_len n1 n3
    have h1 : c1.take (x.n - (a.length - 1) + 1) = c2.take (x.n - (a.length - 1) + 1) := h1
    refine ⟨?_, fun hd => ?_⟩
    · rw [ea_short n1 n2 (by omega), ea_short n1 n3 (by omega),
        show x.n + 2 - a.length = x.n - (a.length - 1) + 1 from by omega, h1]
    · obtain ⟨h3, h4, h5, h6, h7⟩ := h2 (by
        show c1.length ≤ x.n - (a.length - 1) + 1 ∧ _ ∨ c2.length ≤ x.n - (a.length - 1) + 1 ∧ _
        rcases hd with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
        · exact Or.inl ⟨by omega, hd'⟩
        · exact Or.inr ⟨by omega, hd'⟩)
      have h3 : c1.length ≤ x.n - (a.length - 1) + 1 := h3
      have hsh : ∀ co : CO C, misc.shift_seq (c1.length - 1) (misc.shift_seq (a.length - 1) co) =
          misc.shift_seq ((ea a c1).length - 1) co := by
        intro co; funext i
        show co (i + (c1.length - 1) + (a.length - 1)) = co (i + ((ea a c1).length - 1))
        congr 1; omega
      refine ⟨by omega, by rw [h4], ?_, h6.trans (hsh _), h7⟩
      rw [← hsh]; exact h5
  mt := by
    refine Or.inl ⟨rfl, ?_⟩
    rintro x s B1 a1 B2 a2 hs ⟨h1, h2⟩
    refine ⟨h1, fun hd => ?_⟩
    have key : ∀ (s : state α C F) (B : RS α C F), (mtO s B).1 ≠ some .Error →
        B.1 ≠ some .TimeOut ∧ B.1 ≠ some .Error := by
      intro s B h
      unfold mtO at h
      by_cases hB : B.1 = some .TimeOut
      · rw [if_pos hB] at h; exact (h rfl).elim
      · rw [if_neg hB] at h; exact ⟨hB, h⟩
    have hd1 : (a1.length ≤ x.n + 1 ∧ B1.1 ≠ some .Error ∨ a2.length ≤ x.n + 1 ∧ B2.1 ≠ some .Error) := by
      rcases hd with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
      · exact Or.inl ⟨hd, (key _ _ hd').2⟩
      · exact Or.inr ⟨hd, (key _ _ hd').2⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := h2 hd1
    subst h5
    have hB : B1.1 ≠ some .TimeOut := by
      rcases hd with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
      · exact (key _ _ hd').1
      · exact (key _ _ hd').1
    unfold mtO
    dsimp only
    rw [if_neg hB, if_neg hB]
    exact ⟨h3, h4, rfl, h6, h7⟩

theorem T_co {T : prog → state α C F → Tr} (hT : TrOK T) (p : prog) (s : state α C F)
    (x : CoX C) (h1 : s.compile_oracle = x.co) (h2 : s.ptr_eq_oracle = none) :
    (wCo α C F).J x (evaluate (p,s)) (T p s) (evaluate (p,{s with compile_oracle := x.co'}))
      (T p {s with compile_oracle := x.co'}) := by
  refine twin hT (wCo α C F) wCo_ok ?_ ?_ p s x ⟨h1, h2⟩
  · intro x a b c d e n s hs
    show (wCo α C F).J x (evaluate (.Install a b c d e n,s)) (T (.Install a b c d e n) s)
      (evaluate (.Install a b c d e n,{s with compile_oracle := x.co'}))
      (T (.Install a b c d e n) {s with compile_oracle := x.co'})
    obtain ⟨hs1, hs2⟩ := hs
    have ln : ∀ s : state α C F, (evaluate (.Install a b c d e n,s)).1 ≠ some .Error →
        T (.Install a b c d e n) s = [[],[]] := by
      intro s h
      rw [hT.install, if_pos ((inst_res a b c d e n s).resolve_right h)]
    have tk : ∀ s : state α C F, (T (.Install a b c d e n) s).take 1 = [[]] := by
      intro s; rw [hT.install]; split <;> rfl
    by_cases hn : x.n = 0
    · refine ⟨by rw [hn]; exact (tk _).trans (tk _).symm, fun hd => ?_⟩
      exfalso
      rw [hn] at hd
      rcases hd with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
      · rw [ln _ hd'] at hd; simp at hd
      · rw [ln _ hd'] at hd; simp at hd
    · have k0 : x.co' 0 = s.compile_oracle 0 := by rw [hs1]; exact (x.h1 0 (by omega)).symm
      have k1 : (x.co' 1).1 = (s.compile_oracle 1).1 := by
        rw [hs1]
        by_cases h : x.n = 1
        · have := x.h2; rw [h] at this; exact this.symm
        · rw [x.h1 1 (by omega)]
      have e1 : evaluate (.Install a b c d e n,{s with compile_oracle := x.co'}) = _ :=
        inst_ov a b c d e n s s.ptr_eq_oracle x.co' k0 k1
      have e0 : evaluate (.Install a b c d e n,s) = _ :=
        inst_ov a b c d e n s s.ptr_eq_oracle s.compile_oracle rfl rfl
      have e2 : T (.Install a b c d e n) {s with compile_oracle := x.co'} = T (.Install a b c d e n) s := by
        rw [hT.install, hT.install, e1]
      rw [e2]
      refine ⟨rfl, fun hd => ?_⟩
      have hr : (evaluate (.Install a b c d e n,s)).1 ≠ some .Error := by
        rcases hd with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · rw [e1] at h; exact h
      have hr' := (inst_res a b c d e n s).resolve_right hr
      rw [ln _ hr]
      have f0 : (evaluate (.Install a b c d e n,s)).2.ptr_eq_oracle = none := by
        rw [e0]; simp only [if_pos hr', hs2]; rfl
      have f1 : (evaluate (.Install a b c d e n,s)).2.compile_oracle = misc.shift_seq 1 x.co := by
        rw [e0]; simp only [if_pos hr', hs1]
      refine ⟨by show 2 ≤ x.n + 1; omega, rfl, ?_, f1, f0⟩
      have upd : ∀ (t : state α C F) (o : Option PO) (co : CO C), t.ptr_eq_oracle = o →
          ({ t with ptr_eq_oracle := o, compile_oracle := co } : state α C F) =
            { t with compile_oracle := co } := by
        intro t o co h; subst h; rfl
      rw [e1, if_pos hr', if_pos hr', hs2]
      exact Prod.ext rfl (upd _ _ _ f0)
  · intro x a b c d e s hs
    obtain ⟨hs1, hs2⟩ := hs
    show (wCo α C F).J x (evaluate (.PtrEq a b c d e,s)) (T (.PtrEq a b c d e) s)
      (evaluate (.PtrEq a b c d e,{s with compile_oracle := x.co'}))
      (T (.PtrEq a b c d e) {s with compile_oracle := x.co'})
    have eT : T (.PtrEq a b c d e) {s with compile_oracle := x.co'} = T (.PtrEq a b c d e) s := by
      rw [hT.ptreq, hT.ptreq]; rfl
    have hl : (T (.PtrEq a b c d e) s).length = 1 := by
      rw [hT.ptreq]; split <;> rfl
    have key : ∃ r t, evaluate (.PtrEq a b c d e,s) = (r,t) ∧ (wCo α C F).side x t ∧
        evaluate (.PtrEq a b c d e,{s with compile_oracle := x.co'}) = (r,(wCo α C F).f x t) := by
      simp only [evaluate, get_var, hs2]
      split
      · exact ⟨_, _, rfl, ⟨hs1, hs2⟩, by rw [← hs2]; rfl⟩
      · exact ⟨_, s, rfl, ⟨hs1, hs2⟩, by rw [← hs2]; rfl⟩
    obtain ⟨r, t, k1, k2, k3⟩ := key
    rw [eT, k1, k3]
    refine wCo_ok.ret x _ x r t (fun h => by rw [h] at hl; cases hl) ⟨by rw [hl]; exact Nat.zero_le _, ?_⟩ k2
    apply CoX_eta
    · show x.n = x.n - _; rw [hl]; rfl
    · show x.co = misc.shift_seq _ x.co; rw [hl]; rfl
    · show x.co' = misc.shift_seq _ x.co'; rw [hl]; rfl

end Aux.M12PartC
