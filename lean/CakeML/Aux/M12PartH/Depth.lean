import CakeML.Aux.M12PartH.StackEval
import CakeML.Compiler.Backend.WordDepth
import CakeML.Compiler.Backend.Semantics.BackendProps

/-! Stack depth bound for the abstract big-step relation `Ev`. -/

open Classical
noncomputable section
namespace Aux.M12PartH
open HOL word_depth backendProps

theorem length_foldi {α : Type} :
    ∀ (t : spt α) (i : Nat) (acc : List (Nat × α)),
      (sptree.foldi (fun k (v : α) a => (k, v) :: a) i acc t).length = acc.length + sptree.size t := by
  intro t
  induction t with
  | LN => simp [sptree.foldi, sptree.size]
  | LS a => simp [sptree.foldi, sptree.size]
  | BN l r ihl ihr =>
      intros i acc
      simp only [sptree.foldi, sptree.size]
      rw [ihr, ihl]
      omega
  | BS l a r ihl ihr =>
      intros i acc
      simp only [sptree.foldi, sptree.size]
      rw [ihr]
      simp only [List.length_cons]
      rw [ihl]
      omega

theorem length_toAList {α : Type} (t : spt α) :
    (sptree.toAList t).length = sptree.size t := by
  simpa [sptree.toAList] using length_foldi t 0 []

theorem length_lt_size {α : Type} (name : Nat) (ns : List Nat) (funs : spt α) (y : α)
    (hname : name ∉ ns) (hsub : ∀ x, x ∈ ns → ∃ v, sptree.lookup x funs = some v)
    (hd : ns.Nodup) (hy : sptree.lookup name funs = some y) : ns.length < sptree.size funs := by
  have hnodup : (name :: ns).Nodup := List.nodup_cons.2 ⟨hname, hd⟩
  have hmem : ∀ x, x ∈ name :: ns → x ∈ HOL.MAP Prod.fst (sptree.toAList funs) := by
    intro x hx
    refine (misc.toAList_domain funs x).2 ((Aux.domain_iff funs x).2 ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact hsub x hx
  have hlen := Aux.length_le_of_nodup_subset hnodup hmem
  have hm : (HOL.MAP Prod.fst (sptree.toAList funs)).length = sptree.size funs := by
    simp [HOL.MAP, length_toAList]
  rw [hm] at hlen
  exact hlen

/-- `x` is finite and at most `g`. -/
def Le (x : Option Nat) (g : Nat) : Prop := ∃ u, x = some u ∧ u ≤ g

theorem le_some (u g : Nat) : Le (some u) g ↔ u ≤ g := by simp [Le]
theorem le_none (g : Nat) : ¬ Le none g := by simp [Le]

theorem option_le_iff (x y : Option Nat) : option_le x y ↔ ∀ g, Le y g → Le x g := by
  cases x <;> cases y <;> simp [option_le, Le]
  · exact ⟨_, Nat.le_refl _⟩
  · exact ⟨fun h g hg => Nat.le_trans h hg, fun h => h _ (Nat.le_refl _)⟩

theorem le_MAX (x y : Option Nat) (g : Nat) : Le (OPTION_MAP2 MAX x y) g ↔ Le x g ∧ Le y g := by
  cases x <;> cases y <;> simp [OPTION_MAP2, Le, MAX]
  split <;> omega

theorem le_max (x y : Option Nat) (g : Nat) : Le (OPTION_MAP2 max x y) g ↔ Le x g ∧ Le y g := by
  cases x <;> cases y <;> simp [OPTION_MAP2, Le]
  omega

theorem le_add (x y : Option Nat) (g : Nat) :
    Le (OPTION_MAP2 (· + ·) x y) g ↔ ∃ a b, x = some a ∧ y = some b ∧ a + b ≤ g := by
  cases x <;> cases y <;> simp [OPTION_MAP2, Le]

theorem le_const (x : Option Nat) (n g : Nat) :
    Le (OPTION_MAP (n + ·) x) g ↔ ∃ a, x = some a ∧ n + a ≤ g := by
  cases x <;> simp [OPTION_MAP, Le]

theorem add_eq (x y : Option Nat) (c : Nat) :
    OPTION_MAP2 (· + ·) x y = some c ↔ ∃ a b, x = some a ∧ y = some b ∧ a + b = c := by
  cases x <;> cases y <;> simp [OPTION_MAP2]

theorem const_eq (x : Option Nat) (n c : Nat) :
    OPTION_MAP (n + ·) x = some c ↔ ∃ a, x = some a ∧ n + a = c := by
  cases x <;> simp [OPTION_MAP]

theorem le_mk (ss : spt Nat) (t u : call_tree) (g : Nat) :
    Le (max_depth ss (mk_Branch t u)) g ↔ Le (max_depth ss t) g ∧ Le (max_depth ss u) g := by
  unfold mk_Branch
  split
  · rename_i h; subst h; simp
  · split
    · rename_i h; subst h; simp [max_depth, le_some]
    · split
      · rename_i h; subst h; simp [max_depth, le_some]
      · split
        · rename_i h; subst h; simp [max_depth, le_none]
        · split
          · rename_i h; subst h; simp [max_depth, le_none]
          · simp only [max_depth, le_MAX]

section Graph
variable {α : Type} (funs : spt (Nat × wordLang.prog × α)) (n : Nat) (ns : List Nat) (t : Nat)

theorem cg_nodest (r a h) : call_graph funs n ns t (.Call r none a h) = Unknown := by
  rw [call_graph]

theorem cg_leaf (d a h) (hd : d ∈ ns) :
    call_graph funs n ns t (.Call none (some d) a h) = Leaf := by
  rw [call_graph]; simp [hd]

theorem cg_unknown (r d a h) (hd : ¬ (d ∈ ns ∧ r = none)) (hl : sptree.lookup d funs = none) :
    call_graph funs n ns t (.Call r (some d) a h) = Unknown := by
  rw [call_graph]
  simp only [if_neg hd]
  split
  · rfl
  · rename_i h1; rw [hl] at h1; cases h1

theorem cg_tail (d a h x body md) (hd : d ∉ ns) (hl : sptree.lookup d funs = some (x, body, md))
    (ht : ns.length < t) :
    call_graph funs n ns t (.Call none (some d) a h) =
      mk_Branch (Call d Leaf) (call_graph funs d (d :: ns) t body) := by
  rw [call_graph]
  simp only [hd, false_and, if_false]
  split
  · rename_i h1; rw [hl] at h1; cases h1
  · rename_i h1; rw [hl] at h1; cases h1; rw [if_pos ht]

theorem cg_ret (v names rh l1 l2 d a x body md)
    (hl : sptree.lookup d funs = some (x, body, md)) :
    call_graph funs n ns t (.Call (some (v, names, rh, l1, l2)) (some d) a none) =
      Branch (Call n (Call d Leaf))
        (mk_Branch (Call n (call_graph (sptree.delete d funs) d [d] t body))
          (call_graph funs n ns t rh)) := by
  rw [call_graph]
  simp only [reduceCtorEq, and_false, if_false]
  split
  · rename_i h1; rw [hl] at h1; cases h1
  · rename_i h1; rw [hl] at h1; cases h1; rfl

theorem cg_handle (v names rh l1 l2 d a e q l3 l4 x body md)
    (hl : sptree.lookup d funs = some (x, body, md)) :
    call_graph funs n ns t (.Call (some (v, names, rh, l1, l2)) (some d) a (some (e, q, l3, l4))) =
      Branch (Call n (Const 3 (Call d Leaf)))
        (mk_Branch (Call n (Const 3 (call_graph (sptree.delete d funs) d [d] t body)))
          (mk_Branch (call_graph funs n ns t q) (call_graph funs n ns t rh))) := by
  rw [call_graph]
  simp only [reduceCtorEq, and_false, if_false]
  split
  · rename_i h1; rw [hl] at h1; cases h1
  · rename_i h1; rw [hl] at h1; cases h1; rfl

end Graph

theorem cg_mono {α : Type} (ss : spt Nat) (t : Nat) (funs : spt (Nat × wordLang.prog × α))
    (n : Nat) (ns : List Nat) (p : wordLang.prog) :
    ∀ ns2 g, (∀ x, x ∈ ns2 → x ∈ ns) → ns2.length ≤ ns.length →
      Le (max_depth ss (call_graph funs n ns2 t p)) g →
      Le (max_depth ss (call_graph funs n ns t p)) g := by
  induction funs, n, ns, p using call_graph.induct_unfolding (total := t) with
  | case1 funs n ns p q ih1 ih2 =>
      intro ns2 g hs hl h
      rw [call_graph, le_mk] at h
      rw [le_mk]
      exact ⟨ih1 _ _ hs hl h.1, ih2 _ _ hs hl h.2⟩
  | case2 funs n ns a b c p q ih1 ih2 =>
      intro ns2 g hs hl h
      rw [call_graph, le_mk] at h
      rw [le_mk]
      exact ⟨ih1 _ _ hs hl h.1, ih2 _ _ hs hl h.2⟩
  | case3 funs n ns r a h =>
      intro ns2 g _ _ h
      rw [cg_nodest] at h; exact h
  | case4 funs n ns r a h d hd =>
      intro ns2 g _ _ _
      simp [max_depth, le_some]
  | case5 funs n ns r a h d hd hl0 =>
      intro ns2 g hs _ h
      rw [cg_unknown _ _ _ _ _ _ _ _ (fun hh => hd ⟨hs _ hh.1, hh.2⟩) hl0] at h; exact h
  | case6 funs n ns a h d x body md hl0 ht hd ih =>
      intro ns2 g hs hl h
      have hd' : d ∉ ns2 := fun hh => hd ⟨hs _ hh, rfl⟩
      rw [cg_tail _ _ _ _ _ _ _ _ _ _ hd' hl0 (by omega), le_mk] at h
      rw [le_mk]
      refine ⟨h.1, ih _ _ ?_ (by simpa using hl) h.2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (hs _ hx)
  | case7 =>
      intro ns2 g _ _ _
      simp [max_depth, le_some]
  | case8 funs n ns a d x body md hl0 v names rh l1 l2 nf hd ih1 ih2 =>
      intro ns2 g hs hl h
      rw [cg_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0] at h
      simp only [max_depth, le_MAX, le_mk] at h ⊢
      exact ⟨h.1, h.2.1, ih2 _ _ hs hl h.2.2⟩
  | case9 funs n ns a d x body md hl0 v names rh l1 l2 nf e q l3 l4 hd ih1 ih2 ih3 =>
      intro ns2 g hs hl h
      rw [cg_handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0] at h
      simp only [max_depth, le_MAX, le_mk] at h ⊢
      exact ⟨h.1, h.2.1, ih2 _ _ hs hl h.2.2.1, ih3 _ _ hs hl h.2.2.2⟩
  | case10 funs n ns p ih =>
      intro ns2 g hs hl h
      rw [call_graph] at h
      exact ih _ _ hs hl h
  | case11 funs n ns a p b ih =>
      intro ns2 g hs hl h
      rw [call_graph] at h
      exact ih _ _ hs hl h
  | case12 =>
      intro ns2 g hs hl h
      rw [call_graph] at h
      exact h
  | case13 =>
      intro ns2 g hs hl h
      rw [call_graph] at h
      exact h
  | case14 =>
      intro ns2 g _ _ _
      simp [max_depth, le_some]

section Graphs
variable {α β γ : Type} (ss : spt Nat) (funs : spt (Nat × wordLang.prog × α))
  (F : spt (β × wordLang.prog × γ))

theorem mdg_mono (ns ns1 ns2 : List Nat) (g : Nat) (hs : ∀ x, x ∈ ns2 → x ∈ ns1)
    (hl : ns2.length ≤ ns1.length) (h : Le (max_depth_graphs ss ns ns2 funs F) g) :
    Le (max_depth_graphs ss ns ns1 funs F) g := by
  induction ns with
  | nil => exact h
  | cons a ns ih =>
    simp only [max_depth_graphs] at h ⊢
    split at h
    · exact h
    · simp only [le_MAX] at h ⊢
      exact ⟨h.1, cg_mono _ _ _ _ _ _ _ _ hs hl h.2.1, ih h.2.2⟩

theorem mdg_mem (ns xs : List Nat) (g d : Nat) (x : β) (body : wordLang.prog) (md : γ)
    (hd : d ∈ ns) (hl : sptree.lookup d F = some (x, body, md))
    (h : Le (max_depth_graphs ss ns xs funs F) g) :
    Le (sptree.lookup d ss) g ∧ Le (max_depth ss (call_graph funs d xs (sptree.size F) body)) g := by
  induction ns with
  | nil => cases hd
  | cons a ns ih =>
    simp only [max_depth_graphs] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [hl] at h
      simp only [le_MAX] at h
      exact ⟨h.1, h.2.1⟩
    · split at h
      · exact absurd h (le_none _)
      · simp only [le_MAX] at h
        exact ih hd h.2.2

theorem mdg_cons (ns xs : List Nat) (g d : Nat) (x : β) (body : wordLang.prog) (md : γ)
    (hl : sptree.lookup d F = some (x, body, md)) (h1 : Le (sptree.lookup d ss) g)
    (h2 : Le (max_depth ss (call_graph funs d xs (sptree.size F) body)) g)
    (h3 : Le (max_depth_graphs ss ns xs funs F) g) :
    Le (max_depth_graphs ss (d :: ns) xs funs F) g := by
  simp only [max_depth_graphs, hl, le_MAX]
  exact ⟨h1, h2, h3⟩

end Graphs

theorem sub_delete {β : Type} (d : Nat) (a b : spt β) (h : Sub a b) : Sub (sptree.delete d a) b := by
  intro k v hk
  rw [Aux.lookup_delete] at hk
  split at hk
  · cases hk
  · exact h k v hk

/-- What the depth theorem says about a run from `s` to `s1` with bound `g`. -/
def Good (g : Nat) (s : Core) (k : Kind) (s1 : Core) : Prop :=
  s1.ssz = s.ssz ∧ (k = .cont → s1.ls = s.ls) ∧
    ∀ K c, stkSize s.stk = some c → Le s.smax K → c + g ≤ K → Le s1.smax K

/-- The side conditions of the depth theorem. -/
structure Pre (F : Code) (p : wordLang.prog) (s : Core) (funs : Code) (n : Nat) (ns : List Nat)
    (g : Nat) : Prop where
  sub : Sub funs F
  code : Sub F s.code
  ls : s.ls = sptree.lookup n s.ssz
  mem : n ∈ ns
  nodup : ns.Nodup
  dom : ∀ x, x ∈ ns → ∃ v, sptree.lookup x F = some v
  graphs : Le (max_depth_graphs s.ssz ns ns funs F) g
  graph : Le (max_depth s.ssz (call_graph funs n ns (sptree.size F) p)) g

theorem Pre.step {F : Code} {p q : wordLang.prog} {s s1 : Core} {funs : Code} {n : Nat}
    {ns : List Nat} {g : Nat} (h : Pre F p s funs n ns g) (hc : Sub s.code s1.code)
    (hz : s1.ssz = s.ssz) (hl : s1.ls = s.ls)
    (hg : Le (max_depth s.ssz (call_graph funs n ns (sptree.size F) q)) g) :
    Pre F q s1 funs n ns g :=
  ⟨h.sub, h.code.trans hc, by rw [hl, hz, h.ls], h.mem, h.nodup, h.dom, by rw [hz]; exact h.graphs,
    by rw [hz]; exact hg⟩

/-- Preconditions of the callee of a returning call. -/
theorem Pre.callee {F : Code} {s : Core} {funs : Code} {d x : Nat} {body : wordLang.prog} {md}
    {g : Nat} (h : Option (Nat × wordLang.prog × Nat × Nat)) (hs : Sub funs F) (hF : Sub F s.code)
    (hl : sptree.lookup d F = some (x, body, md)) (h1 : Le (sptree.lookup d s.ssz) g)
    (h2 : Le (max_depth s.ssz (call_graph (sptree.delete d funs) d [d] (sptree.size F) body)) g) :
    Pre F body (callC (sptree.lookup d s.ssz) (pushC h s)) (sptree.delete d funs) d [d] g :=
  ⟨sub_delete _ _ _ hs, hF, rfl, by simp, by simp,
    by intro y hy; rw [List.mem_singleton.1 hy]; exact ⟨_, hl⟩,
    mdg_cons _ _ _ _ _ _ _ _ _ _ hl h1 h2 (by simp [max_depth_graphs, le_some]), h2⟩

theorem call_smax (s : Core) (h : Option (Nat × wordLang.prog × Nat × Nat)) (a b c f K : Nat)
    (sz : Option Nat) (hf : frSize (s.ls, h.map (fun h => (s.hd, h.2.2.1, h.2.2.2))) = some f)
    (hz : sz = some b) (hc : stkSize s.stk = some c) (hm : Le s.smax K) (hK : f + c + b ≤ K) :
    stkSize (callC sz (pushC h s)).stk = some (f + c) ∧ Le (callC sz (pushC h s)).smax K := by
  have e : stkSize (pushC h s).stk = some (f + c) := by simp only [pushC, stkSize, hf, hc]
  refine ⟨e, ?_⟩
  simp only [callC, le_max, e, hz]
  refine ⟨?_, ?_⟩
  · have e' : (pushC h s).smax = OPTION_MAP2 max s.smax (stkSize (pushC h s).stk) := rfl
    rw [e', le_max, e, le_some]
    exact ⟨hm, by omega⟩
  · rw [le_add]; exact ⟨_, _, rfl, rfl, hK⟩

theorem fr_none (m : Option Nat) (a : Nat) (h : m = some a) : frSize (m, none) = some a := h
theorem fr_some (m : Option Nat) (a : Nat) (x) (h : m = some a) :
    frSize (m, some x) = some (a + 3) := by subst h; rfl

/-- The facts carried by the call graph of a returning call. -/
theorem ret_facts {F : Code} {s : Core} {funs : Code} {n : Nat} {ns : List Nat} {g : Nat}
    {v names rh l1 l2 dest args h d x body md}
    (P : Pre F (.Call (some (v, names, rh, l1, l2)) dest args h) s funs n ns g)
    (hd : ∀ d', dest = some d' → d' = d) (hl : sptree.lookup d s.code = some (x, body, md)) :
    ∃ f b g', frSize (s.ls, h.map (fun h => (s.hd, h.2.2.1, h.2.2.2))) = some f ∧
      sptree.lookup d s.ssz = some b ∧ b ≤ g' ∧ f + g' ≤ g ∧
      Pre F body (callC (sptree.lookup d s.ssz) (pushC h s)) (sptree.delete d funs) d [d] g' ∧
      Le (max_depth s.ssz (call_graph funs n ns (sptree.size F) rh)) g ∧
      (∀ e q l3 l4, h = some (e, q, l3, l4) →
        Le (max_depth s.ssz (call_graph funs n ns (sptree.size F) q)) g) := by
  have G := P.graph
  cases dest with
  | none => rw [cg_nodest] at G; exact absurd G (le_none _)
  | some d0 =>
    obtain rfl := hd d0 rfl
    cases hf : sptree.lookup d0 funs with
    | none =>
      rw [cg_unknown _ _ _ _ _ _ _ _ (by simp) hf] at G; exact absurd G (le_none _)
    | some y =>
      have hF := P.sub _ _ hf
      have e := P.code _ _ hF
      rw [hl] at e; cases e
      cases h with
      | none =>
        rw [cg_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf] at G
        simp only [max_depth, le_MAX, le_mk, le_add, add_eq] at G
        obtain ⟨⟨a, b0, ha, ⟨b, z, hb, hz, hb0⟩, h1⟩, ⟨a', c, ha', hc, h2⟩, h3⟩ := G
        rw [ha] at ha'; cases ha'; cases hz
        refine ⟨a, b, max b c, fr_none _ _ (P.ls.trans ha), hb, by omega, by omega, ?_, h3,
          by simp⟩
        exact Pre.callee none P.sub P.code hF (by rw [hb, le_some]; omega)
          (by rw [hc, le_some]; omega)
      | some w =>
        obtain ⟨e, q, l3, l4⟩ := w
        rw [cg_handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf] at G
        simp only [max_depth, le_MAX, le_mk, le_add, add_eq, const_eq] at G
        obtain ⟨⟨a, b0, ha, ⟨b1, ⟨b, z, hb, hz, hb1⟩, hb0⟩, h1⟩,
          ⟨a', c0, ha', ⟨c, hc, hc0⟩, h2⟩, h4, h3⟩ := G
        rw [ha] at ha'; cases ha'; cases hz
        refine ⟨a + 3, b, max b c, fr_some _ _ _ (P.ls.trans ha), hb, by omega, by omega, ?_, h3,
          ?_⟩
        · exact Pre.callee _ P.sub P.code hF (by rw [hb, le_some]; omega)
            (by rw [hc, le_some]; omega)
        · intro _ _ _ _ hh; cases hh; exact h4

theorem Good.trans {g : Nat} {s s1 s2 : Core} {k : Kind} (h1 : Good g s .cont s1)
    (hs : s1.stk = s.stk) (h2 : Good g s1 k s2) : Good g s k s2 :=
  ⟨h2.1.trans h1.1, fun hk => (h2.2.1 hk).trans (h1.2.1 rfl), fun K c hc hm hK =>
    h2.2.2 K c (by rw [hs]; exact hc) (h1.2.2 K c hc hm hK) hK⟩

/-- Stack bound of the callee, seen from the caller. -/
theorem callee_bound {g g' f b : Nat} {s s1 : Core} {k : Kind} {d : Nat}
    {h : Option (Nat × wordLang.prog × Nat × Nat)}
    (hf : frSize (s.ls, h.map (fun h => (s.hd, h.2.2.1, h.2.2.2))) = some f)
    (hb : sptree.lookup d s.ssz = some b) (hbg : b ≤ g') (hg : f + g' ≤ g)
    (hG : Good g' (callC (sptree.lookup d s.ssz) (pushC h s)) k s1) :
    ∀ K c, stkSize s.stk = some c → Le s.smax K → c + g ≤ K → Le s1.smax K := by
  intro K c hc hm hK
  obtain ⟨e1, e2⟩ := call_smax s h 0 b c f K _ hf hb hc hm (by omega)
  exact hG.2.2 K _ e1 e2 (by omega)

theorem depth {F : Code} {p : wordLang.prog} {s s1 : Core} {k : Kind} (h : Ev p s k s1)
    (hk : k ≠ .err) : ∀ funs n ns g, Pre F p s funs n ns g → Good g s k s1 := by
  induction h with
  | err => exact absurd rfl hk
  | same => intro _ _ _ _ _; exact ⟨rfl, fun _ => rfl, fun _ _ _ h _ => h⟩
  | stop _ _ _ e1 e2 =>
      intro _ _ _ _ _; exact ⟨e2, by simp, fun _ _ _ h _ => by rw [e1]; exact h⟩
  | ret => intro _ _ _ _ _; exact ⟨rfl, by simp, fun _ _ _ h _ => h⟩
  | raise => intro _ _ _ _ _; exact ⟨rfl, by simp, fun _ _ _ h _ => h⟩
  | alloc x names s =>
      intro funs n ns g P
      refine ⟨rfl, fun _ => rfl, fun K c hc hm hK => ?_⟩
      have G := P.graph
      rw [call_graph] at G
      simp only [max_depth, le_add] at G
      obtain ⟨a, z, ha, hz, h1⟩ := G
      cases hz
      show Le (OPTION_MAP2 max s.smax (stkSize ((s.ls, none) :: s.stk))) K
      rw [le_max]
      refine ⟨hm, ?_⟩
      simp only [stkSize, fr_none _ _ (P.ls.trans ha), hc, le_some]; omega
  | allocStop x names s s1 e1 e2 =>
      intro funs n ns g P
      refine ⟨e2, by simp, fun K c hc hm hK => ?_⟩
      have G := P.graph
      rw [call_graph] at G
      simp only [max_depth, le_add] at G
      obtain ⟨a, z, ha, hz, h1⟩ := G
      cases hz
      rw [e1]
      show Le (OPTION_MAP2 max s.smax (stkSize ((s.ls, none) :: s.stk))) K
      rw [le_max]
      refine ⟨hm, ?_⟩
      simp only [stkSize, fr_none _ _ (P.ls.trans ha), hc, le_some]; omega
  | install =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph] at G
      exact absurd G (le_none _)
  | must p s k s1 _ ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph] at G
      exact ih hk _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G)
  | seq1 p q s k s1 _ ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph, le_mk] at G
      exact ih hk _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G.1)
  | seq2 p q s s1 k s2 h1 _ ih1 ih2 =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph, le_mk] at G
      have A := ih1 (by simp) _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G.1)
      exact A.trans (h1.shape.1 (.inl rfl)).1
        (ih2 hk _ _ _ _ (P.step (h1.code (by simp)) A.1 (A.2.1 rfl) G.2))
  | if1 c r ri p q s k s1 _ ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph, le_mk] at G
      exact ih hk _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G.1)
  | if2 c r ri p q s k s1 _ ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph, le_mk] at G
      exact ih hk _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G.2)
  | loop1 a b e s k s1 _ ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph] at G
      exact ih hk _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G)
  | loopStop a b e s s1 s2 _ e1 e2 e3 ih =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph] at G
      have A := ih (by simp) _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G)
      exact ⟨e2.trans A.1, by simp, fun K c hc hm hK => by rw [e1]; exact A.2.2 K c hc hm hK⟩
  | loop2 a b e s s1 k s2 h1 _ ih1 ih2 =>
      intro funs n ns g P
      have G := P.graph
      rw [call_graph] at G
      have A := ih1 (by simp) _ _ _ _ (P.step (fun _ _ h => h) rfl rfl G)
      exact A.trans (h1.shape.1 (.inl rfl)).1
        (ih2 hk _ _ _ _ (P.step (h1.code (by simp)) A.1 (A.2.1 rfl) P.graph))
  | tail dest args h s d a body md k s1 hd hl hkc _ ih =>
      intro funs n ns g P
      have key : ∃ ns', Pre F body (callC (sptree.lookup d s.ssz) s) funs d ns' g := by
        have G := P.graph
        cases dest with
        | none => rw [cg_nodest] at G; exact absurd G (le_none _)
        | some d0 =>
          obtain rfl := hd d0 rfl
          by_cases hm : d0 ∈ ns
          · obtain ⟨v, hv⟩ := P.dom _ hm
            have e := P.code _ _ hv
            rw [hl] at e; cases e
            have M := mdg_mem _ _ _ _ _ _ _ _ _ _ hm hv P.graphs
            exact ⟨ns, P.sub, P.code, rfl, hm, P.nodup, P.dom, P.graphs, M.2⟩
          · cases hf : sptree.lookup d0 funs with
            | none =>
              rw [cg_unknown _ _ _ _ _ _ _ _ (fun h => hm h.1) hf] at G
              exact absurd G (le_none _)
            | some y =>
              have hF := P.sub _ _ hf
              have e := P.code _ _ hF
              rw [hl] at e; cases e
              rw [cg_tail _ _ _ _ _ _ _ _ _ _ hm hf (length_lt_size _ _ _ _ hm P.dom P.nodup hF),
                le_mk] at G
              obtain ⟨G1, G2⟩ := G
              have G3 : Le (sptree.lookup d0 s.ssz) g := by
                simp only [max_depth, le_add] at G1
                obtain ⟨b, z, hb, hz, h1⟩ := G1
                cases hz; rw [hb, le_some]; exact h1
              refine ⟨d0 :: ns, P.sub, P.code, rfl, by simp, List.nodup_cons.2 ⟨hm, P.nodup⟩, ?_, ?_, G2⟩
              · intro x hx
                rcases List.mem_cons.1 hx with rfl | hx
                · exact ⟨_, hF⟩
                · exact P.dom _ hx
              · exact mdg_cons _ _ _ _ _ _ _ _ _ _ hF G3 G2
                  (mdg_mono _ _ _ _ _ _ _ (fun _ h => List.mem_cons_of_mem _ h) (by simp) P.graphs)
      obtain ⟨ns', P'⟩ := key
      have A := ih hk _ _ _ _ P'
      refine ⟨A.1, fun e => absurd e hkc, fun K c hc hm hK => A.2.2 K c hc ?_ hK⟩
      have hb : Le (sptree.lookup d s.ssz) g := by
        obtain ⟨v, hv⟩ := P'.dom _ P'.mem
        exact (mdg_mem _ _ _ _ _ _ _ _ _ _ P'.mem hv P'.graphs).1
      obtain ⟨b, hb, hbg⟩ := hb
      simp only [callC, le_max, le_add]
      exact ⟨hm, c, b, hc, hb, by omega⟩
  | callStop r dest args h s d a body md s1 hd hl e1 e2 =>
      intro funs n ns g P
      obtain ⟨v, names, rh, l1, l2⟩ := r
      obtain ⟨f, b, g', hf, hb, hbg, hg, _, _, _⟩ := ret_facts P hd hl
      refine ⟨e2, by simp, fun K c hc hm hK => ?_⟩
      rw [e1]
      exact (call_smax s h 0 b c f K _ hf hb hc hm (by omega)).2
  | callPass r dest args h s d a body md s1 hd hl _ ih =>
      intro funs n ns g P
      obtain ⟨v, names, rh, l1, l2⟩ := r
      obtain ⟨f, b, g', hf, hb, hbg, hg, P', _, _⟩ := ret_facts P hd hl
      have A := ih hk _ _ _ _ P'
      exact ⟨A.1, by simp, callee_bound hf hb hbg hg A⟩
  | callRet v names rh l1 l2 dest args h s d a body md s2 m hh xs k s3 hd hl h1 hs _ ih1 ih2 =>
      intro funs n ns g P
      obtain ⟨f, b, g', hf, hb, hbg, hg, P', G, _⟩ := ret_facts P hd hl
      have A := ih1 (by simp) _ _ _ _ P'
      obtain ⟨rfl, rfl⟩ := h1.popped hs
      have B := ih2 hk _ _ _ _ (P.step (h1.code (by simp)) A.1 rfl G)
      exact ⟨B.1.trans A.1, B.2.1, fun K c hc hm hK =>
        B.2.2 K c hc (callee_bound hf hb hbg hg A K c hc hm hK) hK⟩
  | callExc r dest args s d a body md s1 hd hl _ ih =>
      intro funs n ns g P
      obtain ⟨v, names, rh, l1, l2⟩ := r
      obtain ⟨f, b, g', hf, hb, hbg, hg, P', _, _⟩ := ret_facts P hd hl
      have A := ih hk _ _ _ _ P'
      exact ⟨A.1, by simp, callee_bound hf hb hbg hg A⟩
  | callHandle r dest args e q l3 l4 s d a body md s2 k s3 hd hl h1 _ ih1 ih2 =>
      intro funs n ns g P
      obtain ⟨v, names, rh, l1, l2⟩ := r
      obtain ⟨f, b, g', hf, hb, hbg, hg, P', _, G⟩ := ret_facts P hd hl
      have A := ih1 (by simp) _ _ _ _ P'
      obtain ⟨x1, x2⟩ := h1.handled
      have B := ih2 hk _ _ _ _ (P.step (h1.code (by simp)) A.1 x1 (G _ _ _ _ rfl))
      exact ⟨B.1.trans A.1, fun h => (B.2.1 h).trans x1, fun K c hc hm hK =>
        B.2.2 K c (by rw [x2]; exact hc) (callee_bound hf hb hbg hg A K c hc hm hK) hK⟩

/-- Body of a function run on its own graph: the bound of `full_call_graph`. -/
theorem depth_full {F : Code} {n x : Nat} {body : wordLang.prog} {md} {s s1 : Core} {k : Kind}
    (h : Ev body s k s1) (hk : k ≠ .err) (hF : Sub F s.code)
    (hl : sptree.lookup n F = some (x, body, md)) (hs : s.ls = sptree.lookup n s.ssz) (g : Nat)
    (hg : Le (max_depth s.ssz (full_call_graph n F)) g) :
    Good g s k s1 ∧ Le (sptree.lookup n s.ssz) g := by
  simp only [full_call_graph, hl, max_depth, le_MAX] at hg
  obtain ⟨g1, g2⟩ := hg
  rw [le_add] at g1
  obtain ⟨b, z, hb, hz, h1⟩ := g1
  cases hz
  have g3 : Le (sptree.lookup n s.ssz) g := by rw [hb, le_some]; exact h1
  refine ⟨depth (F := F) h hk F n [n] g ⟨fun _ _ h => h, hF, hs, by simp, by simp, ?_, ?_, g2⟩, g3⟩
  · intro y hy; rw [List.mem_singleton.1 hy]; exact ⟨_, hl⟩
  · exact mdg_cons _ _ _ _ _ _ _ _ _ _ hl g3 g2 (by simp [max_depth_graphs, le_some])

theorem full_lookup {F : Code} {d g : Nat} {ss : spt Nat} {x body md} {code : Code}
    (hF : Sub F code) (hl : sptree.lookup d code = some (x, body, md))
    (hg : Le (max_depth ss (full_call_graph d F)) g) : sptree.lookup d F = some (x, body, md) := by
  cases hf : sptree.lookup d F with
  | none => simp only [full_call_graph, hf, max_depth] at hg; exact absurd hg (le_none _)
  | some y => have e := hF _ _ hf; rw [hl] at e; exact e.symm

theorem Ev.skip {s s1 : Core} {k : Kind} (h : Ev .Skip s k s1) (hk : k ≠ .err) :
    s1.smax = s.smax := by
  cases h with
  | err => exact absurd rfl hk
  | same => rfl
  | stop _ _ _ e => exact e
  | ret => rfl
  | raise => rfl

theorem call_some_bound {F : Code} {v nm l1 l2 d args} {s s1 : Core} {k : Kind}
    (h : Ev (.Call (some (v, nm, .Skip, l1, l2)) (some d) args none) s k s1) (hk : k ≠ .err)
    (hF : Sub F s.code) {a c g K : Nat} (ha : s.ls = some a) (hc : stkSize s.stk = some c)
    (hg : Le (max_depth s.ssz (full_call_graph d F)) g) (hm : Le s.smax K) (hK : a + (c + g) ≤ K) :
    Le s1.smax K := by
  have body : ∀ {x b md s2 k'}, sptree.lookup d s.code = some (x, b, md) → k' ≠ .err →
      Ev b (callC (sptree.lookup d s.ssz) (pushC none s)) k' s2 → Le s2.smax K := by
    intro x b md s2 k' hl hk' e
    have A := depth_full e hk' hF (full_lookup hF hl hg) rfl g hg
    obtain ⟨G, u, hu, hug⟩ := A
    exact callee_bound (g := a + g) (s := s) (h := none) (f := a) (fr_none s.ls a ha) hu hug
      (Nat.le_refl _) G K c hc hm (by omega)
  cases h with
  | err => exact absurd rfl hk
  | same => exact hm
  | stop _ _ _ e => rw [e]; exact hm
  | ret => exact hm
  | raise => exact hm
  | callStop _ _ _ _ _ d' x b md _ hd hl e1 =>
    cases hd _ rfl
    have hf := full_lookup hF hl hg
    simp only [full_call_graph, hf, max_depth, le_MAX, le_add] at hg
    obtain ⟨⟨u, z, hu, hz, h1⟩, _⟩ := hg
    cases hz
    rw [e1]
    exact (call_smax s none 0 u c a K _ (fr_none _ _ ha) hu hc hm (by omega)).2
  | callPass _ _ _ _ _ d' x b md _ hd hl e => cases hd _ rfl; exact body hl hk e
  | callRet _ _ _ _ _ _ _ _ _ d' x b md s2 m hh xs _ _ hd hl e1 _ e2 =>
    cases hd _ rfl
    rw [e2.skip hk]
    exact body (k' := .ret) (s2 := s2) hl (by simp) e1
  | callExc _ _ _ _ d' x b md _ hd hl e => cases hd _ rfl; exact body hl hk e

theorem call_none_bound {F : Code} {d args} {s s1 : Core} {k : Kind}
    (h : Ev (.Call none (some d) args none) s k s1) (hk : k ≠ .err)
    (hF : Sub F s.code) {c g K : Nat} (hc : stkSize s.stk = some c)
    (hg : Le (max_depth s.ssz (full_call_graph d F)) g) (hm : Le s.smax K) (hK : c + g ≤ K) :
    Le s1.smax K := by
  cases h with
  | err => exact absurd rfl hk
  | same => exact hm
  | stop _ _ _ e => rw [e]; exact hm
  | ret => exact hm
  | raise => exact hm
  | tail _ _ _ _ d' x b md _ _ hd hl _ e =>
    cases hd _ rfl
    obtain ⟨G, u, hu, hug⟩ := depth_full e hk hF (full_lookup hF hl hg) rfl g hg
    refine G.2.2 K c hc ?_ hK
    simp only [callC, le_max, le_add]
    exact ⟨hm, c, u, hc, hu, by omega⟩

theorem kind_err {α : Type} {res : Option (wordSem.result α)} (h : res ≠ some wordSem.Error) :
    kind res ≠ .err := by
  intro e
  cases res with
  | none => cases e
  | some r => cases r <;> first | exact h rfl | cases e

end Aux.M12PartH
