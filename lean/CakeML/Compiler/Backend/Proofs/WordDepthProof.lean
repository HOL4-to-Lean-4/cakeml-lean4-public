import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordDepth
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Aux.M12PartH.Depth

open Classical
noncomputable section
namespace Aux.M12PartH
open HOL word_depth backendProps

theorem max_mono (x y u v : Option Nat) (hxu : option_le x u) (hyv : option_le y v) :
    option_le (OPTION_MAP2 MAX x y) (OPTION_MAP2 MAX u v) := by
  exact (option_le_max _ _ _).2
    ⟨(option_le_max_right _ _ _).2 (Or.inl hxu),
      (option_le_max_right _ _ _).2 (Or.inr hyv)⟩

end Aux.M12PartH

namespace word_depthProof
open HOL wordLang wordSem wordProps word_depth backendProps
/- HOL4: option_le x (OPTION_MAP2 MAX m x) /\ option_le x (OPTION_MAP2 MAX x m) -/
theorem option_le_X_MAX_X (x m : Option Nat) :
    option_le x (OPTION_MAP2 MAX m x) ∧ option_le x (OPTION_MAP2 MAX x m) := by
  cases x <;> cases m <;> simp [option_le, OPTION_MAP2, MAX]
  split <;> split <;> omega
/- HOL4: OPTION_MAP2 MAX x x = x -/
theorem OPTION_MAP2_MAX_IDEMPOT (x : Option Nat) : OPTION_MAP2 MAX x x = x := by
  cases x <;> simp [OPTION_MAP2, MAX]
/- HOL4: OPTION_MAP2 (+) x (SOME 0n) = x /\ OPTION_MAP2 MAX x (SOME 0n) = x -/
theorem OPTION_MAP2_SOME_0 (x : Option Nat) :
    OPTION_MAP2 (· + ·) x (some 0) = x ∧ OPTION_MAP2 MAX x (some 0) = x := by
  cases x <;> simp [OPTION_MAP2, MAX]
/- HOL4: ∀t1 t2. max_depth s (mk_Branch t1 t2) = max_depth s (Branch t1 t2) -/
theorem max_depth_mk_Branch (s : spt Nat) (t1 t2 : call_tree) :
    max_depth s (mk_Branch t1 t2) = max_depth s (.Branch t1 t2) := by
  unfold mk_Branch
  split
  · rename_i h
    subst t2
    exact (OPTION_MAP2_MAX_IDEMPOT _).symm
  · split
    · rename_i h
      subst t1
      simp only [max_depth]
      cases max_depth s t2 <;> simp [OPTION_MAP2, MAX]
    · split
      · rename_i h
        subst t2
        simpa only [max_depth] using (OPTION_MAP2_SOME_0 (max_depth s t1)).2.symm
      · split
        · rename_i h
          subst t1
          simp [max_depth, OPTION_MAP2]
        · split
          · rename_i h
            subst t2
            simp only [max_depth]
            cases max_depth s t1 <;> rfl
          · rfl
/- HOL4: ∀ns name y. MEM name ns ∧ lookup name code = SOME y ⇒
    option_le (max_depth_graphs ss [name] xs funs code) (max_depth_graphs ss ns xs funs code) -/
theorem MEM_max_depth_graphs {α β γ : Type} (ss : spt Nat) (xs ns : List Nat)
    (funs : spt (Nat × wordLang.prog × α)) (code : spt (β × wordLang.prog × γ))
    (name : Nat) (y : β × wordLang.prog × γ) :
    MEM name ns ∧ sptree.lookup name code = some y →
    option_le (max_depth_graphs ss [name] xs funs code) (max_depth_graphs ss ns xs funs code) := by
  rintro ⟨hm, hl⟩
  rw [Aux.M12PartH.option_le_iff]
  intro g hg
  obtain ⟨x, body, md⟩ := y
  have h := Aux.M12PartH.mdg_mem ss funs code ns xs g name x body md hm hl hg
  exact Aux.M12PartH.mdg_cons ss funs code [] xs g name x body md hl h.1 h.2
    ((Aux.M12PartH.le_some 0 g).2 (Nat.zero_le _))
/- HOL4: ∀funs h ns1 t x1 ns2. set ns2 ⊆ set ns1 ∧ LENGTH ns2 ≤ LENGTH ns1 ⇒
    option_le (max_depth ss (call_graph funs h ns1 t x1)) (max_depth ss (call_graph funs h ns2 t x1)) -/
theorem option_le_max_depth_graph {α : Type} (ss : spt Nat)
    (funs : spt (Nat × wordLang.prog × α)) (h : Nat) (ns1 ns2 : List Nat)
    (t : Nat) (x1 : wordLang.prog) :
    SUBSET (HOL.LIST_TO_SET ns2) (HOL.LIST_TO_SET ns1) ∧ LENGTH ns2 ≤ LENGTH ns1 →
      option_le (max_depth ss (call_graph funs h ns1 t x1)) (max_depth ss (call_graph funs h ns2 t x1)) := by
  rintro ⟨hs, hl⟩
  rw [Aux.M12PartH.option_le_iff]
  intro g hg
  exact Aux.M12PartH.cg_mono ss t funs h ns1 x1 ns2 g hs hl hg
/- HOL4: ∀ns ns1 ns2. set ns2 ⊆ set ns1 ∧ LENGTH ns2 ≤ LENGTH ns1 ⇒
    option_le (max_depth_graphs ss ns ns1 funs funs2) (max_depth_graphs ss ns ns2 funs funs2) -/
theorem option_le_max_depth_graphs {α β γ : Type} (ss : spt Nat) (ns ns1 ns2 : List Nat)
    (funs : spt (Nat × wordLang.prog × α)) (funs2 : spt (β × wordLang.prog × γ)) :
    SUBSET (HOL.LIST_TO_SET ns2) (HOL.LIST_TO_SET ns1) ∧ LENGTH ns2 ≤ LENGTH ns1 →
      option_le (max_depth_graphs ss ns ns1 funs funs2) (max_depth_graphs ss ns ns2 funs funs2) := by
  rintro ⟨hs, hl⟩
  rw [Aux.M12PartH.option_le_iff]
  intro g hg
  exact Aux.M12PartH.mdg_mono ss funs funs2 ns ns1 ns2 g hs hl hg
/- HOL4: ∀prog s res s1 funs n ns funs2. evaluate (prog,s) = (res,s1) ∧ ... -/
theorem max_depth_call_graph_lemma {α C F β D G : Type}
    (prog : wordLang.prog) (s : wordSem.state α C F) (res : Option (wordSem.result α))
    (s1 : wordSem.state α C F) (funs : spt (Nat × wordLang.prog × backend_common.metadata)) (n : Nat) (ns : List Nat)
    (funs2 : spt (Nat × wordLang.prog × backend_common.metadata)) :
    wordSem.evaluate (prog,s) = (res,s1) ∧ sptree.subspt funs funs2 ∧ sptree.subspt funs2 s.code ∧
    s.locals_size = sptree.lookup n s.stack_size ∧ res ≠ some wordSem.Error ∧ MEM n ns ∧
    ALL_DISTINCT ns ∧ SUBSET (HOL.LIST_TO_SET ns) (sptree.domain funs2) →
    option_le s1.stack_max
      (OPTION_MAP2 MAX s.stack_max
        (OPTION_MAP2 (· + ·) (wordSem.stack_size s.stack)
          (OPTION_MAP2 MAX (max_depth_graphs s.stack_size ns ns funs funs2)
            (max_depth s.stack_size (call_graph funs n ns (sptree.size funs2) prog))))) ∧
    (max_depth_graphs s.stack_size ns ns funs funs2 ≠ none ∧
      max_depth s.stack_size (call_graph funs n ns (sptree.size funs2) prog) ≠ none →
      s1.stack_size = s.stack_size ∧
      (res = none ∨ (∃ k, res = some (.Break k)) ∨ (∃ k, res = some (.Continue k)) →
        s1.locals_size = s.locals_size)) := by
  rintro ⟨he, h1, h2, h3, hr, hn, hd, hs⟩
  have E := Aux.M12PartH.evaluate_Ev (prog, s) res s1 he
  have key : ∀ g, Aux.M12PartH.Le (max_depth_graphs s.stack_size ns ns funs funs2) g →
      Aux.M12PartH.Le (max_depth s.stack_size (call_graph funs n ns (sptree.size funs2) prog)) g →
      Aux.M12PartH.Good g (Aux.M12PartH.core s) (Aux.M12PartH.kind res) (Aux.M12PartH.core s1) :=
    fun g hM hG => Aux.M12PartH.depth (F := funs2) E (Aux.M12PartH.kind_err hr) funs n ns g
      ⟨Aux.M12PartH.sub_of_subspt h1, Aux.M12PartH.sub_of_subspt h2, h3, hn,
        (Aux.ALL_DISTINCT_iff _).1 hd, fun x hx => (Aux.domain_iff funs2 x).1 (hs x hx), hM, hG⟩
  constructor
  · rw [Aux.M12PartH.option_le_iff]
    intro K hK
    rw [Aux.M12PartH.le_MAX, Aux.M12PartH.le_add] at hK
    obtain ⟨hm, c, g, hc, hg, hK⟩ := hK
    have hg' : Aux.M12PartH.Le (OPTION_MAP2 MAX (max_depth_graphs s.stack_size ns ns funs funs2)
        (max_depth s.stack_size (call_graph funs n ns (sptree.size funs2) prog))) g :=
      ⟨g, hg, Nat.le_refl _⟩
    rw [Aux.M12PartH.le_MAX] at hg'
    rw [Aux.M12PartH.stack_size_shp] at hc
    exact (key g hg'.1 hg'.2).2.2 K c hc hm hK
  · rintro ⟨hM, hG⟩
    obtain ⟨m, hM⟩ := Option.ne_none_iff_exists'.1 hM
    obtain ⟨g, hG⟩ := Option.ne_none_iff_exists'.1 hG
    have A := key (max m g) ⟨m, hM, Nat.le_max_left _ _⟩ ⟨g, hG, Nat.le_max_right _ _⟩
    refine ⟨A.1, fun h => A.2.1 ?_⟩
    rcases h with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rfl
/- HOL4: ∀prog s res s1 funs n a md. evaluate (prog,s) = (res,s1) ∧ ... -/
theorem max_depth_call_graph {α C F β : Type} (prog : wordLang.prog) (s : wordSem.state α C F)
    (res : Option (wordSem.result α)) (s1 : wordSem.state α C F)
    (funs : spt (Nat × wordLang.prog × backend_common.metadata)) (n a : Nat) (md : backend_common.metadata) :
    wordSem.evaluate (prog,s) = (res,s1) ∧ sptree.subspt funs s.code ∧
    sptree.lookup n funs = some (a,prog,md) ∧ s.locals_size = sptree.lookup n s.stack_size ∧
    res ≠ some wordSem.Error →
    option_le s1.stack_max
      (OPTION_MAP2 MAX s.stack_max
        (OPTION_MAP2 (· + ·) (wordSem.stack_size s.stack) (max_depth s.stack_size (full_call_graph n funs)))) := by
  rintro ⟨he, h1, hl, h3, hr⟩
  have E := Aux.M12PartH.evaluate_Ev (prog, s) res s1 he
  rw [Aux.M12PartH.option_le_iff]
  intro K hK
  rw [Aux.M12PartH.le_MAX, Aux.M12PartH.le_add] at hK
  obtain ⟨hm, c, g, hc, hg, hK⟩ := hK
  rw [Aux.M12PartH.stack_size_shp] at hc
  exact (Aux.M12PartH.depth_full E (Aux.M12PartH.kind_err hr) (Aux.M12PartH.sub_of_subspt h1) hl h3 g
    ⟨g, hg, Nat.le_refl _⟩).1.2.2 K c hc hm hK
/- HOL4: evaluate (Call (SOME (n1,n2,Skip,n3,n4)) (SOME dest) args NONE,s) = ... -/
theorem max_depth_Call_SOME {α C F β : Type} (s : wordSem.state α C F)
    (res : Option (wordSem.result α)) (s1 : wordSem.state α C F)
    (funs : spt (Nat × wordLang.prog × backend_common.metadata)) (n1 : List Nat) (n2 : wordLang.cutsets)
    (n3 n4 dest : Nat) (args : List Nat) :
    wordSem.evaluate (.Call (some (n1,n2,.Skip,n3,n4)) (some dest) args none,s) = (res,s1) ∧
    res ≠ some wordSem.Error ∧ sptree.subspt funs s.code →
    option_le s1.stack_max
      (OPTION_MAP2 MAX s.stack_max
        (OPTION_MAP2 (· + ·) s.locals_size
          (OPTION_MAP2 (· + ·) (wordSem.stack_size s.stack)
            (max_depth s.stack_size (full_call_graph dest funs))))) := by
  rintro ⟨he, hr, h1⟩
  have E := Aux.M12PartH.evaluate_Ev _ res s1 he
  rw [Aux.M12PartH.option_le_iff]
  intro K hK
  rw [Aux.M12PartH.le_MAX, Aux.M12PartH.le_add] at hK
  obtain ⟨hm, a, b, ha, hb, hK⟩ := hK
  rw [Aux.M12PartH.add_eq] at hb
  obtain ⟨c, g, hc, hg, rfl⟩ := hb
  rw [Aux.M12PartH.stack_size_shp] at hc
  exact Aux.M12PartH.call_some_bound E (Aux.M12PartH.kind_err hr) (Aux.M12PartH.sub_of_subspt h1) ha hc
    ⟨g, hg, Nat.le_refl _⟩ hm hK
/- HOL4: evaluate (Call NONE (SOME dest) args NONE,s) = ... -/
theorem max_depth_Call_NONE {α C F β : Type} (s : wordSem.state α C F)
    (res : Option (wordSem.result α)) (s1 : wordSem.state α C F)
    (funs : spt (Nat × wordLang.prog × backend_common.metadata)) (dest : Nat) (args : List Nat) :
    wordSem.evaluate (.Call none (some dest) args none,s) = (res,s1) ∧
    res ≠ some wordSem.Error ∧ sptree.subspt funs s.code →
    option_le s1.stack_max
      (OPTION_MAP2 MAX s.stack_max
        (OPTION_MAP2 (· + ·) (wordSem.stack_size s.stack)
          (max_depth s.stack_size (full_call_graph dest funs)))) := by
  rintro ⟨he, hr, h1⟩
  have E := Aux.M12PartH.evaluate_Ev _ res s1 he
  rw [Aux.M12PartH.option_le_iff]
  intro K hK
  rw [Aux.M12PartH.le_MAX, Aux.M12PartH.le_add] at hK
  obtain ⟨hm, c, g, hc, hg, hK⟩ := hK
  rw [Aux.M12PartH.stack_size_shp] at hc
  exact Aux.M12PartH.call_none_bound E (Aux.M12PartH.kind_err hr) (Aux.M12PartH.sub_of_subspt h1) hc
    ⟨g, hg, Nat.le_refl _⟩ hm hK
/- HOL4: ∀name ns funs y.
    ¬MEM name ns ∧ set ns ⊆ domain funs ∧ ALL_DISTINCT ns ∧ lookup name funs = SOME y ⇒
    LENGTH ns < size funs -/
theorem LENGTH_LESS_size {α : Type} (name : Nat) (ns : List Nat)
    (funs : spt α) (y : α) :
    ¬ MEM name ns ∧ SUBSET (HOL.LIST_TO_SET ns) (sptree.domain funs) ∧
      ALL_DISTINCT ns ∧ sptree.lookup name funs = some y →
      LENGTH ns < sptree.size funs := by
  rintro ⟨hname, hsub, hdist, hlookup⟩
  have hnodup : (name :: ns).Nodup := by
    rw [Aux.ALL_DISTINCT_iff] at hdist
    simp [List.nodup_cons, hname, hdist]
  have hmem : ∀ x, x ∈ name :: ns →
      x ∈ (HOL.MAP Prod.fst (sptree.toAList funs)) := by
    intro x hx
    have hdom : x ∈ sptree.domain funs := by
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst x
        exact (Aux.domain_iff funs name).2 ⟨y, hlookup⟩
      · exact hsub x hx
    exact (misc.toAList_domain funs x).2 hdom
  have hlen := Aux.length_le_of_nodup_subset hnodup hmem
  have hmaplen : (HOL.MAP Prod.fst (sptree.toAList funs)).length = sptree.size funs := by
    simp [HOL.MAP, Aux.M12PartH.length_toAList]
  rw [hmaplen] at hlen
  have hlen' : (name :: ns).length ≤ sptree.size funs := by
    exact hlen
  simp only [List.length_cons] at hlen'
  have hstrict : ns.length < sptree.size funs := by omega
  simpa [HOL.LENGTH] using hstrict

end word_depthProof
