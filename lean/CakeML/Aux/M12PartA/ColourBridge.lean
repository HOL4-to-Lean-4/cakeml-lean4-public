import CakeML.Aux.M12PartA.ColourSim
import CakeML.Aux.M12PartA.Trees

/-! Conversion between `Sim` and the statement form of the colouring theorems. `StEq` and
`Rel` unfold to the same propositions as the relations of the theory file. -/

set_option pp.maxSteps 300
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc

def StEq {α C F : Type} (s t : wordSem.state α C F) : Prop :=
  t.fp_regs = s.fp_regs ∧ t.store = s.store ∧ t.locals_size = s.locals_size ∧ t.stack = s.stack ∧
  t.stack_limit = s.stack_limit ∧ t.stack_max = s.stack_max ∧ t.stack_size = s.stack_size ∧
  t.memory = s.memory ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.gc_fun = s.gc_fun ∧
  t.handler = s.handler ∧ t.clock = s.clock ∧ t.code = s.code ∧ t.ffi = s.ffi ∧ t.be = s.be ∧ t.termdep = s.termdep
  ∧ t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle ∧ t.code_buffer = s.code_buffer ∧ t.data_buffer = s.data_buffer ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.ptr_eq_rel = s.ptr_eq_rel

theorem StEq.state {α C F : Type} {s t : wordSem.state α C F}
    (h : StEq s t) : t = {s with locals := t.locals, permute := t.permute} := by
  cases s; cases t
  simp only [StEq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩ := h
  subst_vars
  rfl

theorem StEq.mk' {α C F : Type} (s : wordSem.state α C F) (L : HOL.num_map (word_loc α))
    (P : Nat → Nat → Nat) : StEq s {s with locals := L, permute := P} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The conclusion of the colouring theorems. -/
def Concl {α C F : Type} (f : Nat → Nat) (live : HOL.num_set)
    (lt : List (HOL.num_set × HOL.num_set)) (p p' : wordLang.prog)
    (st cst : wordSem.state α C F) : Prop :=
  ∃ perm', (let q := evaluate (p, {st with permute := perm'})
    let res := q.1; let rst := q.2
    res = some .Error ∨ (let q' := evaluate (p', cst)
      let res' := q'.1; let rcst := q'.2
      res = res' ∧ StEq rst rcst ∧ Exit f live lt res rst.locals rcst.locals))

theorem Concl.of_sim {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog} {st cst : wordSem.state α C F}
    (hs : StEq st cst) (h : Sim f live lt p p' st cst.locals cst.permute) :
    Concl f live lt p p' st cst := by
  obtain ⟨perm,res,rst,he,hx⟩ := h
  refine ⟨perm,?_⟩
  rw [he]
  rcases hx with hx | ⟨L',P',he',hx⟩
  · exact Or.inl hx
  · right
    rw [hs.state, he']
    exact ⟨rfl,StEq.mk' _ _ _,hx⟩

theorem Concl.sim {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog} {st : wordSem.state α C F}
    {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (h : Concl f live lt p p' st {st with locals := L, permute := P}) :
    Sim f live lt p p' st L P := by
  obtain ⟨perm,h⟩ := h
  refine ⟨perm,_,_,rfl,?_⟩
  rcases h with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨(evaluate (p', {st with locals := L, permute := P})).2.locals,
      (evaluate (p', {st with locals := L, permute := P})).2.permute,?_,h3⟩
    exact Prod.ext h1.symm h2.state

/-- The environment-cutting lemma of the theory file, as a hypothesis. -/
def CutLemma (α : Type) : Prop :=
  ∀ (names : HOL.num_map Unit × HOL.num_map Unit) (sloc tloc x : HOL.num_map (word_loc α))
    (f : Nat → Nat),
    HOL.INJ f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) HOL.UNIV ∧
      cut_env names sloc = some x ∧
      Rel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) sloc tloc →
    ∃ y, cut_env (apply_nummaps_key f names) tloc = some y ∧
      sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧
      Rel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) x y ∧
      HOL.INJ f (sptree.domain x) HOL.UNIV ∧
      sptree.domain x = HOL.UNION (sptree.domain names.1) (sptree.domain names.2)

theorem Rel.all {α : Type} {f : Nat → Nat} {D : HOL.set Nat} {s t : HOL.num_map (word_loc α)}
    (h : Rel f D s t) (hd : ∀ n, sptree.domain s n → D n) : Rel f All s t :=
  fun n v _ hv => h n v (hd n ((Aux.mem_domain _ _).mpr ⟨v,hv⟩)) hv

theorem cut_both {α : Type} (H : CutLemma α) {f : Nat → Nat} {c : HOL.num_set × HOL.num_set}
    (hi : HOL.INJ f (HOL.UNION (sptree.domain c.1) (sptree.domain c.2)) HOL.UNIV)
    {s t x : HOL.num_map (word_loc α)} (hc : cut_env c s = some x)
    (hr : Rel f (HOL.UNION (sptree.domain c.1) (sptree.domain c.2)) s t) :
    ∃ y, cut_env (apply_nummaps_key f c) t = some y ∧ Rel f All x y ∧
      sptree.domain x = HOL.UNION (sptree.domain c.1) (sptree.domain c.2) := by
  obtain ⟨y,hy,_,hrel,_,hdx⟩ := H c s t x f ⟨hi,hc,hr⟩
  exact ⟨y,hy,hrel.all (fun n hn => by rw [← hdx]; exact hn),hdx⟩

theorem cut_one {α : Type} (H : CutLemma α) {f : Nat → Nat} {names : HOL.num_set}
    (hi : HOL.INJ f (sptree.domain names) HOL.UNIV)
    (s t x : HOL.num_map (word_loc α)) (hc : cut_env (names,HOL.LN) s = some x)
    (hr : Rel f (sptree.domain names) s t) :
    ∃ y, cut_env (apply_nummap_key f names,HOL.LN) t = some y ∧ Rel f All x y := by
  have hd : HOL.UNION (sptree.domain names) (sptree.domain (HOL.LN : HOL.num_set)) =
      sptree.domain names := by
    funext n
    apply propext
    constructor
    · rintro (h | h)
      · exact h
      · obtain ⟨v,hv⟩ := (Aux.mem_domain _ _).mp h
        rw [Aux.lookup_LN] at hv; cases hv
    · exact Or.inl
  obtain ⟨y,hy,hrel,_⟩ := cut_both H (c := (names,HOL.LN)) (by rw [hd]; exact hi) hc
    (by rw [hd]; exact hr)
  exact ⟨y,hy,hrel⟩

end Aux.M12PartA.ColourSim
