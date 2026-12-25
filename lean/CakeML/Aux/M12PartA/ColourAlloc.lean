import CakeML.Aux.M12PartA.ColourFrame

/-! Colouring of `Alloc`. -/

set_option pp.maxSteps 60
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc wordProps

variable {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
  {lt : List (HOL.num_set × HOL.num_set)} {bits : Nat}

theorem sim_Alloc (H1 : CutsLemma α) (H2 : PermLemma α) (H3 : KeysLemma α) {n : Nat}
    {c : cutsets} {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (h : Hyp bits f (.Alloc n c) live lt st L) :
    Sim f live lt (.Alloc n c) (apply_colour f (.Alloc n c)) st L P := by
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  have hsub : ∀ k, HOL.UNION (sptree.domain c.1) (sptree.domain c.2) k →
      sptree.domain (get_live bits (.Alloc n c) live lt) k := by
    intro k hk; simp only [get_live,domI,domU]; exact Or.inr hk
  cases h1 : get_var n st with
  | none =>
      have h1p : get_var n {st with permute := P} = none := h1
      exact error_left P (by rw [evaluate]; simp only [h1p])
  | some a =>
  cases a with
  | Loc l1 l2 =>
      have h1p : get_var n {st with permute := P} = some (.Loc l1 l2) := h1
      exact error_left P (by rw [evaluate]; simp only [h1p])
  | Word w =>
  have h1p : ∀ perm, get_var n {st with permute := perm} = some (.Word w) := fun _ => h1
  have h1' : get_var (f n) {st with locals := L, permute := P} = some (.Word w) :=
    gv h.hr (by simp only [get_live,domI]; simp) h1
  cases hc : cut_envs c st.locals with
  | none => exact error_left P (by rw [evaluate]; simp only [h1p,alloc,hc])
  | some q =>
  obtain ⟨x1,x2⟩ := q
  obtain ⟨y1,y2,e,m,hc',hperm,hy2,hrel,hx1,hek,hx2,_⟩ :=
    cut_frames H1 H2 H3 (inj_univ h.hl hsub) hc (h.hr.mono hsub) P
  obtain ⟨perm,hx2'⟩ := hperm m
  let S : state α C F := {st with
    stack := .StackFrame st.locals_size (sptree.toAList x1) e none :: st.stack,
    stack_max := HOL.OPTION_MAP2 max st.stack_max
      (stack_size (.StackFrame st.locals_size (sptree.toAList x1) e none :: st.stack)),
    permute := m, store := HOL.FUPDATE st.store (stackLang.store_name.AllocSize,.Word w)}
  have hS : push_env (x1,x2) none (set_store stackLang.store_name.AllocSize (.Word w)
      {st with permute := perm}) = S := by
    simp only [push_env,set_store,hx2',Option.map_none,S]
  have hT : push_env (y1,y2) none (set_store stackLang.store_name.AllocSize (.Word w)
      {st with locals := L, permute := P}) = {S with
        stack := .StackFrame st.locals_size (sptree.toAList y1) (e.map (mk f)) none :: st.stack,
        locals := L} := by
    simp only [push_env,set_store,hy2,Option.map_none,S]
    rfl
  cases hg : gc S with
  | none =>
      exact error_left perm (by rw [evaluate]; simp only [h1p,alloc,hc,hS,hg])
  | some s1 =>
  have hk := gc_s_key_eq S s1 hg
  obtain ⟨zl,z,hg',hv,hkz⟩ := gc_s_val_eq_word_state S s1 L
    (.StackFrame st.locals_size (sptree.toAList y1) (e.map (mk f)) none :: st.stack)
    ⟨⟨⟨(mk_vals e).symm,rfl,rfl⟩,val_refl _⟩,hg⟩
  obtain ⟨l,rest,hs1,rfl,hl⟩ := frames_back hk (key_symm hkz) hv
  have hp : pop_env s1 = some {s1 with locals := restored l x1, stack := rest, locals_size := st.locals_size} := by
    simp only [pop_env,hs1,restored]
  have hp' : pop_env {s1 with stack := .StackFrame st.locals_size (sptree.toAList y1) (l.map (mk f)) none :: rest, locals := zl} =
      some {s1 with locals := restored (l.map (mk f)) y1, stack := rest, locals_size := st.locals_size} := by
    simp only [pop_env,restored]
  have hrr : Rel f All (restored l x1) (restored (l.map (mk f)) y1) := by
    refine restored_rel ?_ hrel
    intro a b ha hb
    refine h.hl a b (hsub a ?_) (hsub b ?_)
    · rw [hl,hek,hx1] at ha; exact ha.symm
    · rw [hl,hek,hx1] at hb; exact hb.symm
  let t : state α C F :=
    {s1 with locals := restored l x1, stack := rest, locals_size := st.locals_size}
  let t' : state α C F :=
    {s1 with locals := restored (l.map (mk f)) y1, stack := rest, locals_size := st.locals_size}
  have hgs' : get_store stackLang.store_name.AllocSize t' =
      get_store stackLang.store_name.AllocSize t := rfl
  have hhs' : ∀ v : word_loc α, has_space v t' = has_space v t := fun _ => rfl
  cases hgs : get_store stackLang.store_name.AllocSize t with
  | none =>
      exact error_left perm (by rw [evaluate]; simp only [h1p,alloc,hc,hS,hg,hp,hgs,t])
  | some v =>
  rw [hgs] at hgs'
  cases hhs : has_space v t with
  | none =>
      exact error_left perm (by rw [evaluate]; simp only [h1p,alloc,hc,hS,hg,hp,hgs,hhs,t])
  | some b =>
  have hhs2 := hhs' v
  rw [hhs] at hhs2
  by_cases hb : b
  · refine ⟨perm,none,t,?_,Or.inr ⟨t'.locals,t'.permute,?_,hrr.to⟩⟩
    · rw [evaluate]; simp only [h1p,alloc,hc,hS,hg,hp,hgs,hhs,hb,if_true,t]
    · rw [evaluate]; simp only [h1',alloc,hc',hT,hg',hp',hgs',hhs2,hb,if_true,t,t']
  · refine ⟨perm,some .NotEnoughSpace,flush_state True t,?_,Or.inr ⟨HOL.LN,t'.permute,?_,?_⟩⟩
    · rw [evaluate]; simp only [h1p,alloc,hc,hS,hg,hp,hgs,hhs,hb,if_false,t]
    · rw [evaluate]
      simp only [h1',alloc,hc',hT,hg',hp',hgs',hhs2,hb,if_false,t,t',flush_state,if_true]
    · simp only [flush_state,if_true]; exact rfl

end Aux.M12PartA.ColourSim
