import CakeML.Aux.M20PartM.Preserve
import CakeML.Aux.M20PartM.Init
import CakeML.Aux.PartA.Spt

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab
open misc (tlookup good_dimindex)
open stackLang (prog gc_stub_location)
open sptree (lookup domain fromAList)
open backend_common (metadata stack_num_stubs)
open bvl_to_bvi (InitGlobals_location)
open asm (arch_width arch_width_bits)
open stack_removeProof (make_init_opt make_init_any)
open stackSem (semantics)
open ffi (Fail)
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
variable {α β γ : Type}

theorem widthNonempty (gd : good_dimindex α) : Nonempty α := by
  apply Classical.byContradiction
  intro h
  have hc : dimindex α = 1 := by
    unfold dimindex
    split
    · rename_i hf
      have ex : ∃ n, ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, UNIV x ↔ x ∈ l) ∧ l.length = n :=
        ⟨0,[],trivial,fun x => (h ⟨x⟩).elim,rfl⟩
      have cr := Classical.epsilon_spec ex
      unfold CARD
      rw [if_pos hf]
      obtain ⟨_|⟨a,as⟩,_,_,he⟩ := cr
      · rw [← he]
        rfl
      · exact (h ⟨a⟩).elim
    · rfl
  rcases gd with g | g <;> omega

theorem lookupMem {ps : List (Nat × α)} {i : Nat} {v : α}
    (h : ALOOKUP ps i = some v) : (i,v) ∈ ps := by
  induction ps with
  | nil => cases h
  | cons a ps ih =>
    obtain ⟨k,y⟩ := a
    rw [ALOOKUP] at h
    split at h
    · cases h
      subst k
      exact .head _
    · exact .tail _ (ih h)

theorem domains (ps : List (Nat × α)) : domain (fromAList ps) = LIST_TO_SET (MAP Prod.fst ps) := by
  funext i
  rw [Aux.domain_iff]
  simp only [Aux.lookup_fromAList, LIST_TO_SET, MAP]
  induction ps with
  | nil => simp [ALOOKUP]
  | cons a ps ih =>
    obtain ⟨k,v⟩ := a
    by_cases h : k = i <;> simp [ALOOKUP,h,ih,Ne.symm]

def ready (k : Nat) (ps : Program) :=
  ALL_DISTINCT (MAP Prod.fst ps) ∧
  EVERY (fun x => stack_num_stubs ≤ x.1 ∧ alloc_arg x.2.1) ps ∧
  EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) ps) ∧
  EVERY (fun p => reg_bound p k) (MAP (Prod.fst ∘ Prod.snd) ps) ∧ EVERY valid ps

def args (f : spt Nat) (p : prog) :=
  call_args p (tlookup f 1) (tlookup f 2) (tlookup f 3) (tlookup f 4) (tlookup f 0)

variable (aw : arch_width) (dc : data_to_word.config) (gen j : Prop) (off : Int × Int)
    (mh k : Nat) (f : spt Nat) (ps : Program)

theorem fresh (h : ready k ps) :
    EVERY (fun n => n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location) (MAP Prod.fst ps) := by
  rw [everyMem]
  intro n hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  have a := ((everyMem ..).mp h.2.1 x hx).1
  unfold gc_stub_location stack_num_stubs at *
  omega

theorem regBounds (hk : 10 ≤ k) (h : ready k ps) :
    EVERY (fun x => reg_bound x.2.1 k ∧ stack_num_stubs ≤ x.1 + 1)
      (stack_alloc.compile aw dc ps) := by
  have a := stack_allocProof.stack_alloc_reg_bound k ps aw dc ⟨hk,h.2.2.2.1⟩
  rw [everyMem]
  intro x hx
  refine ⟨(everyMem ..).mp a _ (List.mem_map_of_mem hx),?_⟩
  rcases List.mem_append.mp hx with hg | hg
  · simp only [stack_alloc.stubs,List.mem_singleton] at hg
    subst x
    exact Nat.le_refl _
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    exact Nat.le.step ((everyMem ..).mp h.2.1 _ hv).1

theorem rawReady (h : ready k ps) : ready k (stack_rawcall.compile ps) := by
  unfold ready
  rw [stack_rawcallProof.MAP_FST_compile, stack_rawcallProof.stack_alloc_call_args,
    stack_rawcallProof.stack_rawcall_reg_bound]
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2.1,?_⟩
  all_goals
    rw [everyMem]
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  · obtain ⟨b,a⟩ := (everyMem ..).mp h.2.1 _ hv
    refine ⟨b,?_⟩
    exact (stack_rawcallProof.call_arg_comp _ _).2.symm ▸ a
  · exact validRaw _ _ ((everyMem ..).mp h.2.2.2.2 _ hv)

theorem allArgs (h : ready k ps) :
    EVERY (args f) (MAP (Prod.fst ∘ Prod.snd) (stack_names.compile f
      (stack_remove.compile aw j off gen mh k InitGlobals_location (stack_alloc.compile aw dc ps)))) := by
  apply stack_namesProof.stack_names_call_args _ _ _ ⟨rfl,?_⟩
  apply stack_removeProof.stack_remove_call_args _ _ _ _ _ _ _ _ _ ⟨rfl,?_⟩
  exact stack_allocProof.stack_alloc_call_args _ _ _ h.2.2.1

theorem stageFacts (h : ready k ps) :
    EVERY (fun x => args f x.2.1 ∧ valid x) (stages aw f j off k ps) ∧
    ALL_DISTINCT (MAP Prod.fst (stages aw f j off k ps)) := by
  constructor
  · rw [everyMem]
    intro x hx
    refine ⟨?_,(everyMem ..).mp (validStages _ _ _ _ _ _ h.2.2.2.2) _ hx⟩
    have a := allArgs aw (ARB : data_to_word.config) False j off 0 k f ps h
    apply (everyMem ..).mp a
    apply List.mem_map.mpr
    refine ⟨x,?_,rfl⟩
    obtain ⟨_,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ hv)))
  · simp only [stages, stack_names.compile, MAP, List.map_map]
    exact h.1

theorem startPC :
    labSem.loc_to_pc 0 0 (MAP prog_to_section (stack_names.compile f
      (stack_remove.compile aw j off gen mh k InitGlobals_location ps))) = some 0 := by
  simp only [stack_remove.compile, stack_remove.init_stubs, List.cons_append, stack_names.compile,
    MAP, List.map_cons, stack_names.prog_comp, prog_to_section]
  rw [labSem.loc_to_pc.eq_def]
  dsimp only
  rw [if_pos ⟨rfl,rfl⟩]

theorem inverse {g : Nat → Nat} (b : BIJ g UNIV UNIV) (i : Nat) :
    LINV g UNIV (g i) = i := by
  have h : IMAGE g UNIV (g i) := ⟨i,rfl,trivial⟩
  unfold LINV LINV_OPT
  rw [if_pos h, THE]
  exact b.1.2 _ _ trivial trivial (Classical.epsilon_spec
    (show ∃ x, UNIV x ∧ g x = g i from ⟨i,trivial,rfl⟩)).2

theorem regMap {δ : Type} [Nonempty δ] {g : Nat → Nat} (b : BIJ g UNIV UNIV)
    (regs : Nat → δ) (i : Nat) (hi : i ∈ [2,3,4]) :
    FLOOKUP (MAP_KEYS (LINV g UNIV)
      (FUPDATE_LIST FEMPTY (MAP (fun r => (r,regs r)) (MAP g [2,3,4])))) i = some (regs (g i)) := by
  let fm := FUPDATE_LIST FEMPTY (MAP (fun r => (r,regs r)) (MAP g [2,3,4]))
  have hg : fm.look (g i) = some (regs (g i)) := by
    simp only [fm, FUPDATE_LIST, MAP, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, FUPDATE, FEMPTY]
    simp at hi
    grind
  have inj : INJ (LINV g UNIV) (FDOM fm) UNIV := by
    refine ⟨fun _ _ => trivial,?_⟩
    intro x y _ _ he
    obtain ⟨a,_,rfl⟩ := b.2.2 x trivial
    obtain ⟨z,_,rfl⟩ := b.2.2 y trivial
    rw [inverse b, inverse b] at he
    rw [he]
  have hd : FDOM fm (g i) := by simp [FDOM,hg]
  have im : IMAGE (LINV g UNIV) (FDOM fm) i := ⟨g i,(inverse b i).symm,hd⟩
  have ex : ∃ x, FDOM fm x ∧ LINV g UNIV x = i := ⟨g i,hd,inverse b i⟩
  have he := Classical.epsilon_spec ex
  have eq := inj.2 _ _ he.1 hd (he.2.trans (inverse b i).symm)
  change FLOOKUP (MAP_KEYS _ fm) _ = _
  simp only [FLOOKUP, MAP_KEYS, if_pos im, if_pos inj, eq, FAPPLY, hg]

theorem saved {g : Nat → Nat} {save : Nat → Prop} (b : BIJ g UNIV UNIV)
    (hs : EVERY (fun r => IN (g (r+k-2)) save) [2,3,4]) :
    SUBSET (INSERT k (INSERT (k+1) (INSERT (k+2) EMPTY))) (IMAGE (LINV g UNIV) save) := by
  intro i hi
  refine ⟨g i,(inverse b i).symm,?_⟩
  simp only [INSERT, EMPTY] at hi
  rcases hi with h|h|h|h
  · rw [show i = 2+k-2 by omega]
    exact hs.1
  · rw [show i = 3+k-2 by omega]
    exact hs.2.1
  · rw [show i = 4+k-2 by omega]
    exact hs.2.2.1
  · contradiction

end Aux.M20PartM
