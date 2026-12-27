import CakeML.Aux.M20PartF.Trigger

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

open word_gcFunctions (word_gc_fun word_gc_fun_assum)

def noneStore (s : state α β γ) (w old : word α) :=
  FUPDATE_LIST s.store [(AllocSize,Word w),(NextFree,Word old),(TriggerGC,Word old),(EndOfHeap,Word old)]

theorem no_collection (s t : state α β γ) (w : word α) (r : Option (result α))
    (conf : data_to_word.config) (ha : alloc w s = (r,t))
    (he : r ≠ some .Error) (hf : s.gc_fun = word_gc_fun conf)
    (hk : conf.gc_kind = .None) :
    ∃ old, FLOOKUP s.store CurrHeap = some (Word old) ∧
      let s' := {s with regs := FEMPTY, store := noneStore s w old}
      (r,t) = if w = n2w 0 then (none,s') else (some (.Halt (Word (n2w 1))),empty_env s') := by
  unfold alloc at ha
  split at ha
  · cases ha; contradiction
  rename_i u hg
  unfold gc at hg
  split at hg <;> try contradiction
  split at hg <;> try contradiction
  rename_i roots enc
  simp only [set_store,hf,word_gc_fun,hk] at hg
  split at hg
  · contradiction
  rename_i wls mem st' hgc
  split at hgc <;> try contradiction
  rename_i hass
  cases hgc
  obtain ⟨st,hd,rfl⟩ := Option.map_eq_some_iff.mp hg
  simp only [set_store] at enc
  have hs := roundtrip _ _ _ _ _ enc hd
  rw [← hs, List.take_append_drop] at ha
  let st₀ := FUPDATE s.store (AllocSize, Word w)
  have hc : FDOM st₀ CurrHeap := hass.1 CurrHeap (Or.inr (Or.inl rfl))
  have hw : wordSem.isWord (FAPPLY st₀ CurrHeap) := hass.2.2.1
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hc
  have hv' : FAPPLY st₀ CurrHeap = v := by simp [FAPPLY,hv]
  rw [hv'] at hw
  cases v with
  | Loc => contradiction
  | Word old =>
    refine ⟨old, ?_, ?_⟩
    · simpa [st₀, FLOOKUP, FUPDATE] using hv
    rw [← ha]
    unfold st₀ at hv'
    simp only [hv', wordSem.theWord, has_space, FUPDATE_LIST, List.foldl_cons, List.foldl_nil,
      lookup_update, noneStore]
    by_cases h : w = n2w 0
    · subst w
      simp [w2n,n2w,hf]
    · have hn : w.toNat ≠ 0 := by
        intro h0
        apply h
        exact BitVec.eq_of_toNat_eq (by simp [h0,n2w])
      simp [w2n,h,hn,hf]

theorem no_gc_code (aw : asm.arch_width) (conf : data_to_word.config) (s : state α β γ)
    (w old : word α) (hk : conf.gc_kind = .None) (hu : s.use_store = true)
    (h1 : FLOOKUP s.regs 1 = some (Word w)) (hc : FLOOKUP s.store CurrHeap = some (Word old)) :
    let s' := {s with regs := FUPDATE s.regs (2, Word old), store := noneStore s w old}
    evaluate (word_gc_code aw conf, s) =
      if w = n2w 0 then (none,s') else (some (.Halt (Word (n2w 1))),empty_env s') := by
  have h : (i2w 1 : word α) = n2w 1 := i2w_nat 1
  simp [word_gc_code,hk,list_Seq,const_inst,evaluate,fix_clock,inst,assign,word_exp,
    get_var,set_var,set_store,set_word,get_var_imm,lookup_update,h1,hc,hu,h,wordSem.word_cmp,
    noneStore,FUPDATE_LIST,empty_env]

theorem empty_sub {X Y : Type} [Nonempty Y] (l : fmap X Y) : SUBMAP FEMPTY l := by
  simp [SUBMAP,FDOM,FEMPTY]

end Aux.M20PartF
