import CakeML.Aux.M19PartN.Tail

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception Word word_loc)
open dataSem (v)
open data_to_word (config comp adjust_var adjust_sets)
open data_to_word_gcProof
open backendProps (option_le)
open sptree (lookup)
open Aux.M12PartC (ev_Seq ev_If evaluate_ck ev_Call_none ev_Call_some)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]
variable {c : config} {s u : dataSem.state C F} {t z : wordSem.state A C F}
  {n l i j : Nat} {ls : List (Nat × Nat)} {r : DR}
  {p : wordLang.prog} {q : Option (wordSem.result A)}

open data_to_word (SilentFFI list_Seq)
open data_to_word_assign_memProof (cut_env_idempotent evaluate_SilentFFI_3)
open stackLang (TriggerGC NextFree)

def CutSpec (A C F : Type) [Nonempty A] [Nonempty C] [Nonempty F] :=
  ∀ (t : wordSem.state A C F) (s : dataSem.state C F) ls j i names c env,
    state_rel c i j s t none ls ∧ dataSem.cut_env names s.locals = some env →
    ∃ y, wordSem.cut_env (adjust_sets names) t.locals = some y ∧
      state_rel c i j {s with locals := env} t none ls ∧
      state_rel c i j {s with locals := env} {t with locals := y} none ls

def SizeSpec (A : Type) [Nonempty A] := ∀ k,
  (i2w (if k * (dimindex A / 8) < dimword A then int_of_num (k * (dimindex A / 8)) else -int_of_num 1) :
    word A) = alloc_size k

theorem silent {names : spt Unit} {env : spt v} (cut : CutSpec A C F)
    (h : state_rel c i j s t none ls) (hp : ptr_eq_link c s t)
    (e : dataSem.cut_env names s.locals = some env) :
    ∃ z, wordSem.evaluate (SilentFFI c 3 (adjust_sets names),t) = (none,z) ∧
      state_rel c i j {s with locals := env} z none ls ∧ ptr_eq_link c s z := by
  obtain ⟨y,ey,h1,h2⟩ := cut _ _ _ _ _ _ _ _ ⟨h,e⟩
  by_cases hc : c.call_empty_ffi
  · exact ⟨_,evaluate_SilentFFI_3 c i j s t ls names y ⟨hc,h,ey⟩,h2,hp⟩
  · refine ⟨t,?_,h1,hp⟩
    rw [SilentFFI,if_neg hc,wordSem.evaluate]

omit [Nonempty A] in
theorem allocPtr {w : word A} {names : wordLang.cutsets}
    (hp : ptr_eq_link c s t) (e : wordSem.alloc w names t = (q,z)) : ptr_eq_link c s z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ho,hr⟩ := wordProps.alloc_const _ _ _ _ _ e
  exact ⟨hr.trans hp.1,ho.trans hp.2⟩

abbrev slow (c : config) (names : spt Unit) (w : Int) :=
  list_Seq [SilentFFI c 3 (adjust_sets names),.Assign 1 (.Const w),
    .Alloc 1 (adjust_sets names),SilentFFI c 3 (adjust_sets names)]

theorem evalSlow {names : spt Unit} {w : Int} {a : wordSem.state A C F}
    (h : wordSem.evaluate (SilentFFI c 3 (adjust_sets names),t) = (none,a))
    (ha : wordSem.alloc (i2w w) (adjust_sets names) a = (q,z)) :
    wordSem.evaluate (slow c names w,t) =
      if q = none then wordSem.evaluate (SilentFFI c 3 (adjust_sets names),z) else (q,z) := by
  have h1 : wordSem.evaluate (.Assign 1 (.Const w),a) = (none,wordSem.set_var 1 (Word (i2w w)) a) := by
    rw [wordSem.evaluate,wordSem.word_exp]
  have h2 : wordSem.evaluate (.Alloc 1 (adjust_sets names),wordSem.set_var 1 (Word (i2w w)) a) = (q,z) := by
    rw [wordSem.evaluate,show wordSem.get_var 1 (wordSem.set_var 1 (Word (i2w w)) a) =
      some (Word (i2w w)) from Aux.lookup_insert_same _ _ _]
    exact (alloc_locals_insert_1 _ _ _ _).trans ha
  simp only [slow,list_Seq,ev_Seq,h,h1,h2,if_true]

theorem slowSim {names : spt Unit} {env : spt v} {w : Int} {k : Nat} (cut : CutSpec A C F)
    (h : state_rel c i j s t none ls) (hp : ptr_eq_link c s t)
    (e : dataSem.cut_env names s.locals = some env) (size : (i2w w : word A) = alloc_size k) :
    Sim c i j ls t (slow c names w) none (dataSem.add_space {s with locals := env} k) := by
  obtain ⟨a,ea,hr,pr⟩ := silent cut h hp e
  generalize ha : wordSem.alloc (alloc_size k) (adjust_sets names) a = res
  obtain ⟨q,z⟩ := res
  have ev := evalSlow ea (w := w) (by rw [size]; exact ha : wordSem.alloc _ _ _ = (q,z))
  have ec := cut_env_idempotent _ _ _ e
  have hcast : dataSem.cut_env names ({s with locals := env} : dataSem.state C F).locals = some env := ec
  obtain ⟨sp,g⟩ := alloc_lemma c i j {s with locals := env} a ls names env k q z ⟨hr,hcast,ha⟩
  by_cases eq : q = some NotEnoughSpace
  · subst q
    rw [if_neg (by simp)] at ev
    obtain ⟨ef,le,bad⟩ := sp rfl
    refine outSim ev le ⟨?_,?_⟩
    · rw [ef]; exact Aux.M17PartQ.prefix_self _
    · intro gc hs
      have lt := bad ⟨gc,hs.2.1⟩
      rw [cut_locals,hcast] at lt
      exact Nat.not_le.mpr lt hs.2.2
  obtain ⟨rel,_,_,_,_,_,_,rfl⟩ := g eq
  rw [if_pos rfl] at ev
  obtain ⟨b,eb,rb,pb⟩ := silent (names := names) (env := env) cut rel (allocPtr pr ha) ec
  exact doneSim (ev.trans eb) rb pb

abbrev spaceExp : wordLang.exp := .Op .Sub [.Lookup .TriggerGC,.Lookup .NextFree]

theorem spaceTest (h : state_rel c i j s t none ls) (k : Nat) :
    ∃ w : word A, wordSem.word_exp t spaceExp = some (Word w) ∧
      (¬word_lo w (alloc_size k) → wordSem.has_space (Word (alloc_size k) : word_loc A) t = some True) := by
  obtain ⟨_,_,a,sp,_,_,hm,_⟩ := roots h
  obtain ⟨_,_,_,_,_,_,_,_,curr,_,_,_,_,_,nf,tr,_⟩ := hm
  refine ⟨word_add curr (word_mul bytes_in_word (n2w (a+sp))) -
    word_add curr (word_mul bytes_in_word (n2w a)),?_,?_⟩
  · simp [spaceExp,wordSem.word_exp,wordSem.get_store,nf,tr,wordSem.the_words,wordSem.word_op]
  · intro le
    simp only [wordSem.has_space,wordSem.get_store,nf,tr]
    exact congrArg some (eq_true (Nat.le_of_not_gt le))

theorem makeSpace (c : config) (s : dataSem.state C F) (k : Nat) (names : spt Unit)
    (cut : CutSpec A C F) (size : SizeSpec A) : Correct c A (.MakeSpace k names) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next env ec =>
    cases he
    let w : Int := if k * asm.arch_bytes c.arch_width < 2 ^ asm.arch_width_bits c.arch_width
      then Int.ofNat (k * asm.arch_bytes c.arch_width) else -1
    have ew : (i2w w : word A) = alloc_size k := by
      have width : asm.arch_width_bits c.arch_width = dimindex A := state_rel_arch_width _ _ _ _ _ _ _ h
      have bytes : asm.arch_bytes c.arch_width = dimindex A / 8 := by
        rw [← width]; cases c.arch_width <;> rfl
      unfold w
      rw [bytes,width]
      exact size k
    obtain ⟨b,eb,hb⟩ := spaceTest h k
    let a := wordSem.set_var 1 (Word b) t
    have ea : wordSem.evaluate (.Assign 1 spaceExp,t) = (none,a) := by rw [wordSem.evaluate,eb]
    let p := wordLang.prog.Seq (.Assign 1 spaceExp) (.If .Lower 1 (.Imm w) (slow c names w) .Skip)
    have ep : wordSem.evaluate (p,t) =
        if word_lo b (alloc_size k) then wordSem.evaluate (slow c names w,a) else (none,a) := by
      have g : wordSem.get_var 1 a = some (Word b) := Aux.lookup_insert_same _ _ _
      simp only [p,ev_Seq,ea,if_true,ev_If,g,wordSem.get_var_imm,ew,wordSem.word_cmp]
      rw [show wordSem.evaluate (.Skip,a) = (none,a) by rw [wordSem.evaluate]]
    change Sim c i j ls t p none _
    have hr : state_rel c i j s a none ls := (state_rel_insert_1 _ _ _ _ _ _ _ _).mpr h
    split at ep
    · exact rebase ep (jumpSame (z := a) (t := t) rfl rfl).1
        (fun ne e => ne ((jumpSame (z := a) (t := t) rfl rfl).2.mp e)) (slowSim cut hr hp ec ew)
    next le =>
      obtain ⟨_,_,rel,_⟩ := cut a s ls j i names c env ⟨hr,ec⟩
      have final := has_space_state_rel k a c i j {s with locals := env} ls ⟨hb le,rel⟩
      exact doneSim ep final hp

end Aux.M19PartN
