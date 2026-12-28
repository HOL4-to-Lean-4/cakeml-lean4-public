import CakeML.Aux.M19PartN.Invoke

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

open data_to_word_memoryProof (memory_rel get_real_addr)
open ast (thunk_mode Evaluated NotEvaluated)

def TagSpec (A : Type) [Nonempty A] := ∀ x : word A, misc.good_dimindex A →
  (word_and (n2w 60) x = n2w 56) = (¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ word_bit 5 x)

def DelayedSpec (A : Type) [Nonempty A] := ∀ x : word A, misc.good_dimindex A →
  (word_and (n2w 60) x = n2w 24) = (¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ ¬word_bit 5 x)

def LocSpec (A C F : Type) [Nonempty A] [Nonempty C] [Nonempty F] :=
  ∀ c i j (s : dataSem.state C F) (t : wordSem.state A C F) vs ls n b p a d,
    state_rel c i j s t vs ls ∧ dataSem.get_var n s.locals = some (v.RefPtr b p) ∧
      wordSem.get_var (adjust_var n) t = some (Loc a d) → d = 0

abbrev mask (x : word A) := word_and (n2w 60) x
abbrev headState (t : wordSem.state A C F) (a x : word A) :=
  wordSem.set_var 3 (Word (mask x)) (wordSem.set_var 1 (Word a) t)

omit [Nonempty C] [Nonempty F] in
theorem maskLoad {a x : word A} (hx : t.memory a = Word x) (ha : IN a t.mdomain) :
    wordSem.word_exp (wordSem.set_var 1 (Word a) t) maskExp = some (Word (mask x)) := by
  have eq : (n2w 0 : word A) - 1 = BitVec.allOnes (dimindex A) := by
    simp [n2w,BitVec.neg_one_eq_allOnes]
  change t.mdomain a at ha
  simp only [maskExp,wordSem.word_exp,List.map_cons,List.map_nil,wordSem.get_var,
    wordSem.set_var,Aux.lookup_insert_same,wordSem.mem_load,if_pos ha,hx,imm,
    wordSem.the_words,wordSem.word_op,List.foldr_cons,List.foldr_nil,Option.map_some,eq]
  rw [show word_and (n2w 60 : word A) (BitVec.allOnes (dimindex A)) = n2w 60 from BitVec.and_allOnes]
  exact congrArg (fun y => some (Word y)) (BitVec.and_comm _ _)

theorem payloadLoad (hr : state_rel c i j s t none ls) {a x : word A}
    (ha : IN (word_add a bytes_in_word) t.mdomain) :
    wordSem.word_exp (headState t a x) (argExp c) = some (t.memory (word_add a bytes_in_word)) := by
  have width : asm.arch_width_bits c.arch_width = dimindex A := state_rel_arch_width _ _ _ _ _ _ _ hr
  have bytes : asm.arch_bytes c.arch_width = dimindex A / 8 := by
    rw [← width]; cases c.arch_width <;> rfl
  have hw : wordSem.get_var 1 (headState t a x) = some (Word a) := by
    simp [headState,wordSem.set_var,wordSem.get_var,Aux.lookup_insert]
  have zeroAdd : word_add (bytes_in_word : word A) (n2w 0) = bytes_in_word := by
    simp [word_add,n2w]
  have eq : (i2w (Int.ofNat (asm.arch_bytes c.arch_width)) : word A) = bytes_in_word := by
    rw [imm,bytes]; rfl
  simp only [argExp,wordSem.word_exp,List.map_cons,List.map_nil,hw,eq,wordSem.the_words,wordSem.word_op,
    List.foldr_cons,List.foldr_nil,Option.map_some,zeroAdd,wordSem.mem_load]
  rw [if_pos (show (headState t a x).mdomain (word_add a bytes_in_word) from ha)]
  rfl

theorem readHead {a x w : word A} {src : Nat} (hr : state_rel c i j s t none ls)
    (hw : wordSem.get_var (adjust_var src) t = some (Word w))
    (ea : get_real_addr c t.store w = some a) (hx : t.memory a = Word x) (ha : IN a t.mdomain)
    (n l : Nat) (ret : Ret) (loc : Nat) :
    wordSem.evaluate (testThunk c n l ret loc src,t) =
      if mask x = n2w 56 then wordSem.evaluate (fetch c ret,headState t a x)
      else if mask x ≠ n2w 24 then wordSem.evaluate (immediate ret src,headState t a x)
      else wordSem.evaluate (.Seq (.Assign 5 (argExp c)) (invoke n l ret loc src),headState t a x) := by
  have addr := data_to_word_assign_commonProof.get_real_addr_lemma c (adjust_var src) t w a
    ⟨hr.2.2.2.2.2.2.2.2.1,goodDim hr,state_rel_arch_width _ _ _ _ _ _ _ hr,hw,ea⟩
  have e1 : wordSem.evaluate (.Assign 1 (data_to_word.real_addr c (adjust_var src)),t) =
      (none,wordSem.set_var 1 (Word a) t) := by rw [wordSem.evaluate,addr]
  have e2 : wordSem.evaluate (.Assign 3 maskExp,wordSem.set_var 1 (Word a) t) =
      (none,headState t a x) := by rw [wordSem.evaluate,maskLoad hx ha]
  have g : wordSem.get_var 3 (headState t a x) = some (Word (mask x)) := Aux.lookup_insert_same _ _ _
  have w56 : (i2w 56 : word A) = n2w 56 := imm 56
  have w24 : (i2w 24 : word A) = n2w 24 := imm 24
  simp only [testThunk,ev_Seq,e1,e2,if_true,ev_If,g,wordSem.get_var_imm,wordSem.word_cmp,w56,w24]

theorem headerRoots {xs} (m : Roots c s t xs) (a x : word A) :
    Roots c s (headState t a x) xs :=
  rootsOdd (rootsOdd m 1 _ (by simp [ODD])) 3 _ (by simp [ODD])

theorem headerRel (hr : state_rel c i j s t none ls) (a x : word A) :
    state_rel c i j s (headState t a x) none ls :=
  stateOdd (stateOdd hr 1 _ (by simp [ODD])) 3 _ (by simp [ODD])

theorem delayed {a x w : word A} {y v' : v} {src loc : Nat} {ret : Ret}
    (ih : Smaller c A s) (ht : t.termdep > 1) (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t)
    (hw : wordSem.get_var (adjust_var src) t = some (Word w))
    (ha : IN (word_add a bytes_in_word) t.mdomain)
    (m : Roots c s t [(v',t.memory (word_add a bytes_in_word)),(y,Word w)])
    (he : forced s ret loc y v' NotEvaluated = (r,u)) (hn : r ≠ err) :
    Sim c i j ls (headState t a x) (.Seq (.Assign 5 (argExp c)) (invoke n l ret loc src)) r u := by
  let z := headState t a x
  let value := t.memory (word_add a bytes_in_word)
  let z' := wordSem.set_var 5 value z
  have h' : state_rel c i j s z' none ls := stateOdd (headerRel hr a x) 5 _ (by simp [ODD])
  have m' : Roots c s t [(y,Word w),(v',value)] := by
    apply data_to_word_memoryProof.memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ m
    intro k hk
    simp only [MEM,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
    simpa only [value,Or.comm] using hk
  have g : wordSem.get_var (adjust_var src) z' = some (Word w) := by
    obtain ⟨_,e1,e3,e5,_⟩ := adjust_var_NEQ src
    simp only [z',z,wordSem.set_var,wordSem.get_var,Aux.lookup_insert,if_neg e1,if_neg e3,if_neg e5]
    exact hw
  have m'' : Roots c s z' [(y,Word w),(v',value)] := rootsOdd (headerRoots m' a x) 5 _ (by simp [ODD])
  have e : wordSem.evaluate (.Assign 5 (argExp c),z) = (none,z') := by
    rw [wordSem.evaluate,payloadLoad hr ha]
  have sim := invokeSim (t := z') (n := n) (l := l) ih ht h' hp m'' g (Aux.lookup_insert_same _ _ _) he hn
  unfold z at e
  exact rebase (by simp only [ev_Seq,e,if_true]) (by rw [show wordSem.jump_exc z' = wordSem.jump_exc z from jumpSet ..])
    (by rw [show wordSem.jump_exc z' = wordSem.jump_exc z from jumpSet ..]; exact id) sim

end Aux.M19PartN
