import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open sptree (lookup domain)
open backend_common (metadata)

open data_to_word (config max_heap_limit)
open data_to_wordProof (get_limits)
open data_to_word_gcProof (init_store_ok)
open wordSem (Word theWord)
open stackLang (HeapLength)

theorem heap_length {A C F : Type} [Nonempty A] (c : config) (t : wordSem.state A C F)
    (hd : misc.good_dimindex A)
    (hi : init_store_ok c t.store t.memory t.mdomain t.code_buffer t.data_buffer) :
    (get_limits c t).heap_limit * w2n (bytes_in_word : word A) < dimword A ∧
    FAPPLY t.store HeapLength = Word (word_mul bytes_in_word (n2w (get_limits c t).heap_limit)) := by
  obtain ⟨m,_,hm,_,_,_,_,_,_,_,_,hh,_⟩ := hi
  have h : FAPPLY t.store HeapLength = Word (word_mul bytes_in_word (n2w m)) := by
    unfold FLOOKUP at hh
    unfold FAPPLY
    rw [hh]
  have b := Nat.le_trans hm (Nat.min_le_right _ _)
  have eq : (get_limits c t).heap_limit = m := by
    change w2n (theWord (FAPPLY t.store HeapLength)) / (dimindex A / 8) = m
    rw [h]
    simp only [theWord,word_mul,bytes_in_word,w2n,n2w,BitVec.toNat_mul,BitVec.toNat_ofNat]
    rcases hd with e | e <;> rw [e] at b ⊢ <;>
      simp [backend_common.word_shift] at b ⊢ <;> omega
  rw [eq]
  refine ⟨?_,h⟩
  simp only [dimword,bytes_in_word,w2n,n2w,BitVec.toNat_ofNat]
  rcases hd with e | e <;> rw [e] at b ⊢ <;>
    simp [backend_common.word_shift] at b ⊢ <;> omega

end Aux.M19PartN
