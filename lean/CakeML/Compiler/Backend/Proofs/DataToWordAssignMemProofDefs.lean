import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProofDefs
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_memProof
open HOL
open data_to_word_memoryProof (byte_copy_memory_rel memcopy memcopy6 memcopy_bwd)
open wordSem (Word isWord mem_load_byte_aux mem_store_byte_aux word_loc)

/- HOL4: ∀k. copy_loop_ticks k = if k < 6 then k + 1 else 1 + copy_loop_ticks (k − 6) -/
def copy_loop_ticks (k : Nat) : Nat := if k < 6 then k + 1 else 1 + copy_loop_ticks (k - 6)

/- HOL4: ∀count copy_source copy_target memory domain.
    word_copy_plan count copy_source copy_target memory domain =
    (let
       size = n2w count * bytes_in_word
     in
       if count = 0 then (0,SOME memory)
       else if copy_target − copy_source <₊ size then
         (count + 1,memcopy_bwd count (copy_source + size) (copy_target + size) memory domain)
       else if copy_source − copy_target <₊ size then (count + 1,memcopy count copy_source copy_target memory domain)
       else (copy_loop_ticks count + 1,memcopy6 count copy_source copy_target memory domain)) -/
def word_copy_plan {α β : Type} (count : Nat) (copy_source : word α) (copy_target : word α) (memory : word α → β) (domain : word α → Prop) : Nat × Option (word α → β) :=
  let size := word_mul (n2w count) bytes_in_word;
  if count = 0 then (0, some memory)
  else
    if word_lo (word_sub copy_target copy_source) size then
      (count + 1, memcopy_bwd count (word_add copy_source size) (word_add copy_target size) memory domain)
    else
      if word_lo (word_sub copy_source copy_target) size then
        (count + 1, memcopy count copy_source copy_target memory domain)
      else (copy_loop_ticks count + 1, memcopy6 count copy_source copy_target memory domain)

/- HOL4: ∀k n d a b m dm.
    byte_copy_loop_inv k n d a b m dm ⇔
    (∀i. i * k < n ⇒ a + n2w (i * k) ∈ dm ∧ isWord (m (a + n2w (i * k)))) ∧
    (∀j. j * k < n + d ⇒ b + n2w (j * k) ∈ dm ∧ isWord (m (b + n2w (j * k)))) ∧
    ∀i j. (i + 1) * k ≤ n ∧ j * k < n + d ⇒ a + n2w (i * k) ≠ b + n2w (j * k) -/
def byte_copy_loop_inv {α : Type} (k : Nat) (n : Nat) (d : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) : Prop :=
  (∀ (i : Nat), i * k < n → IN (word_add a (n2w (i * k))) dm ∧ isWord (m (word_add a (n2w (i * k))))) ∧
    (∀ (j : Nat), j * k < n + d → IN (word_add b (n2w (j * k))) dm ∧ isWord (m (word_add b (n2w (j * k))))) ∧
      ∀ (i j : Nat), (i + 1) * k ≤ n ∧ j * k < n + d → ¬word_add a (n2w (i * k)) = word_add b (n2w (j * k))

/- HOL4: ∀n a b m dm.
    byte_copy_range_inv n a b m dm ⇔
    (∀i. i < n ⇒
         byte_align (a + n2w i) ∈ dm ∧ isWord (m (byte_align (a + n2w i))) ∧ byte_align (b + n2w i) ∈ dm ∧
         isWord (m (byte_align (b + n2w i)))) ∧ ∀i j. i < n ∧ j < n ⇒ a + n2w i ≠ b + n2w j -/
def byte_copy_range_inv {α : Type} (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) : Prop :=
  (∀ (i : Nat),
      i < n →
        IN (byte_align (word_add a (n2w i))) dm ∧
          isWord (m (byte_align (word_add a (n2w i)))) ∧
            IN (byte_align (word_add b (n2w i))) dm ∧ isWord (m (byte_align (word_add b (n2w i))))) ∧
    ∀ (i j : Nat), i < n ∧ j < n → ¬word_add a (n2w i) = word_add b (n2w j)

/- HOL4: (∀be a b m dm. byte_copy_seq be 0 a b m dm = SOME m) ∧
  ∀be n a b m dm.
    byte_copy_seq be (SUC n) a b m dm =
    OPTION_BIND (mem_load_byte_aux m dm be a)
      (λvalue.
         OPTION_BIND (mem_store_byte_aux m dm be b value) (λupdated. byte_copy_seq be n (a + 1w) (b + 1w) updated dm)) -/
def byte_copy_seq {α : Type} : Prop → Nat → word α → word α → (word α → word_loc α) → (word α → Prop) → Option (word α → word_loc α)
  | be, 0, a, b, m, dm => some m
  | be, Nat.succ n, a, b, m, dm =>
    OPTION_BIND (mem_load_byte_aux m dm be a) fun value =>
      OPTION_BIND (mem_store_byte_aux m dm be b value) fun updated =>
        byte_copy_seq be n (word_add a (n2w 1)) (word_add b (n2w 1)) updated dm

/- HOL4: ∀k n prefix_bytes a b actual model dm.
    byte_copy_align_inv k n prefix_bytes a b actual model dm ⇔
    prefix_bytes < k ∧ byte_aligned (a + n2w prefix_bytes) ∧ (∀i. i < prefix_bytes ⇒ ¬byte_aligned (a + n2w i)) ∧
    byte_copy_range_inv n a b model dm ∧
    (∀i. i < n ⇒ actual (byte_align (a + n2w i)) = model (byte_align (a + n2w i))) ∧
    (∀i. i ≤ prefix_bytes ⇒ actual (byte_align (b + n2w i)) = model (byte_align (b + n2w i))) ∧
    byte_copy_memory_rel k ((n − prefix_bytes) DIV (3 * k)) (byte_align (b + n2w prefix_bytes)) actual model -/
def byte_copy_align_inv {α : Type} (k : Nat) (n : Nat) (prefix_bytes : Nat) (a : word α) (b : word α) (actual : word α → word_loc α) (model : word α → word_loc α) (dm : word α → Prop) : Prop :=
  prefix_bytes < k ∧
    byte_aligned (word_add a (n2w prefix_bytes)) ∧
      (∀ (i : Nat), i < prefix_bytes → ¬byte_aligned (word_add a (n2w i))) ∧
        byte_copy_range_inv n a b model dm ∧
          (∀ (i : Nat), i < n → actual (byte_align (word_add a (n2w i))) = model (byte_align (word_add a (n2w i)))) ∧
            (∀ (i : Nat),
                i ≤ prefix_bytes → actual (byte_align (word_add b (n2w i))) = model (byte_align (word_add b (n2w i)))) ∧
              byte_copy_memory_rel k ((n - prefix_bytes) / (3 * k)) (byte_align (word_add b (n2w prefix_bytes))) actual
                model

/- HOL4: ∀k payload_words base m.
    byte_copy_alloc_init k payload_words base m =
    (let
       last = base + n2w ((payload_words − 1) * k);
       m = m⦇last ↦ Word 0w⦈;
       m = if payload_words < 2 then m else m⦇last − n2w k ↦ Word 0w⦈;
       m = if payload_words < 3 then m else m⦇last − n2w (2 * k) ↦ Word 0w⦈;
       m = if payload_words < 4 then m else m⦇last − n2w (3 * k) ↦ Word 0w⦈
     in
       m⦇base ↦ Word 0w⦈) -/
def byte_copy_alloc_init {α β : Type} (k : Nat) (payload_words : Nat) (base : word α) (m : word α → word_loc β) : word α → word_loc β :=
  let last := word_add base (n2w ((payload_words - 1) * k));
  let m := UPDATE last (Word (n2w 0)) m;
  let m := if payload_words < 2 then m else UPDATE (word_sub last (n2w k)) (Word (n2w 0)) m;
  let m := if payload_words < 3 then m else UPDATE (word_sub last (n2w (2 * k))) (Word (n2w 0)) m;
  let m := if payload_words < 4 then m else UPDATE (word_sub last (n2w (3 * k))) (Word (n2w 0)) m;
  UPDATE base (Word (n2w 0)) m

end data_to_word_assign_memProof
