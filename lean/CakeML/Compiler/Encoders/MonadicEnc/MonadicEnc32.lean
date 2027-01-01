import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc32Defs
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc
import CakeML.Compiler.Backend.LabLang
import CakeML.Replay.EncoderProofs2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace monadic_enc32
set_option autoImplicit false
open HOL
open asm (asm)
open labLang (line sec)
open lab_to_target (enc_line enc_sec enc_sec_list)
open ml_monadBase (M_failure M_success Marray_length Marray_sub Marray_update Msub Mupdate exc)

/- HOL4: get_hash_tab_32 = (λstate. (M_success state.hash_tab_32,state)) ∧
  (∀x. set_hash_tab_32 x = (λstate. (M_success (),state with hash_tab_32 := x))) ∧
  hash_tab_32_length = Marray_length (λstate. state.hash_tab_32) ∧
  hash_tab_32_sub = Marray_sub (λstate. state.hash_tab_32) Subscript ∧
  update_hash_tab_32 = Marray_update (λstate. state.hash_tab_32) (λx state. state with hash_tab_32 := x) Subscript -/
theorem hash_tab_32_accessor {γ : Type} [Nonempty γ] :
    ((get_hash_tab_32 : enc_state_32 → exc (List (List (asm × List (word (Fin 8))))) γ × enc_state_32) = fun state =>
        (M_success (enc_state_32.hash_tab_32 state), state)) ∧
      (∀ (x : List (List (asm × List (word (Fin 8))))),
          (set_hash_tab_32 x : enc_state_32 → exc Unit γ × enc_state_32) = fun state =>
            (M_success (), { hash_tab_32 := x : enc_state_32 })) ∧
        ((hash_tab_32_length : enc_state_32 → exc Nat γ × enc_state_32) =
            Marray_length fun state => enc_state_32.hash_tab_32 state) ∧
          hash_tab_32_sub = Marray_sub (fun state => enc_state_32.hash_tab_32 state) state_exn_32.Subscript ∧
            update_hash_tab_32 =
              Marray_update (fun state => enc_state_32.hash_tab_32 state)
                (fun x state => { hash_tab_32 := x : enc_state_32 }) state_exn_32.Subscript := by replayed

/- HOL4: ∀e n ls v. Msub e n ls = if n < LENGTH ls then M_success ls❲n❳ else M_failure e -/
theorem Msub_eqn {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (e : α) (n : Nat) (ls : List β) (v : γ) :
    Msub e n ls = if n < LENGTH ls then M_success (EL n ls) else M_failure e := by replayed

/- HOL4: hash_tab_32_sub n s = if n < LENGTH s.hash_tab_32 then (M_success s.hash_tab_32❲n❳,s) else (M_failure Subscript,s) -/
theorem hash_tab_32_sub_eqn (n : Nat) (s : enc_state_32) :
    hash_tab_32_sub n s =
      if n < LENGTH (enc_state_32.hash_tab_32 s) then (M_success (EL n (enc_state_32.hash_tab_32 s)), s)
      else (M_failure state_exn_32.Subscript, s) := by replayed

/- HOL4: ∀e x n ls. Mupdate e x n ls = if n < LENGTH ls then M_success ls❲n ↦ x❳ else M_failure e -/
theorem Mupdate_eqn {α β : Type} [Nonempty α] [Nonempty β] (e : α) (x : β) (n : Nat) (ls : List β) :
    Mupdate e x n ls = if n < LENGTH ls then M_success (LUPDATE x n ls) else M_failure e := by replayed

/- HOL4: update_hash_tab_32 n t s =
  if n < LENGTH s.hash_tab_32 then (M_success (),s with hash_tab_32 := s.hash_tab_32❲n ↦ t❳)
  else (M_failure Subscript,s) -/
theorem update_hash_tab_32_eqn (n : Nat) (t : List (asm × List (word (Fin 8)))) (s : enc_state_32) :
    update_hash_tab_32 n t s =
      if n < LENGTH (enc_state_32.hash_tab_32 s) then
        (M_success (), { hash_tab_32 := LUPDATE t n (enc_state_32.hash_tab_32 s) : enc_state_32 })
      else (M_failure state_exn_32.Subscript, s) := by replayed

/- HOL4: good_table_32 enc n s ∧ 0 < n ⇒ ∃s'. lookup_ins_table_32 enc n aa s = (M_success (enc aa),s') ∧ good_table_32 enc n s' -/
theorem lookup_ins_table_32_correct (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_32) (aa : asm) :
    good_table_32 enc n s ∧ 0 < n →
      ∃ s', lookup_ins_table_32 enc n aa s = (M_success (enc aa), s') ∧ good_table_32 enc n s' := by replayed

/- HOL4: ∀line. good_table_32 enc n s ∧ 0 < n ⇒ ∃s'. enc_line_hash_32 enc skip_len n line s = (M_success (enc_line enc skip_len line),s') ∧ good_table_32 enc n s' -/
theorem enc_line_hash_32_correct (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_32) (skip_len : Nat) (line : labLang.line) :
    good_table_32 enc n s ∧ 0 < n →
      ∃ s', enc_line_hash_32 enc skip_len n line s = (M_success (enc_line enc skip_len line), s') ∧ good_table_32 enc n s' := by replayed

/- HOL4: ∀xs s. good_table_32 enc n s ∧ 0 < n ⇒ ∃s'. enc_line_hash_32_ls enc skip_len n xs s = (M_success (MAP (enc_line enc skip_len) xs),s') ∧ good_table_32 enc n s' -/
theorem enc_line_hash_32_ls_correct (enc : asm → List (word (Fin 8))) (n : Nat) (skip_len : Nat) (xs : List line) (s : enc_state_32) :
    good_table_32 enc n s ∧ 0 < n →
      ∃ s',
        enc_line_hash_32_ls enc skip_len n xs s = (M_success (MAP (enc_line enc skip_len) xs), s') ∧
          good_table_32 enc n s' := by replayed

/- HOL4: ∀xs s. good_table_32 enc n s ∧ 0 < n ⇒ ∃s'. enc_sec_hash_32_ls enc skip_len n xs s = (M_success (MAP (enc_sec enc skip_len) xs),s') ∧ good_table_32 enc n s' -/
theorem enc_sec_hash_32_ls_correct (enc : asm → List (word (Fin 8))) (n : Nat) (skip_len : Nat) (xs : List sec) (s : enc_state_32) :
    good_table_32 enc n s ∧ 0 < n →
      ∃ s',
        enc_sec_hash_32_ls enc skip_len n xs s = (M_success (MAP (enc_sec enc skip_len) xs), s') ∧ good_table_32 enc n s' := by replayed

/- HOL4: enc_secs_32 enc n xs = enc_sec_list enc xs -/
theorem enc_secs_32_correct (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) :
    enc_secs_32 enc n xs = enc_sec_list enc xs := by replayed

end monadic_enc32
