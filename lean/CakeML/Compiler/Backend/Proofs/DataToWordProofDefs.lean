import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordBignumProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignBlockProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMemProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMiscProofDefs
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.WordConvsProof
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.WordToWord

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_wordProof
open HOL
open asm (arch_width arch_width_bits arch_wordsize architecture asm_config)
open backend_common (metadata)
open dataSem (limits v)
open data_to_word (config)
open data_to_word_gcProof (ptr_eq_link state_rel)
open sptree (domain lookup)
open stackLang (HeapLength store_name)
open wordLang (prog)
open wordSem (theWord word_loc)
open word_to_word (full_compile_single)

/- HOL4: ∀c l1 l2 s u.
    state_rel_ext c l1 l2 s u ⇔
    ∃t l.
      state_rel c l1 l2 s t NONE [] ∧ ptr_eq_link c s t ∧ domain t.code = domain l ∧ t.termdep > 1 ∧
      (∃tt kk aa co.
         isa_bits co = dimindex (:α) ∧
         u.compile_oracle = (I ## MAP (λp. full_compile_single (dimindex (:α)) tt kk aa co (p,NONE))) ∘ t.compile_oracle ∧
         t.compile =
         (λconf progs. u.compile conf (MAP (λp. full_compile_single (dimindex (:α)) tt kk aa co (p,NONE)) progs))) ∧
      (∀n v.
         lookup n t.code = SOME v ⇒
         ∃t' k' a' c' col.
           isa_bits c' = dimindex (:α) ∧
           lookup n l = SOME (SND (full_compile_single (dimindex (:α)) t' k' a' c' ((n,v),col)))) ∧
      u = t with <|code := l; termdep := 0; compile := u.compile; compile_oracle := u.compile_oracle|> -/
def state_rel_ext {α γ ffi : Type} (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (u : wordSem.state α γ ffi) : Prop :=
  ∃ t l,
    state_rel c l1 l2 s t none [] ∧
      ptr_eq_link c s t ∧
        domain (wordSem.state.code t) = domain l ∧
          wordSem.state.termdep t > 1 ∧
            (∃ tt kk aa co,
                arch_width_bits (arch_wordsize (asm_config.ISA co)) = dimindex α ∧
                  wordSem.state.compile_oracle u =
                      PAIR_MAP I (MAP fun p => full_compile_single (dimindex α) tt kk aa co (p, none)) ∘
                        wordSem.state.compile_oracle t ∧
                    wordSem.state.compile t = fun conf progs =>
                      wordSem.state.compile u conf
                        (MAP (fun p => full_compile_single (dimindex α) tt kk aa co (p, none)) progs)) ∧
              (∀ (n : Nat) (v : Nat × prog × metadata),
                  lookup n (wordSem.state.code t) = some v →
                    ∃ t' k' a' c' col,
                      arch_width_bits (arch_wordsize (asm_config.ISA c')) = dimindex α ∧
                        lookup n l = some (Prod.snd (full_compile_single (dimindex α) t' k' a' c' ((n, v), col)))) ∧
                u =
                  { t with
                    compile := wordSem.state.compile u, compile_oracle := wordSem.state.compile_oracle u,
                    termdep := 0, code := l }

/- HOL4: ∀c t.
    get_limits c t =
    <|stack_limit := t.stack_limit; heap_limit := w2n (theWord t.store⟨HeapLength⟩) DIV (dimindex (:α) DIV 8);
      length_limit := c.len_size; arch_64_bit := (dimindex (:α) = 64); has_fp_ops := c.has_fp_ops;
      has_fp_tops := c.has_fp_tern|> -/
def get_limits {α γ ffi : Type} (c : config) (t : wordSem.state α γ ffi) : limits :=
  {
    heap_limit := w2n (theWord (FAPPLY (wordSem.state.store t) HeapLength)) / (dimindex α / 8),
    length_limit := data_to_word.recordtype.config.seldef.len_size c, stack_limit := wordSem.state.stack_limit t,
    arch_64_bit := dimindex α = 64, has_fp_ops := data_to_word.recordtype.config.seldef.has_fp_ops c,
    has_fp_tops := data_to_word.recordtype.config.seldef.has_fp_tern c : limits }

end data_to_wordProof
