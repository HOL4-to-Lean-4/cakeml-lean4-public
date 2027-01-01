# CakeML in Lean 4

This project translates [CakeML](https://cakeml.org), a verified implementation of ML, from the HOL4 theorem prover to Lean 4.
The goal is the whole development. The correctness theorem of the compiler is here (milestone 21: the machine code behaves as its source program), for
each of its processors (milestone 22), and with the compiler's read-eval-print loop (milestone 25). This repository shows the progress: it
receives one update for each finished milestone or group of milestones. The work is not complete, and names and files can still change.

## Progress

A milestone is a group of HOL4 theories. Each theory is translated whole, except constants that HOL4 generates by itself and
that no statement needs (`lean/CONVENTIONS.md`, section 11), and then proved. "Theorems proved" counts the HOL4 theorems that are
stated and proved in Lean. Helper lemmas are not counted.

| Milestone | What it covers | Main theorem in Lean | Theorems proved | Done |
|---|---|---|---:|---|
| 1 | Semantics of CakeML and type soundness | `semantics_type_sound` ([TypeSound](lean/CakeML/Semantics/Proofs/TypeSound.lean)) | 1,131 | 29 Nov 2026 |
| 2 | Soundness of the higher-order logic behind the Candle theorem prover | `proves_sound` ([HolSoundness](lean/CakeML/Candle/Standard/Semantics/HolSoundness.lean)) | 381 | 30 Nov 2026 |
| 3 | Big-step and small-step semantics agree; the parser is complete; type inference is sound | `small_big_decs_equiv` ([BigSmallEquiv](lean/CakeML/Semantics/AltSemantics/Proofs/BigSmallEquiv.lean)), `completeness` ([PegComplete](lean/CakeML/Compiler/Parsing/Proofs/PegComplete.lean)), `infer_d_sound` ([InferSound](lean/CakeML/Compiler/Inference/Proofs/InferSound.lean)) | 1,141 | 9 Dec 2026 |
| 4 | FlatLang, a compiler intermediate language, and its tick-removal pass | `remove_ticks_decs_semantics` ([FlatTicksProof](lean/CakeML/Compiler/Backend/Proofs/FlatTicksProof.lean)) | 206 | 22 Dec 2026 |
| 5 | Characteristic formulae and the theory behind the proof-producing translator | `cf_sound` ([Cf](lean/CakeML/Characteristic/Cf.lean)) | 905 | 15 Dec 2026 |
| 6 | Basis library containers and monadic translation | (library results) | 753 | 16 Dec 2026 |
| 7 | Basis library input and output, S-expressions, translator examples | (library results) | 1,300 | 22 Dec 2026 |
| 3, 5-7 (added) | Theorems of these milestones that HOL4 saves without a name in the script, most of them correctness theorems of translated programs | (modules that end in `Saved`) | 1,123 | 23 Dec 2026 |
| 8 | Source-to-source compiler passes; type inference is complete; the parser; the interaction-tree semantics | `compile_semantics` ([SourceToSourceProof](lean/CakeML/Compiler/Backend/Proofs/SourceToSourceProof.lean)), `infer_ds_complete` ([InferComplete](lean/CakeML/Compiler/Inference/Proofs/InferComplete.lean)), `parse_prog_correct` ([ParserProof](lean/CakeML/Compiler/Parsing/Proofs/ParserProof.lean)), `itree_semantics` ([AltSemantics](lean/CakeML/Semantics/AltSemantics/Proofs/AltSemantics.lean)) | 1,302 | 23 Dec 2026 |
| 9 | The compiler passes from source code to flatLang and from there to closLang; the compilation of pattern matching | `source_to_flatProof.compile_semantics` ([SourceToFlatProof](lean/CakeML/Compiler/Backend/Proofs/SourceToFlatProof.lean)), `flat_to_closProof.compile_semantics` ([FlatToClosProof](lean/CakeML/Compiler/Backend/Proofs/FlatToClosProof.lean)), `comp_thm` ([PatternComp](lean/CakeML/Compiler/Backend/PatternMatching/PatternComp.lean)) | 991 | 24 Dec 2026 |
| 10 | The optimisation passes on closLang (known functions, direct calls, multi-argument functions and others) and the pass from closLang to BVL, the first intermediate language without closures | `clos_to_bvlProof.compile_semantics` ([ClosToBvlProof](lean/CakeML/Compiler/Backend/Proofs/ClosToBvlProof.lean)) | 1,235 | 25 Dec 2026 |
| 11 | The optimization passes on the intermediate language BVL (constant folding, placement of handlers, inlining, jump tables), the pass from BVL to BVI, the semantics of BVI, and the passes on BVI (inlining, let-bound variables, tail recursion with an accumulator and tail recursion modulo cons) | `bvl_to_bviProof.compile_semantics` ([BvlToBviProof](lean/CakeML/Compiler/Backend/Proofs/BvlToBviProof.lean)), `bvi_tailrecProof.compile_prog_semantics` ([BviTailrecProof](lean/CakeML/Compiler/Backend/Proofs/BviTailrecProof.lean)), `bvi_tmcProof.compile_prog_semantics` ([BviTmcProof](lean/CakeML/Compiler/Backend/Proofs/BviTmcProof.lean)) | 843 | 26 Dec 2026 |
| 12 | wordLang, the compiler's language of machine words: its semantics, register allocation, and big-number arithmetic written in it; the definitions of the pass from dataLang to wordLang | `word_alloc_correct`, `full_ssa_cc_trans_correct` ([WordAllocProof](lean/CakeML/Compiler/Backend/Proofs/WordAllocProof.lean)), `evaluate_mc_iop` ([WordBignumProof](lean/CakeML/Compiler/Backend/Proofs/WordBignumProof.lean)), `max_depth_Call_NONE` ([WordDepthProof](lean/CakeML/Compiler/Backend/Proofs/WordDepthProof.lean)) | 1,236 | 25 Dec 2026 |
| 13 | The last passes on wordLang (common subexpressions, copies, instruction selection, unreachable code), the parallel move algorithm, the semantics of stackLang, and the pass from wordLang to stackLang, which lays out registers and stack frames | `word_to_word_compile_semantics` ([WordToWordProof](lean/CakeML/Compiler/Backend/Proofs/WordToWordProof.lean)), `word_to_stackProof.compile_semantics` ([WordToStackProof](lean/CakeML/Compiler/Backend/Proofs/WordToStackProof.lean)), `word_removal_thm` ([WordElimProof](lean/CakeML/Compiler/Backend/Proofs/WordElimProof.lean)) | 1,097 | 25 Dec 2026 |
| 14 | The logic of the Candle theorem prover with overloaded constants; its consistency, given a model of set theory with an infinite set | `hol_consistent` ([HolConsistency](lean/CakeML/Candle/Overloading/Semantics/HolConsistency.lean)), `interpretation_exists_model` (same file) | 1,053 | 24 Dec 2026 |
| 15 | Candle's kernel with overloaded constants: the check for cyclic definitions, the kernel functions and their CakeML code; the verified `compute` function of the standard kernel | `dep_steps_acyclic_sound''` ([HolSyntaxCyclicity](lean/CakeML/Candle/Overloading/Syntax/HolSyntaxCyclicity.lean)), `new_overloading_specification_thm` ([HolKernelProof](lean/CakeML/Candle/Overloading/Monadic/HolKernelProof.lean)), `overloading_candle_kernelProg.candle_prog_thm` ([CandleKernelProg](lean/CakeML/Candle/Overloading/MlKernel/CandleKernelProg.lean)), `overloading_ml_hol_init.kernel_init_thm` ([MlHolInit](lean/CakeML/Candle/Overloading/MlKernel/MlHolInit.lean)), `compute_thm` ([ComputeProof](lean/CakeML/Candle/Prover/Compute/ComputeProof.lean)) | 1,207 | 25 Dec 2026 |
| 16 | The compiler backend as one function from source code to machine code, the encoders for five processor families, the printers and serialisers of the compiler's data, and the hand-written part of the compiler's translation to CakeML code. The theorems that HOL4's tools generate for it stand in the row "16, 23 (added)" | `to_target_thm` ([BackendPasses](lean/CakeML/Compiler/Backend/BackendPasses.lean)), `encode_backend_config_thm` ([BackendEncDec](lean/CakeML/Compiler/Backend/Serialiser/BackendEncDec.lean)), `x64_config_v_thm` ([X64ProgThms](lean/CakeML/Compiler/Bootstrap/Translation/Proofs/X64ProgThms.lean)) | 1,048 | 28 Dec 2026 |
| 17 | The step from BVI to dataLang, with its passes for liveness, simplification and space; the assembler, which turns labelled assembly into machine code | `bvi_to_dataProof.compile_prog_semantics` ([BviToDataProof](lean/CakeML/Compiler/Backend/Proofs/BviToDataProof.lean)), `lab_to_targetProof.semantics_compile` ([LabToTargetProof](lean/CakeML/Compiler/Backend/Proofs/LabToTargetProof.lean)) | 744 | 27 Dec 2026 |
| 18 | The garbage collectors (copying, generational, partial), and how the values of dataLang lie in the memory of wordLang | `gen_gc_partial.partial_gc_related` ([GenGcPartial](lean/CakeML/Compiler/Backend/Gc/GenGcPartial.lean)), `data_to_word_memoryProof.gc_combined_thm` ([DataToWordMemoryProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordMemoryProof.lean)) | 972 | 28 Dec 2026 |
| 19 | The step from dataLang to wordLang: every operation, the calls of the garbage collector, and the arithmetic on big numbers | `data_to_wordProof.compile_semantics` ([DataToWordProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordProof.lean)), `data_to_word_gcProof.state_rel_gc_gen` ([DataToWordGcProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordGcProof.lean)) | 1,069 | 28 Dec 2026 |
| 20 | The passes from stackLang to labelled assembly (memory allocation and garbage collection, stack removal, register names, calls), and the semantics of labelled assembly and of the target machine | `stack_to_labProof.full_make_init_semantics` ([StackToLabProof](lean/CakeML/Compiler/Backend/Proofs/StackToLabProof.lean)), `stack_allocProof.compile_semantics` ([StackAllocProof](lean/CakeML/Compiler/Backend/Proofs/StackAllocProof.lean)), `stack_removeProof.compile_semantics` ([StackRemoveProof](lean/CakeML/Compiler/Backend/Proofs/StackRemoveProof.lean)) | 573 | 27 Dec 2026 |
| 21 | The correctness of the whole compiler: the machine code behaves as its source program, also for programs whose environment is an interaction tree; the Scheme compiler | `compilerProof.compile_correct` ([CompilerProof](lean/CakeML/Compiler/Proofs/CompilerProof.lean)), `backendProof.compile_correct` ([BackendProof](lean/CakeML/Compiler/Backend/Proofs/BackendProof.lean)), `itree_compile_correct` ([BackendItreeProof](lean/CakeML/Compiler/Backend/Proofs/BackendItreeProof.lean)), `scheme_to_machine_code_value_terminates` ([SchemeToMachineCodeCorrect](lean/CakeML/Compiler/Scheme/Proofs/SchemeToMachineCodeCorrect.lean)) | 390 | 29 Dec 2026 |
| 22 | The compiler for each processor: the encoders for x64, ARMv7, ARMv8, MIPS, RISC-V and ag32 (Silver) are correct, and so is the compiler with the settings of each; the machine code for foreign functions on ag32; the compiler as a CakeML program | `x64_compile_correct` ([X64ConfigProof](lean/CakeML/Compiler/Backend/X64/Proofs/X64ConfigProof.lean)), `arm8_compile_correct` ([Arm8ConfigProof](lean/CakeML/Compiler/Backend/Arm8/Proofs/Arm8ConfigProof.lean)), `riscv_compile_correct` ([RiscvConfigProof](lean/CakeML/Compiler/Backend/Riscv/Proofs/RiscvConfigProof.lean)), and the same for the other three | 621 | 29 Dec 2026 |
| 23 | The Dafny compiler and its generator of verification conditions; the Dafny and Scheme front ends, compiled to machine code inside the logic | `mets_vcg_correct` ([DafnyVcgProof](lean/CakeML/Compiler/Dafny/Vcg/DafnyVcgProof.lean)), `correct_compile` ([DafnyCompilerProof](lean/CakeML/Compiler/Dafny/Proofs/DafnyCompilerProof.lean)), `dafny_compiler_compiled` ([DafnyCompilerCompile](lean/CakeML/Compiler/Dafny/Compilation/DafnyCompilerCompile.lean)) (the last one trusts Lean's compiler) | 773 | 29 Dec 2026 |
| 16, 23 (added) | Theorems that HOL4's tools generate for these milestones: the compiler and the two front ends as CakeML code, and the compiler as functions for HOL4's evaluator | (modules that end in `Thms`, with or without a number, and a few proved directly) | 5,160 | 30 Dec 2026 |
| 24 | Candle's standard kernel: the kernel functions and their CakeML code; an inference system with explicit theories ("Little Theories") that proves the same sequents as the standard one | `lift_ctxt_extends_extends'`, `drop_ctxt_extends_extends'` ([LittleTheoriesSyntaxNewSystem](lean/CakeML/Candle/Standard/Syntax/LittleTheories/LittleTheoriesSyntaxNewSystem.lean)), `ml_hol_kernelProg.candle_prog_thm` ([MlHolKernelProg](lean/CakeML/Candle/Standard/MlKernel/MlHolKernelProg.lean)), `ml_hol_init.kernel_init_thm` ([MlHolInit](lean/CakeML/Candle/Standard/MlKernel/MlHolInit.lean)) | 784 | 25 Dec 2026 |
| 25 | The read-eval-print loop: the compiler's own x64 and ARMv8 programs, which contain the compiler, the Candle prover and the loop, never fail when they start as specified | `replProof.semantics_prog_compiler_x64_prog` ([ReplProof](lean/CakeML/Compiler/Bootstrap/Compilation/X64/Proofs/ReplProof.lean)), `arm8ReplProof.semantics_prog_compiler_arm8_prog` ([Arm8ReplProof](lean/CakeML/Compiler/Bootstrap/Compilation/Arm8/Proofs/Arm8ReplProof.lean)) (both trust Lean's compiler) | 392 | 31 Dec 2026 |
| **Total** | | | **28,430** | |

Milestone 7 includes 328 theorems that the CakeML translator generates, 60 that a HOL4 script saves in a loop, and 10
correctness theorems of the monadic translator. Milestone 8 includes 210 theorems that HOL4's `cv` translator generates for
functions that are run inside the logic. Milestone 12 includes 60 theorems about big-number functions that a HOL4 script saves
under computed names. Milestone 15 includes 158 theorems and milestone 24 includes 133 that the CakeML translator generates.
The row "3, 5-7 (added)" holds theorems of earlier milestones that were found
missing later, because HOL4 saves them without a name in the script. The row "16, 23 (added)" holds the theorems that HOL4's tools generate for these two
milestones: 2,063 about the compiler as functions that HOL4 can run inside the logic, and 2,947 (compiler) and 150 (Dafny and Scheme front ends) which say that
generated CakeML code computes its function. Milestone 22 includes 15 theorems from two theories of milestone 21, which needed constants of milestone 22. The other milestones count only theorems written in the scripts.
Milestones are not finished in the order of their numbers. The dates are
the days when each milestone was finished or added to the library.

**Not here yet: 44 theorems of milestone 22** about the official ARMv8 model of ARM (three HOL4 scripts, marked `-` in `lean/THEORIES.tsv`). They are proved in Lean, but two
files of this library were replaced by their bare statements when they were checked. They follow when they have been built together with the whole library. CakeML's
own ARMv8 model, and the compiler's correctness for it, are here.

## What is checked, and what is not

- Lean checks every proof. There is no `sorry`, and no axiom is declared. (Eight files have the line `set_option warn.sorry false`, left over from writing the proofs; the check of all axioms covers them too.) All theorems in the table except 28 use only Lean's standard axioms: `propext`,
  `Classical.choice` and `Quot.sound`.
- **28 theorems also trust Lean's compiler** (`native_decide`), 1 of milestone 22, 2 of milestone 23 and 25 of milestone 25; `lean/COMPILER_TRUST.tsv` names them.
  Among them are the two final theorems about the read-eval-print loop, `replProof.semantics_prog_compiler_x64_prog` and `arm8ReplProof.semantics_prog_compiler_arm8_prog`.
  Their proofs run a large program inside the logic: the whole compiler, or its type inference. HOL4 runs the same programs with its evaluator `cv_compute`, whose
  code it trusts in the same way. In Lean's kernel such a run would take hours or more. Seven runs are done this way, and everything around them is checked by the kernel:
  that the evaluator is right, and that its input and output are the terms of the theorem. The compiler's correctness theorems of milestones 21 and 22 don't depend on this.
- Definitions and statements are translated from HOL4. In milestones 1 to 17, 20 and 24 the proofs of the theorems
  written in the scripts are new and were written for Lean. In the later milestones most theorems have HOL4's own proof, in one of two forms. In the first (files that import `CakeML.Hol4`), HOL4's proof script was rewritten
  with Lean tactics that act like HOL4's commands. In the second (`by replayed` or `by replayed_by_kernel`, about 6,900 theorems), the proof was recorded step by step and translated by a program. Lean's tactics `omega` and `grind`
  prove many facts about numbers in it again, because HOL4's record of them is very long. Where such a proof uses a lemma of an earlier milestone, it can use the Lean proof of that lemma in this library. These proofs lie in the
  `.proofs` files of `lean/CakeML/Replay/`. `ProofForm.lean` there explains the idea of the format, and
  `LoadProofs.lean` reads it. Lean's kernel checks every step when the files are
  loaded, so neither the program nor the files need to be trusted.
- The translation and the new proofs were written with AI models. Lean cannot check that a Lean statement means the same as the HOL4
  statement. Each milestone was therefore also compared with the HOL4 sources, and the errors found were corrected. Some errors
  can remain. If you find one, please open an issue.
- HOL4 leaves some values unspecified, for example the head of an empty list. Many of these are `opaque` constants in Lean, so that
  nothing more can be proved about them than in HOL4. `lean/ALLOW_OPAQUE.txt` lists all `opaque` constants.

## Build

You need [elan](https://github.com/leanprover/elan), which installs the right Lean version (4.28.0) by itself. The only
dependency is [Batteries](https://github.com/leanprover-community/batteries), which Lake downloads at the first build.

    cd lean
    lake build

The first build took 8 hours on a machine with 8 cores. It needs at least 16 GB of memory and 60 GB of free disk space. If the system stops a module because the memory is
short, run `lake build` again: it goes on where it stopped. To build one file with what it needs, name its module, for example `lake build CakeML.Semantics.Proofs.TypeSound`.

## Find your way

| Path | Contents |
|---|---|
| `lean/CakeML/` | One Lean module for each HOL4 theory, in folders that follow those of CakeML, and a few extra modules for generated code |
| `lean/CakeML/Prelude/` | The HOL4 library constants that CakeML uses |
| `lean/CakeML/Aux/` | Helper lemmas for the proofs |
| `lean/CakeML/Hol4/` | Lean tactics that act like HOL4's proof commands, and facts of HOL4's library under their HOL4 names |
| `lean/CakeML/Replay/` | HOL4's own proofs, translated, and the program that loads them |
| `lean/CvNativeEval.lean` | The evaluator that Lean compiles for the runs described above |
| `lean/COMPILER_TRUST.tsv` | The 28 theorems that also trust Lean's compiler |
| `lean/THEORIES.tsv` | The HOL4 script and the Lean module of each theory (`-`: no module, because the script states nothing or is not here yet) |
| `lean/NAMES.tsv` | The Lean name of each HOL4 theorem, constant and type (`-`: not translated). See the note below |
| `lean/CONVENTIONS.md` | How HOL4 types and notation are written in Lean (the general rules from milestone 1, and those for milestone 2) |

`NAMES.tsv` has 1,313 theorem names for which there is no Lean theorem; 305 of them are marked `-`. They are defining equations, such as
`head_def`, that HOL4 saves as theorems. In Lean the definition itself has this role, so there is nothing to prove.
Some HOL4 scripts use one theorem name twice. HOL4 then exports only the later theorem. Where the table tells the two apart, `theory$X` is the exported theorem
(in Lean mostly `X_2`), and `theory$X@N` is the earlier one, at line N of the script (in Lean mostly `X`). Until 28 December 2026 the Lean theorem for the earlier one had the statement of
the later one in nine cases, all in milestones 18 to 20. Now each has its own statement and proof.
A constructor is listed without the name of its type: `wordLang.Skip` in the table is `wordLang.prog.Skip` in Lean.

Most declarations have a comment with the HOL4 source; some of these comments shorten it, summarise it or give only its name. Some comments refer to `hol4/export`. That is the text of the
statements as HOL4 stores them, and it is not part of this repository.

## Source versions

| Component | Commit |
|---|---|
| CakeML | [`080a3bdd0ff4`](https://github.com/CakeML/cakeml/commit/080a3bdd0ff444663865436b59819714452f969d) (25 November 2026) |
| HOL4 | [`5da890e716bb`](https://github.com/HOL-Theorem-Prover/HOL/commit/5da890e716bb47caff1dd1adb23f074a83dd9ec2) (27 November 2026) |

## License

BSD 3-Clause, see `LICENSE`. The Lean code is translated from CakeML and HOL4 and quotes their sources in comments. Their
copyright notices are in `licenses/`.
