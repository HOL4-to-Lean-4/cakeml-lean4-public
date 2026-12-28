# CakeML in Lean 4

This project translates [CakeML](https://cakeml.org), a verified implementation of ML, from the HOL4 theorem prover to Lean 4.
The goal is the whole development, up to the correctness theorem of the compiler. This repository shows the progress: it
receives one update for each finished milestone. The work is not complete, and names and files can still change.

## Progress

A milestone is a group of HOL4 theories. Each theory is translated whole, except constants that HOL4 generates by itself and
that no statement needs (`lean/CONVENTIONS.md`, section 11), and then proved.
There is one exception: milestone 16 holds only the hand-written part of its theories. "Theorems proved" counts the HOL4 theorems that are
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
| 16 | The compiler backend as one function from source code to machine code, the encoders for five processor families, the printers and serialisers of the compiler's data, and the hand-written part of the compiler's translation to CakeML code. All of its 1,048 hand-written theorems are here. The theorems that HOL4's tools generate for this part are not translated | `to_target_thm` ([BackendPasses](lean/CakeML/Compiler/Backend/BackendPasses.lean)), `encode_backend_config_thm` ([BackendEncDec](lean/CakeML/Compiler/Backend/Serialiser/BackendEncDec.lean)), `x64_config_v_thm` ([X64Prog](lean/CakeML/Compiler/Bootstrap/Translation/X64Prog.lean)) | 1,048 | 28 Dec 2026 |
| 17 | The step from BVI to dataLang, with its passes for liveness, simplification and space; the assembler, which turns labelled assembly into machine code | `bvi_to_dataProof.compile_prog_semantics` ([BviToDataProof](lean/CakeML/Compiler/Backend/Proofs/BviToDataProof.lean)), `lab_to_targetProof.semantics_compile` ([LabToTargetProof](lean/CakeML/Compiler/Backend/Proofs/LabToTargetProof.lean)) | 744 | 27 Dec 2026 |
| 18 | The garbage collectors (copying, generational, partial), and how the values of dataLang lie in the memory of wordLang | `gen_gc_partial.partial_gc_related` ([GenGcPartial](lean/CakeML/Compiler/Backend/Gc/GenGcPartial.lean)), `data_to_word_memoryProof.gc_combined_thm` ([DataToWordMemoryProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordMemoryProof.lean)) | 972 | 28 Dec 2026 |
| 19 | The step from dataLang to wordLang: every operation, the calls of the garbage collector, and the arithmetic on big numbers | `data_to_wordProof.compile_semantics` ([DataToWordProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordProof.lean)), `data_to_word_gcProof.state_rel_gc_gen` ([DataToWordGcProof](lean/CakeML/Compiler/Backend/Proofs/DataToWordGcProof.lean)) | 1,069 | 28 Dec 2026 |
| 20 | The passes from stackLang to labelled assembly (memory allocation and garbage collection, stack removal, register names, calls), and the semantics of labelled assembly and of the target machine | `stack_to_labProof.full_make_init_semantics` ([StackToLabProof](lean/CakeML/Compiler/Backend/Proofs/StackToLabProof.lean)), `stack_allocProof.compile_semantics` ([StackAllocProof](lean/CakeML/Compiler/Backend/Proofs/StackAllocProof.lean)), `stack_removeProof.compile_semantics` ([StackRemoveProof](lean/CakeML/Compiler/Backend/Proofs/StackRemoveProof.lean)) | 573 | 27 Dec 2026 |
| 24 | Candle's standard kernel: the kernel functions and their CakeML code; an inference system with explicit theories ("Little Theories") that proves the same sequents as the standard one | `lift_ctxt_extends_extends'`, `drop_ctxt_extends_extends'` ([LittleTheoriesSyntaxNewSystem](lean/CakeML/Candle/Standard/Syntax/LittleTheories/LittleTheoriesSyntaxNewSystem.lean)), `ml_hol_kernelProg.candle_prog_thm` ([MlHolKernelProg](lean/CakeML/Candle/Standard/MlKernel/MlHolKernelProg.lean)), `ml_hol_init.kernel_init_thm` ([MlHolInit](lean/CakeML/Candle/Standard/MlKernel/MlHolInit.lean)) | 784 | 25 Dec 2026 |
| **Total** | | | **21,094** | |

Milestone 7 includes 328 theorems that the CakeML translator generates, 60 that a HOL4 script saves in a loop, and 10
correctness theorems of the monadic translator. Milestone 8 includes 210 theorems that HOL4's `cv` translator generates for
functions that are run inside the logic. Milestone 12 includes 60 theorems about big-number functions that a HOL4 script saves
under computed names. Milestone 15 includes 158 theorems and milestone 24 includes 133 that the CakeML translator generates.
The row "3, 5-7 (added)" holds theorems of earlier milestones that were found
missing later, because HOL4 saves them without a name in the script. The other milestones count only theorems written in the scripts.
Milestones are not finished in the order of their numbers. The dates are
the days when each milestone was finished or added to the library.

## What is checked, and what is not

- Lean checks every proof. There is no `sorry`. The theorems use only Lean's standard axioms: `propext`,
  `Classical.choice` and `Quot.sound`.
- Definitions and statements are translated from HOL4. Most proofs are new and were written for Lean. In milestones 18 and 19,
  1,731 theorems (`by replayed` or `by replayed_by_kernel`) have HOL4's own proof, recorded step by step and translated by a program. Lean's tactics `omega` and `grind`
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

The first build takes an estimated two and a half hours on a machine with 4 cores and 16 GB of memory, and the compiled files need about 15 GB of disk space.

## Find your way

| Path | Contents |
|---|---|
| `lean/CakeML/` | One Lean module for each HOL4 theory, in folders that follow those of CakeML, and a few extra modules for generated code |
| `lean/CakeML/Prelude/` | The HOL4 library constants that CakeML uses |
| `lean/CakeML/Aux/` | Helper lemmas for the proofs |
| `lean/CakeML/Replay/` | HOL4's own proofs, translated, and the program that loads them |
| `lean/THEORIES.tsv` | The HOL4 script and the Lean module of each theory |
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
