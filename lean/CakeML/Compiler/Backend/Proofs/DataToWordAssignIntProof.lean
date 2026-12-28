import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Proofs.DataToWordBignumProof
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
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Replay.ReplayedByKernel
import CakeML.Replay.DataToWordBignumProofs19

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_intProof
open HOL
open asm (Arith IDiv Imm NotLess arch_width arch_width_bits arith binop cmp reg_imm word_cmp)
open ast (Asr shift)
open backendProps (option_le smallnum_app)
open backend_common (SmallDiv SmallMod is_smallnum metadata smallnum_op)
open bvlSem (ref)
open closLang (IntOp IsSmallnum LessEq Mult int_op op)
open dataLang (op_requires_names)
open dataSem (cut_env cut_state_opt do_app do_stack limits stack_consumed v)
open data_to_word (Compare1_code Compare1_location Compare_code None ShiftVar SmallDivMod SmallnumDiv SmallnumDivCall SmallnumDivLoop SmallnumDivMod SmallnumDivMod_code SmallnumDivMod_location SmallnumMul SmallnumUnsignedDiv adjust_sets adjust_var assign assign_Smallnum config gc_kind shift_length small_int)
open data_to_word_gcProof (state_rel)
open data_to_word_memoryProof (memory_rel word_cmp_res)
open ffi (ffi_state)
open misc (good_dimindex)
open semanticPrimitives (Rval)
open sptree (fromAList insert lookup toAList union)
open stackLang (store_name)
open wordLang (Assign If Op exp prog)
open wordSem (Loc NotEnoughSpace Result StackFrame Word cut_envs env_to_list evaluate set_vars stack_frame stack_size word_loc)

/- HOL4: is_smallnum aw i ⇔ small_int (arch_width_bits aw) i -/
theorem is_smallnum_small_int (aw : arch_width) (i : Int) :
    is_smallnum aw i = small_int (arch_width_bits aw) i := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ (w ⇄ (dimindex (:α) − 1) && 3w = 0w ⇔ ¬w ' 0 ∧ ¬word_msb w) -/
theorem smallnum_ror_test {α : Type} [Nonempty α] (w : word α) :
    good_dimindex α → (word_and (word_ror w (dimindex α - 1)) (n2w 3) = n2w 0) = (¬fcp_index w 0 ∧ ¬word_msb w) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ (word_msb (Smallnum i) ⇔ i < 0) -/
theorem smallnum_msb {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      word_msb (data_to_word_memoryProof.Smallnum i : word α) = (i < int_of_num 0) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_vars [ra; rb] s = SOME [Word (Smallnum i); Word (Smallnum j)] ⇒
  inst (Arith (IDiv rq rr ra rb)) s = SOME (set_var rq (Word (i2w (i quot j))) (set_var rr (Word (Smallnum (i rem j))) s)) -/
theorem inst_IDiv_Smallnum {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (ra : Nat) (rb : Nat) (s : wordSem.state α γ ffi) (rq : Nat) (rr : Nat) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_vars [ra, rb] s =
                some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] →
      wordSem.inst (Arith (IDiv rq rr ra rb)) s =
        some
          (wordSem.set_var rq (Word (i2w (int_quot i j)))
            (wordSem.set_var rr (Word (data_to_word_memoryProof.Smallnum (int_rem i j))) s)) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_var (adjust_var v1) s = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) s = SOME (Word (Smallnum j)) ⇒
  (let
     r = i rem j;
     t = set_var 1 (Word (i2w (i quot j))) (set_var 3 (Word (Smallnum r)) s);
     tx = set_var 5 (Word (Smallnum r ⊕ Smallnum j)) t
   in
     evaluate (SmallDivMod is_mod v1 v2,s) =
     (NONE,if r = 0 then t else if r < 0 ⇎ j < 0 then if is_mod then set_var 3 (Word (Smallnum (i % j))) tx else set_var 1 (Word (i2w (i / j))) tx else tx)) -/
theorem evaluate_SmallDivMod {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (v1 : Nat) (s : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_var (adjust_var v1) s = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) s = some (Word (data_to_word_memoryProof.Smallnum j)) →
      let r := int_rem i j;
      let t :=
        wordSem.set_var 1 (Word (i2w (int_quot i j))) (wordSem.set_var 3 (Word (data_to_word_memoryProof.Smallnum r)) s);
      let tx :=
        wordSem.set_var 5 (Word (word_xor (data_to_word_memoryProof.Smallnum r) (data_to_word_memoryProof.Smallnum j))) t;
      evaluate (SmallDivMod is_mod v1 v2, s) =
        (none,
          if r = int_of_num 0 then t
          else
            if ¬(r < int_of_num 0) = (j < int_of_num 0) then
              if is_mod then wordSem.set_var 3 (Word (data_to_word_memoryProof.Smallnum (int_mod i j))) tx
              else wordSem.set_var 1 (Word (i2w (int_div i j))) tx
            else tx) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ get_var (adjust_var v1) s = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) s = SOME (Word (Smallnum j)) ⇒
  (let
     r = i rem j;
     locals = if r = 0 then s.locals else insert 5 (Word (Smallnum r ⊕ Smallnum j)) s.locals
   in
     evaluate (SmallDivMod is_mod v1 v2,s) =
     (NONE,s with locals := insert 1 (Word (i2w (if is_mod then i quot j else i / j))) (insert 3 (Word (Smallnum (if is_mod then i % j else i rem j))) locals))) -/
theorem evaluate_SmallDivMod_results {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (j : Int) (v1 : Nat) (s : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧
          small_int (dimindex α) j ∧
            ¬j = int_of_num 0 ∧
              wordSem.get_var (adjust_var v1) s = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) s = some (Word (data_to_word_memoryProof.Smallnum j)) →
      let r := int_rem i j;
      let locals :=
        if r = int_of_num 0 then wordSem.state.locals s
        else
          sptree.insert 5 (Word (word_xor (data_to_word_memoryProof.Smallnum r) (data_to_word_memoryProof.Smallnum j)))
            (wordSem.state.locals s);
      evaluate (SmallDivMod is_mod v1 v2, s) =
        (none,
          { s with
            locals :=
              sptree.insert 1 (Word (i2w (if is_mod then int_quot i j else int_div i j)))
                (sptree.insert 3 (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_rem i j)))
                  locals) }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ n < dimword (:α) ∧ d < dimword (:α) ∧ 2 * r + n DIV 2 ** (dimindex (:α) − 1) < dimword (:α) ∧ get_var 1 t = SOME (Word (n2w q)) ∧
  get_var 3 t = SOME (Word (n2w r)) ∧ get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
  (let
     trial = 2 * r + n DIV 2 ** (dimindex (:α) − 1)
   in
     evaluate (SmallnumDivLoop (dimindex (:α)) (SUC k),t) =
     evaluate
       (SmallnumDivLoop (dimindex (:α)) k,
        t with
        locals :=
          insert 1 (Word (n2w (2 * q + if trial < d then 0 else 1)))
            (insert 3 (Word (n2w (if trial < d then trial else trial − d))) (insert 5 (Word (n2w (2 * n))) t.locals)))) -/
theorem evaluate_SmallnumDivLoop_step {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (n : Nat) (d : Nat) (r : Nat) (t : wordSem.state α γ ffi) (q : Nat) (k : Nat) :
    good_dimindex α ∧
        n < dimword α ∧
          d < dimword α ∧
            2 * r + n / 2 ^ (dimindex α - 1) < dimword α ∧
              wordSem.get_var 1 t = some (Word (n2w q)) ∧
                wordSem.get_var 3 t = some (Word (n2w r)) ∧
                  wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      let trial := 2 * r + n / 2 ^ (dimindex α - 1);
      evaluate (SmallnumDivLoop (dimindex α) (Nat.succ k), t) =
        evaluate
          (SmallnumDivLoop (dimindex α) k,
            { t with
              locals :=
                sptree.insert 1 (Word (n2w (2 * q + if trial < d then 0 else 1)))
                  (sptree.insert 3 (Word (n2w (if trial < d then trial else trial - d)))
                    (sptree.insert 5 (Word (n2w (2 * n))) (wordSem.state.locals t))) }) := by
  replayed

/- HOL4: ∀k q r n d t.
    good_dimindex (:α) ∧ k ≤ dimindex (:α) ∧ n < dimword (:α) ∧ 0 < d ∧ d < dimword (:α) ∧ r < d ∧ r * 2 ** k + n DIV 2 ** (dimindex (:α) − k) < dimword (:α) ∧
    get_var 1 t = SOME (Word (n2w q)) ∧ get_var 3 t = SOME (Word (n2w r)) ∧ get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
    (let
       total = r * 2 ** k + n DIV 2 ** (dimindex (:α) − k)
     in
       ∃locals.
         evaluate (SmallnumDivLoop (dimindex (:α)) k,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (n2w (q * 2 ** k + total DIV d))) ∧
         lookup 3 locals = SOME (Word (n2w (total MOD d))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals) -/
theorem evaluate_SmallnumDivLoop {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (k : Nat) (q : Nat) (r : Nat) (n : Nat) (d : Nat) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        k ≤ dimindex α ∧
          n < dimword α ∧
            0 < d ∧
              d < dimword α ∧
                r < d ∧
                  r * 2 ^ k + n / 2 ^ (dimindex α - k) < dimword α ∧
                    wordSem.get_var 1 t = some (Word (n2w q)) ∧
                      wordSem.get_var 3 t = some (Word (n2w r)) ∧
                        wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      let total := r * 2 ^ k + n / 2 ^ (dimindex α - k);
      ∃ locals,
        evaluate (SmallnumDivLoop (dimindex α) k, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (n2w (q * 2 ^ k + total / d))) ∧
            lookup 3 locals = some (Word (n2w (total % d))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ n < dimword (:α) DIV 2 ∧ 0 < d ∧ d < dimword (:α) DIV 2 ∧
  get_var 5 t = SOME (Word (n2w n)) ∧ get_var 7 t = SOME (Word (n2w d)) ⇒
  ∃locals.
    evaluate (SmallnumUnsignedDiv c,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (n2w (n DIV d))) ∧
    lookup 3 locals = SOME (Word (n2w (n MOD d))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumUnsignedDiv {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (n : Nat) (d : Nat) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          n < dimword α / 2 ∧
            0 < d ∧
              d < dimword α / 2 ∧ wordSem.get_var 5 t = some (Word (n2w n)) ∧ wordSem.get_var 7 t = some (Word (n2w d)) →
      ∃ locals,
        evaluate (SmallnumUnsignedDiv c, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (n2w (n / d))) ∧
            lookup 3 locals = some (Word (n2w (n % d))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: evaluate (p,t) = (NONE,s) ⇒ ∀q. evaluate (Seq p q,t) = evaluate (q,s) -/
theorem evaluate_Seq_NONE {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (p : prog) (t : wordSem.state α γ ffi) (s : wordSem.state α γ ffi) :
    evaluate (p, t) = (none, s) → ∀ (q : prog), evaluate (wordLang.Seq p q, t) = evaluate (q, s) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ get_var in_reg t = SOME (Word (Smallnum i)) ⇒
  evaluate
    (If Less in_reg (Imm 0) (Assign out_reg (Op Sub [FALSE_CONST; ShiftVar (dimindex (:α)) Asr in_reg 1]))
       (Assign out_reg (ShiftVar (dimindex (:α)) Asr in_reg 1)),t) = (NONE,t with locals := insert out_reg (Word (n2w (Num (ABS i)))) t.locals) -/
theorem evaluate_SmallnumAbs {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (i : Int) (in_reg : Nat) (t : wordSem.state α γ ffi) (out_reg : Nat) :
    good_dimindex α ∧
        small_int (dimindex α) i ∧ wordSem.get_var in_reg t = some (Word (data_to_word_memoryProof.Smallnum i)) →
      evaluate
          (If asm.Less in_reg (Imm (int_of_num 0))
              (Assign out_reg (Op asm.Sub [wordLang.Const (int_of_num 0), ShiftVar (dimindex α) Asr in_reg 1]))
              (Assign out_reg (ShiftVar (dimindex α) Asr in_reg 1)),
            t) =
        (none, { t with locals := sptree.insert out_reg (Word (n2w (Num (ABS i)))) (wordSem.state.locals t) }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var 2 t = SOME (Word (Smallnum i)) ∧ get_var 4 t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumDivMod c,t) = (NONE,t with locals := locals) ∧ lookup 1 locals = SOME (Word (Smallnum (i / j))) ∧
    lookup 3 locals = SOME (Word (Smallnum (i % j))) ∧ ∀reg. EVEN reg ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumDivMod {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              ¬j = int_of_num 0 ∧
                wordSem.get_var 2 t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                  wordSem.get_var 4 t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumDivMod c, t) = (none, { t with locals := locals }) ∧
          lookup 1 locals = some (Word (data_to_word_memoryProof.Smallnum (int_div i j))) ∧
            lookup 3 locals = some (Word (data_to_word_memoryProof.Smallnum (int_mod i j))) ∧
              ∀ (reg : Nat), EVEN reg → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ ¬c.has_idiv ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var 0 t = SOME (Loc secn l) ∧ get_var 2 t = SOME (Word (Smallnum i)) ∧ get_var 4 t = SOME (Word (Smallnum j)) ⇒
  evaluate (SmallnumDivMod_code c,t) =
  (SOME (Result (Loc secn l) [Word (Smallnum (i / j)); Word (Smallnum (i % j))]),t with <|locals := LN; locals_size := SOME 0|>) -/
theorem evaluate_SmallnumDivMod_code {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (t : wordSem.state α γ ffi) (secn : Nat) (l : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  wordSem.get_var 0 t = some (Loc secn l) ∧
                    wordSem.get_var 2 t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                      wordSem.get_var 4 t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      evaluate (SmallnumDivMod_code c, t) =
        (some
            (Result (Loc secn l)
              [Word (data_to_word_memoryProof.Smallnum (int_div i j)),
                Word (data_to_word_memoryProof.Smallnum (int_mod i j))]),
          { t with locals := LN, locals_size := some 0 }) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ ¬c.has_idiv ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧
  j ≠ 0 ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  lookup SmallnumDivMod_location t.code = SOME (3,SmallnumDivMod_code c,md) ∧ cut_envs (adjust_sets names) t.locals = SOME (env1,env2) ∧
  env_to_list env2 t.permute = (saved_locals,next_permute) ⇒
  (let
     saved_stack = StackFrame t.locals_size (toAList env1) saved_locals NONE::t.stack;
     restored =
       t with
       <|locals := union (fromAList saved_locals) (fromAList (toAList env1)); permute := next_permute;
         stack_max :=
           OPTION_MAP2 MAX (OPTION_MAP2 MAX t.stack_max (stack_size saved_stack))
             (OPTION_MAP2 $+ (stack_size saved_stack) (lookup SmallnumDivMod_location t.stack_size))|>;
     results = [Word (Smallnum (i / j)); Word (Smallnum (i % j))]
   in
     evaluate (SmallnumDivCall is_mod secn l dest (SOME names) v1 v2,t) =
     (NONE,set_var (adjust_var dest) (Word (Smallnum (if is_mod then i % j else i / j))) (set_vars [1; 3] results restored))) -/
theorem evaluate_SmallnumDivCall {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (t : wordSem.state α γ ffi) (i : Int) (j : Int) (v1 : Nat) (v2 : Nat) (md : metadata) (names : spt Unit) (env1 : spt (word_loc α)) (env2 : spt (word_loc α)) (saved_locals : List (Nat × word_loc α)) (next_permute : Nat → Nat → Nat) (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
            ¬wordSem.state.termdep t = 0 ∧
              small_int (dimindex α) i ∧
                small_int (dimindex α) j ∧
                  ¬j = int_of_num 0 ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      lookup SmallnumDivMod_location (wordSem.state.code t) = some (3, SmallnumDivMod_code c, md) ∧
                        cut_envs (adjust_sets names) (wordSem.state.locals t) = some (env1, env2) ∧
                          env_to_list env2 (wordSem.state.permute t) = (saved_locals, next_permute) →
      let saved_stack :=
        StackFrame (wordSem.state.locals_size t) (toAList env1) saved_locals none :: wordSem.state.stack t;
      let restored :=
        { t with
          locals := union (fromAList saved_locals) (fromAList (toAList env1)),
          stack_max :=
            OPTION_MAP2 MAX (OPTION_MAP2 MAX (wordSem.state.stack_max t) (stack_size saved_stack))
              (OPTION_MAP2 HAdd.hAdd (stack_size saved_stack)
                (lookup SmallnumDivMod_location (wordSem.state.stack_size t))),
          permute := next_permute };
      let results :=
        [Word (data_to_word_memoryProof.Smallnum (int_div i j)), Word (data_to_word_memoryProof.Smallnum (int_mod i j))];
      evaluate (SmallnumDivCall is_mod secn l dest (some names) v1 v2, t) =
        (none,
          wordSem.set_var (adjust_var dest)
            (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_div i j)))
            (set_vars [1, 3] results restored)) := by
  replayed

/- HOL4: c.has_idiv ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧ get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumDiv c is_mod secn l dest names v1 v2,t) = (NONE,t with locals := locals) ∧
    lookup (adjust_var dest) locals = SOME (Word (Smallnum (if is_mod then i % j else i / j))) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumDiv {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) :
    data_to_word.recordtype.config.seldef.has_idiv c ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                    wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumDiv c is_mod secn l dest names v1 v2, t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals =
              some (Word (data_to_word_memoryProof.Smallnum (if is_mod then int_mod i j else int_div i j))) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧
  get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧ get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (SmallnumMul c dest v1 v2,t) = (NONE,t with locals := locals) ∧ lookup (adjust_var dest) locals = SOME (Word (Smallnum (i * j))) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_SmallnumMul {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (i : Int) (j : Int) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (dest : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (SmallnumMul c dest v1 v2, t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals = some (Word (data_to_word_memoryProof.Smallnum (i * j))) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed

/- HOL4: (smallop = SmallDiv ∨ smallop = SmallMod ⇒ c.has_idiv) ∧ good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ small_int (dimindex (:α)) i ∧
  small_int (dimindex (:α)) j ∧ smallnum_app smallop i j = SOME result ∧ get_var (adjust_var v1) t = SOME (Word (Smallnum i)) ∧
  get_var (adjust_var v2) t = SOME (Word (Smallnum j)) ⇒
  ∃locals.
    evaluate (FST (assign_Smallnum c secn smallop l dest names v1 v2),t) = (NONE,t with locals := locals) ∧
    lookup (adjust_var dest) locals = SOME (Word (case result of INL n => Smallnum n | INR T => 2w | INR F => 0w)) ∧
    ∀reg. EVEN reg ∧ reg ≠ adjust_var dest ⇒ lookup reg locals = lookup reg t.locals -/
theorem evaluate_assign_Smallnum {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (smallop : smallnum_op) (c : config) (i : Int) (j : Int) (result : Int ⊕ Prop) (v1 : Nat) (t : wordSem.state α γ ffi) (v2 : Nat) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) :
    (smallop = SmallDiv ∨ smallop = SmallMod → data_to_word.recordtype.config.seldef.has_idiv c) ∧
        good_dimindex α ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                smallnum_app smallop i j = some result ∧
                  wordSem.get_var (adjust_var v1) t = some (Word (data_to_word_memoryProof.Smallnum i)) ∧
                    wordSem.get_var (adjust_var v2) t = some (Word (data_to_word_memoryProof.Smallnum j)) →
      ∃ locals,
        evaluate (Prod.fst (assign_Smallnum c secn smallop l dest names v1 v2), t) = (none, { t with locals := locals }) ∧
          lookup (adjust_var dest) locals =
              some
                (Word
                  (match result with
                  | .inl n => data_to_word_memoryProof.Smallnum n
                  | .inr v1 => if v1 then n2w 2 else n2w 0)) ∧
            ∀ (reg : Nat), EVEN reg ∧ ¬reg = adjust_var dest → lookup reg locals = lookup reg (wordSem.state.locals t) := by
  replayed_by_kernel

/- HOL4: op = IntOp (IsSmallnum allow_neg) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_IsSmallnum {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (allow_neg : Prop) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp (IsSmallnum allow_neg) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ ¬c.has_idiv ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧
  small_int (dimindex (:α)) (if is_mod then i % j else i / j) ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  cut_env names s.locals = SOME retained_locals ∧ stack_consumed s.stack_frame_sizes s.limits op vs = lookup SmallnumDivMod_location s.stack_frame_sizes ⇒
  ∃r. evaluate (SmallnumDivCall is_mod secn l dest (SOME names) v1 v2,t) = (NONE,r) ∧
      state_rel c l1 l2 (set_var dest (Number (if is_mod then i % j else i / j)) (do_stack op vs (s with locals := retained_locals))) r NONE locs -/
theorem SmallnumDivCall_state_rel {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (j : Int) (is_mod : Prop) (v1 : Nat) (v2 : Nat) (names : spt Unit) (retained_locals : spt v) (op : closLang.op) (vs : List v) (secn : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬data_to_word.recordtype.config.seldef.has_idiv c ∧
          ¬wordSem.state.termdep t = 0 ∧
            small_int (dimindex α) i ∧
              small_int (dimindex α) j ∧
                ¬j = int_of_num 0 ∧
                  small_int (dimindex α) (if is_mod then int_mod i j else int_div i j) ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      cut_env names (dataSem.state.locals s) = some retained_locals ∧
                        stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) op vs =
                          lookup SmallnumDivMod_location (dataSem.state.stack_frame_sizes s) →
      ∃ r,
        evaluate (SmallnumDivCall is_mod secn l dest (some names) v1 v2, t) = (none, r) ∧
          state_rel c l1 l2
            (dataSem.set_var dest (v.Number (if is_mod then int_mod i j else int_div i j))
              (do_stack op vs { s with locals := retained_locals }))
            r none locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ t.termdep ≠ 0 ∧ small_int (dimindex (:α)) i ∧ small_int (dimindex (:α)) j ∧ j ≠ 0 ∧ k = (if is_mod then i % j else i / j) ∧
  small_int (dimindex (:α)) k ∧ get_vars [adjust_var v1; adjust_var v2] t = SOME [Word (Smallnum i); Word (Smallnum j)] ∧
  cut_env names s.locals = SOME retained_locals ∧ stack_consumed s.stack_frame_sizes s.limits op vs = lookup SmallnumDivMod_location s.stack_frame_sizes ⇒
  ∃r. evaluate (SmallnumDiv c is_mod secn l dest (SOME names) v1 v2,t) = (NONE,r) ∧
      state_rel c l1 l2 (set_var dest (Number k) (do_stack op vs (s with locals := retained_locals))) r NONE locs -/
theorem SmallnumDiv_state_rel {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (j : Int) (k : Int) (is_mod : Prop) (v1 : Nat) (v2 : Nat) (names : spt Unit) (retained_locals : spt v) (op : closLang.op) (vs : List v) (secn : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬wordSem.state.termdep t = 0 ∧
          small_int (dimindex α) i ∧
            small_int (dimindex α) j ∧
              ¬j = int_of_num 0 ∧
                (k = if is_mod then int_mod i j else int_div i j) ∧
                  small_int (dimindex α) k ∧
                    wordSem.get_vars [adjust_var v1, adjust_var v2] t =
                        some [Word (data_to_word_memoryProof.Smallnum i), Word (data_to_word_memoryProof.Smallnum j)] ∧
                      cut_env names (dataSem.state.locals s) = some retained_locals ∧
                        stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) op vs =
                          lookup SmallnumDivMod_location (dataSem.state.stack_frame_sizes s) →
      ∃ r,
        evaluate (SmallnumDiv c is_mod secn l dest (some names) v1 v2, t) = (none, r) ∧
          state_rel c l1 l2 (dataSem.set_var dest (v.Number k) (do_stack op vs { s with locals := retained_locals })) r
            none locs := by
  replayed

/- HOL4: (∃smallop. op = IntOp (Smallnum smallop)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Smallnum {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ smallop, op = IntOp (closLang.Smallnum smallop)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i,Word w)::vars) ∧ word_bit 0 w ∧ good_dimindex (:α) ⇒
  ¬small_int (dimindex (:α)) i -/
theorem memory_rel_small_int {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i : Int) (w : word α) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm ((v.Number i, Word w) :: vars) ∧ word_bit 0 w ∧ good_dimindex α →
      ¬small_int (dimindex α) i := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 + i2) ⇒ Smallnum i1 + Smallnum i2 = Smallnum (i1 + i2) -/
theorem small_int_Smallnum_add {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 + i2) →
      (word_add (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        data_to_word_memoryProof.Smallnum (i1 + i2) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) i ⇒ INT_MIN (:α) ≤ 2 * i ∧ 2 * i ≤ INT_MAX (:α) -/
theorem small_int_INT_MIN_MAX {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α ∧ small_int (dimindex α) i →
      integer_word.INT_MIN α ≤ int_of_num 2 * i ∧ int_of_num 2 * i ≤ integer_word.INT_MAX α := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 + i2) ∧ small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  w2i (Smallnum i1 + Smallnum i2) = w2i (Smallnum i1) + w2i (Smallnum i2) -/
theorem small_int_w2i_Smallnum_add {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 + i2) ∧ small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      w2i (word_add (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        w2i (data_to_word_memoryProof.Smallnum i1 : word α) + w2i (data_to_word_memoryProof.Smallnum i2 : word α) := by
  replayed

/- HOL4: state_rel c l1 l2 s t xs locs ⇒ (s.limits.arch_64_bit ⇔ dimindex (:α) = 64) -/
theorem state_rel_IMP_arch_64_bit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (xs : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t xs locs → limits.arch_64_bit (dataSem.state.limits s) = (dimindex α = 64) := by
  replayed

/- HOL4: op = IntOp Add ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Add {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Add →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: good_dimindex (:α) ∧ small_int (dimindex (:α)) (i1 − i2) ∧ small_int (dimindex (:α)) i1 ∧ small_int (dimindex (:α)) i2 ⇒
  w2i (Smallnum i1 − Smallnum i2) = w2i (Smallnum i1) − w2i (Smallnum i2) -/
theorem small_int_w2i_Smallnum_sub {α : Type} [Nonempty α] (i1 : Int) (i2 : Int) :
    good_dimindex α ∧ small_int (dimindex α) (i1 - i2) ∧ small_int (dimindex α) i1 ∧ small_int (dimindex α) i2 →
      w2i (word_sub (data_to_word_memoryProof.Smallnum i1) (data_to_word_memoryProof.Smallnum i2) : word α) =
        w2i (data_to_word_memoryProof.Smallnum i1 : word α) - w2i (data_to_word_memoryProof.Smallnum i2 : word α) := by
  replayed

/- HOL4: ∀w1 w2. ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 ⇒ ¬word_bit 0 (w1 + -1w * w2) -/
theorem word_bit_0_sub_lemma {α : Type} [Nonempty α] (w1 : word α) (w2 : word α) :
    ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 → ¬word_bit 0 (word_add w1 (word_mul (word_2comp (n2w 1)) w2)) := by
  replayed

/- HOL4: op = IntOp Sub ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Sub {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Sub →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: 4 * j DIV 2 = 2 * j -/
theorem quad_times_div_half_double (j : Nat) : 4 * j / 2 = 2 * j := by
  replayed

/- HOL4: ∀w w'. w2n w * w2n w' < (dimword (:α))² -/
theorem w2n_mul_less {α : Type} [Nonempty α] (w : word α) (w' : word α) : w2n w * w2n w' < dimword α ^ 2 := by
  replayed

/- HOL4: op = IntOp Mult ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Mult {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp Mult →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: word_bit 0 (w1 ⋙ (dimindex (:α) − 1)) ⇔ word_msb w1 -/
theorem word_bit_lsr_dimindex_1 {α : Type} [Nonempty α] (w1 : word α) :
    word_bit 0 (word_lsr w1 (dimindex α - 1)) = word_msb w1 := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var a1 s.locals = SOME (Number i1) ∧ lookup (adjust_var a1) t.locals = SOME v1 ⇒
  ∃w1.
    v1 = Word w1 ∧ (¬word_bit 0 w1 ⇔ small_int (dimindex (:α)) i1) ∧
    (¬word_msb w1 ∧ ¬word_bit 0 w1 ⇒ 0 ≤ i1 ∧ w1 = n2w (2 * Num i1)) -/
theorem state_rel_Number_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (a1 : Nat) (i1 : Int) (v1 : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var a1 (dataSem.state.locals s) = some (v.Number i1) ∧
          lookup (adjust_var a1) (wordSem.state.locals t) = some v1 →
      ∃ w1,
        v1 = Word w1 ∧
          (¬word_bit 0 w1) = small_int (dimindex α) i1 ∧
            (¬word_msb w1 ∧ ¬word_bit 0 w1 → int_of_num 0 ≤ i1 ∧ w1 = n2w (2 * Num i1)) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var v s.locals = SOME (Number i) ∧ lookup (adjust_var v) t.locals = SOME value ∧ small_int (dimindex (:α)) i ⇒
  value = Word (Smallnum i) -/
theorem state_rel_Number_Smallnum {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (v : Nat) (i : Int) (value : word_loc α) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var v (dataSem.state.locals s) = some (dataSem.v.Number i) ∧
          lookup (adjust_var v) (wordSem.state.locals t) = some value ∧ small_int (dimindex α) i →
      value = Word (data_to_word_memoryProof.Smallnum i) := by
  replayed

/- HOL4: get_var 1 s = SOME (Word w) ⇒
  evaluate (if native then If Less 1 (Imm 0) negative positive else negative,s) = evaluate (if native ∧ ¬word_msb w then positive else negative,s) -/
theorem evaluate_If_Less_0 {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (s : wordSem.state α γ ffi) (w : word α) (native : Prop) (negative : prog) (positive : prog) :
    wordSem.get_var 1 s = some (Word w) →
      evaluate (if native then If asm.Less 1 (Imm (int_of_num 0)) negative positive else negative, s) =
        evaluate (if native ∧ ¬word_msb w then positive else negative, s) := by
  replayed

/- HOL4: op = IntOp Div ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Div {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Div →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = IntOp Mod ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Mod {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Mod →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: memory_rel c be ts refs sp st m dm ((Number i1,Word v1)::(Number i2,Word v2)::vars) ∧ dm = t.mdomain ∧ m = t.memory ∧
  st = t.store ∧ (¬word_bit 0 v1 ⇒ word_bit 0 v2) ∧ shift_length c < dimindex (:α) ∧
  (∃md. lookup Compare1_location t.code = SOME (4,Compare1_code c,md)) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
  get_var 2 t = SOME (Word v1) ∧ get_var 4 t = SOME (Word v2) ∧ dimword (:α) < t.clock ∧ c.len_size ≠ 0 ∧
  c.len_size < dimindex (:α) ∧ good_dimindex (:α) ⇒
  ∃ck smx.
    evaluate (Compare_code c,t) =
    (SOME (Result (Loc l1 l2) [Word (word_cmp_res i1 i2)]),
     t with <|clock := ck; locals := LN; locals_size := SOME 0; stack_max := smx|>) ∧
    option_le smx
      (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (lookup Compare1_location t.stack_size))) -/
theorem Compare_code_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Int) (v1 : word α) (i2 : Int) (v2 : word α) (vars : List (v × word_loc α)) (t : wordSem.state α γ ffi) (l1 : Nat) (l2 : Nat) :
    memory_rel c be ts refs sp st m dm ((v.Number i1, Word v1) :: (v.Number i2, Word v2) :: vars) ∧
        dm = wordSem.state.mdomain t ∧
          m = wordSem.state.memory t ∧
            st = wordSem.state.store t ∧
              (¬word_bit 0 v1 → word_bit 0 v2) ∧
                shift_length c < dimindex α ∧
                  (∃ md, lookup Compare1_location (wordSem.state.code t) = some (4, Compare1_code c, md)) ∧
                    wordSem.get_var 0 t = some (Loc l1 l2) ∧
                      wordSem.get_var 2 t = some (Word v1) ∧
                        wordSem.get_var 4 t = some (Word v2) ∧
                          dimword α < wordSem.state.clock t ∧
                            ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
                              data_to_word.recordtype.config.seldef.len_size c < dimindex α ∧ good_dimindex α →
      ∃ ck smx,
        evaluate (Compare_code c, t) =
            (some (Result (Loc l1 l2) [Word (word_cmp_res i1 i2)]),
              { t with locals := LN, locals_size := some 0, stack_max := smx, clock := ck }) ∧
          option_le smx
            (OPTION_MAP2 MAX (wordSem.state.stack_max t)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                (lookup Compare1_location (wordSem.state.stack_size t)))) := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (word_cmp NotLess 1w (word_cmp_res i i') ⇔ i ≤ i') -/
theorem word_cmp_NotLess_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → word_cmp NotLess (n2w 1 : word α) (word_cmp_res i i') = (i ≤ i') := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (¬word_cmp NotLess 1w (word_cmp_res i i') ⇔ i' < i) -/
theorem word_cmp_not_NotLess_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → (¬word_cmp NotLess (n2w 1 : word α) (word_cmp_res i i')) = (i' < i) := by
  replayed

/- HOL4: ∀i i'. good_dimindex (:α) ⇒ (¬word_cmp Less (word_cmp_res i i') 1w ⇔ i' ≤ i) -/
theorem not_word_cmp_Less_word_cmp_res {α : Type} [Nonempty α] (i : Int) (i' : Int) :
    good_dimindex α → (¬word_cmp asm.Less (word_cmp_res i i' : word α) (n2w 1)) = (i' ≤ i) := by
  replayed

/- HOL4: op = IntOp Less ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Less {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp closLang.Less →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: op = IntOp LessEq ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LessEq {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp LessEq →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃i. op = IntOp (Const i)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Const {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ i, op = IntOp (closLang.Const i)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  replayed

/- HOL4: op = IntOp Add ∨ (∃i. op = IntOp (Const i)) ∨ op = IntOp Div ∨ op = IntOp (IsSmallnum allow_neg) ∨ op = IntOp Less ∨ op = IntOp LessEq ∨ op = IntOp Mod ∨
  op = IntOp Mult ∨ (∃smallop. op = IntOp (Smallnum smallop)) ∨ op = IntOp Sub ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (allow_neg : Prop) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = IntOp int_op.Add ∨
        (∃ i, op = IntOp (closLang.Const i)) ∨
          op = IntOp int_op.Div ∨
            op = IntOp (IsSmallnum allow_neg) ∨
              op = IntOp closLang.Less ∨
                op = IntOp LessEq ∨
                  op = IntOp int_op.Mod ∨
                    op = IntOp Mult ∨ (∃ smallop, op = IntOp (closLang.Smallnum smallop)) ∨ op = IntOp int_op.Sub →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

/- HOL4: (∃i. op = IntOp i) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_IntOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ i, op = IntOp i) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  replayed

end data_to_word_assign_intProof
