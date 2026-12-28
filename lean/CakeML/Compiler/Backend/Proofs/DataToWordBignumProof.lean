import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Proofs.DataToWordBignumProofDefs
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Basis.Pure.Mllist
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordDepthProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordDepth
import CakeML.Replay.DataToWordBignumProofs19

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_bignumProof
open HOL
open asm (arch_width arch_width_bits)
open backendProps (option_le)
open backend_common (metadata)
open bvlSem (ref)
open dataSem (bignum_digits bignum_size cut_env cut_state_opt get_vars limits no_thunks_in_refs size_of_heap size_of_heap_args v)
open data_to_word (AddNumSize AnyArith_call_tree AnyArith_code AnyHeader Bignum_location LongDiv1_code LongDiv1_location LongDiv_code None Replicate_code Replicate_location adjust_sets adjust_var config gc_kind get_names list_Seq small_int structure_le)
open data_to_word_gcProof (cut_locals state_rel)
open data_to_word_memoryProof (Bignum Smallnum get_real_addr store_list tag)
open ffi (ffi_state)
open gc_shared (Unused heap_element heap_lookup)
open mc_multiword (mc_header)
open misc (good_dimindex word_list)
open multiword (b2n single_div_full single_div_loop)
open set_sep (STAR fun2set)
open sptree (fromList insert lookup)
open stackLang (NextFree OtherHeap Temp store_name)
open wordLang (Assign Call Const Move MustTerminate Skip exp prog)
open wordSem (Loc MustTerminate_limit NotEnoughSpace Result StackFrame Word evaluate push_env result set_store set_var stack_frame stack_size word_loc)
open word_bignum (compile mc_iop_code mini)
open word_bignumProof (code_rel div_code_assum)
open word_depth (call_tree max_depth)

/- HOL4: ∀xs a frame m dm. (word_list a xs * frame) (fun2set (m,dm)) ⇒ store_list a xs m dm = SOME m -/
theorem word_list_IMP_store_list {α : Type} [Nonempty α] (xs : List (word_loc α)) (a : word α) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) :
    STAR (word_list a xs) frame (fun2set (m, dm)) → store_list a xs m dm = some m := by
  replayed

/- HOL4: (∀v1. i2mw v ≠ (F,[v1])) ∧ (∀v1. i2mw v ≠ (T,[v1])) ∧ small_int (dimindex (:α)) v ∧ good_dimindex (:α) ⇒ v = 0 -/
theorem i2mw_small_int_IMP_0 {α : Type} [Nonempty α] (v : Int) :
    (∀ (v1 : word α), ¬i2mw v = (False, [v1])) ∧
        (∀ (v1 : word α), ¬i2mw v = (True, [v1])) ∧ small_int (dimindex α) v ∧ good_dimindex α →
      v = int_of_num 0 := by
  replayed

/- HOL4: state_rel c r1 r2 s t (SOME [x]) locs ∧ small_int (dimindex (:α)) i ⇒
  state_rel c r1 r2 s t (SOME [(Number i,Word (Smallnum i))]) locs -/
theorem state_rel_Number_small_int {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (r1 : Nat) (r2 : Nat) (s : dataSem.state β γ) (t : wordSem.state α β γ) (x : v × word_loc α) (locs : List (Nat × Nat)) (i : Int) :
    state_rel c r1 r2 s t (some [x]) locs ∧ small_int (dimindex α) i →
      state_rel c r1 r2 s t (some [(v.Number i, Word (Smallnum i))]) locs := by
  replayed

/- HOL4: heap_lookup a (Unused k::hb) = SOME (Bignum j) ⇔ k + 1 ≤ a ∧ heap_lookup (a − (k + 1)) hb = SOME (Bignum j) -/
theorem heap_lookup_Unused_Bignum {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (k : Nat) (hb : List (heap_element α (tag × List (word_loc β)))) (j : Int) :
    (heap_lookup a (heap_element.Unused k :: hb) = some (Bignum j)) =
      (k + 1 ≤ a ∧ heap_lookup (a - (k + 1)) hb = some (Bignum j)) := by
  replayed

/- HOL4: push_env (insert 0 x LN,LN) NONE t =
  t with
  <|stack := StackFrame t.locals_size [(0,x)] [] NONE::t.stack;
    stack_max := OPTION_MAP2 MAX t.stack_max (stack_size (StackFrame t.locals_size [(0,x)] [] NONE::t.stack));
    permute := (λn. t.permute (n + 1))|> -/
theorem push_env_insert_0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x : word_loc α) (t : wordSem.state α β γ) :
    push_env (sptree.insert 0 x LN, LN) none t =
      { t with
        stack := StackFrame (wordSem.state.locals_size t) [(0, x)] [] none :: wordSem.state.stack t,
        stack_max :=
          OPTION_MAP2 MAX (wordSem.state.stack_max t)
            (stack_size (StackFrame (wordSem.state.locals_size t) [(0, x)] [] none :: wordSem.state.stack t)),
        permute := fun n => wordSem.state.permute t (n + 1) } := by
  replayed

/- HOL4: 2 * LENGTH (SND (i2mw i)) + 1 < dimword (:α) ⇒ (mc_header (i2mw i) = 0w ⇔ i = 0) -/
theorem mc_header_i2mw_eq_0w {α : Type} [Nonempty α] (i : Int) :
    (2 : Nat) * LENGTH (Prod.snd (i2mw i : Prop × List (word α)) : List (word α)) + (1 : Nat) < dimword α →
      ((mc_header (i2mw i) : mc_multiword.W α) = n2w 0) = (i = int_of_num 0) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ ∃k. MustTerminate_limit (:α) = 10 * dimword (:α) * dimword (:α) + 10 * dimword (:α) + 100 + k -/
theorem MustTerminate_limit_eq {α : Type} [Nonempty α] :
    good_dimindex α → ∃ k, MustTerminate_limit α = 10 * dimword α * dimword α + 10 * dimword α + 100 + k := by
  replayed

/- HOL4: SND (i2mw i) = [] ⇔ i = 0 -/
theorem SND_i2mw_NIL {α : Type} [Nonempty α] (i : Int) :
    ((Prod.snd (i2mw i : Prop × List (word α)) : List (word α)) = []) = (i = int_of_num 0) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ 1w && x ⋙ 4 = if word_bit 4 x then 1w else 0w -/
theorem get_sign_word_lemma {α : Type} [Nonempty α] (x : word α) :
    good_dimindex α → word_and (n2w 1) (word_lsr x 4) = if word_bit 4 x then n2w 1 else n2w 0 := by
  replayed

/- HOL4: (if b then 1w else 0w) = b2w b -/
theorem if_eq_b2w {α : Type} [Nonempty α] (b : Prop) : (if b then n2w 1 else n2w 0 : word α) = b2w b := by
  by_cases h : b <;> simp [HOL.b2w, h]

/- HOL4: option_le a b ⇒ OPTION_MAP2 MAX a b = b -/
theorem option_le_max_dest (a : Option Nat) (b : Option Nat) : option_le a b → OPTION_MAP2 MAX a b = b := by
  replayed

/- HOL4: OPTION_MAP2 MAX a b = OPTION_MAP2 MAX b a -/
theorem option_map_max_comm (a : Option Nat) (b : Option Nat) : OPTION_MAP2 MAX a b = OPTION_MAP2 MAX b a := by
  replayed

/- HOL4: (if c then 0 else 1) = b2n (¬c) -/
theorem b2n_not (c : Prop) : (if c then 0 else 1) = b2n ¬c := by
  by_cases h : c <;> simp [multiword.b2n, h]

/- HOL4: ∀k n1 n2 m i1 i2 t2 r1 r2 m1 is1 c.
    single_div_loop (n2w k,[n1; n2],m,[i1; i2]) = (m1,is1) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    (∃md. lookup LongDiv1_location t2.code = SOME (7,LongDiv1_code c,md)) ∧ lookup 0 t2.locals = SOME (Loc r1 r2) ∧
    lookup 2 t2.locals = SOME (Word (n2w k)) ∧ lookup 4 t2.locals = SOME (Word n2) ∧
    lookup 6 t2.locals = SOME (Word n1) ∧ lookup 8 t2.locals = SOME (Word m) ∧ lookup 10 t2.locals = SOME (Word i1) ∧
    lookup 12 t2.locals = SOME (Word i2) ∧ k < dimword (:α) ∧ k < t2.clock ∧ good_dimindex (:α) ∧ ¬c.has_longdiv ⇒
    ∃j1 j2 max.
      is1 = [j1; j2] ∧
      evaluate (LongDiv1_code c,t2) =
      (SOME (Result (Loc r1 r2) [Word m1]),
       t2 with
       <|clock := t2.clock − k; locals := LN; locals_size := SOME 0; stack_max := max;
         store := t2.store⟨Temp 28w ↦ Word (HD is1)⟩|>) ∧
      (max = t2.stack_max ∨
       max =
       OPTION_MAP2 MAX t2.stack_max (OPTION_MAP2 $+ (stack_size t2.stack) (lookup LongDiv1_location t2.stack_size))) -/
theorem LongDiv1_thm' {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (k : Nat) (n1 : word α) (n2 : word α) (m : word α) (i1 : word α) (i2 : word α) (t2 : wordSem.state α γ ffi) (r1 : Nat) (r2 : Nat) (m1 : word α) (is1 : List (word α)) (c : config) :
    single_div_loop (n2w k, [n1, n2], m, [i1, i2]) = (m1, is1) ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          (∃ md, lookup LongDiv1_location (wordSem.state.code t2) = some (7, LongDiv1_code c, md)) ∧
            lookup 0 (wordSem.state.locals t2) = some (Loc r1 r2) ∧
              lookup 2 (wordSem.state.locals t2) = some (Word (n2w k)) ∧
                lookup 4 (wordSem.state.locals t2) = some (Word n2) ∧
                  lookup 6 (wordSem.state.locals t2) = some (Word n1) ∧
                    lookup 8 (wordSem.state.locals t2) = some (Word m) ∧
                      lookup 10 (wordSem.state.locals t2) = some (Word i1) ∧
                        lookup 12 (wordSem.state.locals t2) = some (Word i2) ∧
                          k < dimword α ∧
                            k < wordSem.state.clock t2 ∧
                              good_dimindex α ∧ ¬data_to_word.recordtype.config.seldef.has_longdiv c →
      ∃ j1 j2 max,
        is1 = [j1, j2] ∧
          evaluate (LongDiv1_code c, t2) =
              (some (Result (Loc r1 r2) [Word m1]),
                { t2 with
                  locals := LN, locals_size := some 0,
                  store := FUPDATE (wordSem.state.store t2) (Temp (n2w 28), Word (HD is1)), stack_max := max,
                  clock := wordSem.state.clock t2 - k }) ∧
            (max = wordSem.state.stack_max t2 ∨
              max =
                OPTION_MAP2 MAX (wordSem.state.stack_max t2)
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t2))
                    (lookup LongDiv1_location (wordSem.state.stack_size t2)))) := by
  replayed

/- HOL4: ∀k n1 n2 m i1 i2 t2 r1 r2 m1 is1 c.
    single_div_loop (n2w k,[n1; n2],m,[i1; i2]) = (m1,is1) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    (∃md. lookup LongDiv1_location t2.code = SOME (7,LongDiv1_code c,md)) ∧ lookup 0 t2.locals = SOME (Loc r1 r2) ∧
    lookup 2 t2.locals = SOME (Word (n2w k)) ∧ lookup 4 t2.locals = SOME (Word n2) ∧
    lookup 6 t2.locals = SOME (Word n1) ∧ lookup 8 t2.locals = SOME (Word m) ∧ lookup 10 t2.locals = SOME (Word i1) ∧
    lookup 12 t2.locals = SOME (Word i2) ∧ k < dimword (:α) ∧ k < t2.clock ∧ good_dimindex (:α) ∧ ¬c.has_longdiv ⇒
    ∃j1 j2 max.
      is1 = [j1; j2] ∧
      evaluate (LongDiv1_code c,t2) =
      (SOME (Result (Loc r1 r2) [Word m1]),
       t2 with
       <|clock := t2.clock − k; locals := LN; locals_size := SOME 0; stack_max := max;
         store := t2.store⟨Temp 28w ↦ Word (HD is1)⟩|>) ∧
      (option_le (OPTION_MAP2 $+ (stack_size t2.stack) t2.locals_size) t2.stack_max ∧
       t2.locals_size = lookup LongDiv1_location t2.stack_size ⇒
       max = t2.stack_max) -/
theorem LongDiv1_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (k : Nat) (n1 : word α) (n2 : word α) (m : word α) (i1 : word α) (i2 : word α) (t2 : wordSem.state α γ ffi) (r1 : Nat) (r2 : Nat) (m1 : word α) (is1 : List (word α)) (c : config) :
    single_div_loop (n2w k, [n1, n2], m, [i1, i2]) = (m1, is1) ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          (∃ md, lookup LongDiv1_location (wordSem.state.code t2) = some (7, LongDiv1_code c, md)) ∧
            lookup 0 (wordSem.state.locals t2) = some (Loc r1 r2) ∧
              lookup 2 (wordSem.state.locals t2) = some (Word (n2w k)) ∧
                lookup 4 (wordSem.state.locals t2) = some (Word n2) ∧
                  lookup 6 (wordSem.state.locals t2) = some (Word n1) ∧
                    lookup 8 (wordSem.state.locals t2) = some (Word m) ∧
                      lookup 10 (wordSem.state.locals t2) = some (Word i1) ∧
                        lookup 12 (wordSem.state.locals t2) = some (Word i2) ∧
                          k < dimword α ∧
                            k < wordSem.state.clock t2 ∧
                              good_dimindex α ∧ ¬data_to_word.recordtype.config.seldef.has_longdiv c →
      ∃ j1 j2 max,
        is1 = [j1, j2] ∧
          evaluate (LongDiv1_code c, t2) =
              (some (Result (Loc r1 r2) [Word m1]),
                { t2 with
                  locals := LN, locals_size := some 0,
                  store := FUPDATE (wordSem.state.store t2) (Temp (n2w 28), Word (HD is1)), stack_max := max,
                  clock := wordSem.state.clock t2 - k }) ∧
            (option_le (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t2)) (wordSem.state.locals_size t2))
                  (wordSem.state.stack_max t2) ∧
                wordSem.state.locals_size t2 = lookup LongDiv1_location (wordSem.state.stack_size t2) →
              max = wordSem.state.stack_max t2) := by
  replayed

/- HOL4: n < dimindex (:α) ⇒ n MOD dimword (:α) = n -/
theorem lt_dimindex_MOD_dimword {α : Type} [Nonempty α] (n : Nat) : n < dimindex α → n % dimword α = n := by
  exact fun h => Nat.mod_eq_of_lt (Nat.lt_trans h (by unfold HOL.dimword; exact Nat.lt_two_pow_self))

/- HOL4: ∀src c l1 l2 s t locs i w.
    state_rel c l1 l2 s t NONE locs ∧ get_var src s.locals = SOME (Number i) ⇒
    evaluate (AddNumSize c src,set_var 1 (Word w) t) = (NONE,set_var 1 (Word (w + n2w (2 * LENGTH (SND (i2mw i))))) t) -/
theorem evaluate_AddNumSize {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (src : Nat) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (w : word α) :
    state_rel c l1 l2 s t none locs ∧ dataSem.get_var src (dataSem.state.locals s) = some (v.Number i) →
      evaluate (AddNumSize c src, set_var 1 (Word w) t) =
        (none,
          set_var 1
            (Word (word_add w (n2w ((2 : Nat) * LENGTH (Prod.snd (i2mw i : Prop × List (word α)) : List (word α)))))) t) := by
  replayed

/- HOL4: ∀t1 t2 t3 r.
    state_rel c l1 l2 s t NONE locs ∧ get_var r s.locals = SOME (Number i) ∧ ALL_DISTINCT [t1; t2; t3] ⇒
    ∃a2 a3 temp.
      evaluate (AnyHeader c (adjust_var r) a t1 t2 t3,t) =
      (NONE,
       set_store (Temp t1) (Word (mc_header (i2mw i)))
         (set_store (Temp t2) (Word a2) (set_store (Temp t3) (Word a3) (set_var 7 temp t)))) ∧
      (i = 0 ⇒ small_int (dimindex (:α)) 0 ∧ i2mw i = (F,[]) ∧ a2 = 0w ∧ a3 = 0w) ∧
      (small_int (dimindex (:α)) i ∧ i ≠ 0 ⇒
       i2mw i = (i < 0,[a3]) ∧ FLOOKUP t.store (if a then OtherHeap else NextFree) = SOME (Word a2)) ∧
      (¬small_int (dimindex (:α)) i ⇒
       ∃w x. get_var (adjust_var r) t = SOME (Word w) ∧ get_real_addr c t.store w = SOME x ∧ a2 = x + bytes_in_word) -/
theorem AnyHeader_thm {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : Int) (a : Prop) (t1 : word (Fin 5)) (t2 : word (Fin 5)) (t3 : word (Fin 5)) (r : Nat) :
    state_rel c l1 l2 s t none locs ∧
        dataSem.get_var r (dataSem.state.locals s) = some (v.Number i) ∧ ALL_DISTINCT [t1, t2, t3] →
      ∃ a2 a3 temp,
        evaluate (AnyHeader c (adjust_var r) a t1 t2 t3, t) =
            (none,
              set_store (Temp t1) (Word (mc_header (i2mw i)))
                (set_store (Temp t2) (Word a2) (set_store (Temp t3) (Word a3) (set_var 7 temp t)))) ∧
          (i = int_of_num 0 →
              small_int (dimindex α) (int_of_num 0) ∧
                (i2mw i : Prop × List (word β)) = (False, []) ∧ a2 = n2w 0 ∧ a3 = n2w 0) ∧
            (small_int (dimindex α) i ∧ ¬i = int_of_num 0 →
                i2mw i = (i < int_of_num 0, [a3]) ∧
                  FLOOKUP (wordSem.state.store t) (if a then OtherHeap else NextFree) = some (Word a2)) ∧
              (¬small_int (dimindex α) i →
                ∃ w x,
                  wordSem.get_var (adjust_var r) t = some (Word w) ∧
                    get_real_addr c (wordSem.state.store t) w = some x ∧ a2 = word_add x bytes_in_word) := by
  replayed

/- HOL4: state_rel c l1 l2 s (set_store (Temp tmp) w t) vs locs ⇔ state_rel c l1 l2 s t vs locs -/
theorem state_rel_set_store_Temp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (tmp : word (Fin 5)) (w : word_loc γ) (t : wordSem.state γ α β) (vs : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s (set_store (Temp tmp) w t) vs locs = state_rel c l1 l2 s t vs locs := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var k s.locals = SOME (Number i) ⇒ LENGTH (SND (i2mw i)) < dimword (:α) DIV 16 -/
theorem state_rel_IMP_num_size_limit {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (k : Nat) (i : Int) :
    state_rel c l1 l2 s t none locs ∧ dataSem.get_var k (dataSem.state.locals s) = some (v.Number i) →
      LENGTH (Prod.snd (i2mw i : Prop × List (word α)) : List (word α)) < dimword α / (16 : Nat) := by
  replayed

/- HOL4: ∀xs a frame m dm.
    (word_list a xs * frame) (fun2set (m,dm)) ⇒
    ∃m2.
      store_list a (REPLICATE (LENGTH xs) (Word 0w)) m dm = SOME m2 ∧
      (word_list a (REPLICATE (LENGTH xs) (Word 0w)) * frame) (fun2set (m2,dm)) -/
theorem word_list_store_list {α : Type} [Nonempty α] (xs : List (word_loc α)) (a : word α) (frame : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (dm : word α → Prop) :
    STAR (word_list a xs) frame (fun2set (m, dm)) →
      ∃ m2,
        store_list a (REPLICATE (LENGTH xs) (Word (n2w 0))) m dm = some m2 ∧
          STAR (word_list a (REPLICATE (LENGTH xs) (Word (n2w 0)))) frame (fun2set (m2, dm)) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ dimword (:α) ≤ MustTerminate_limit (:α) − 2 -/
theorem MustTerminate_limit_SUB_2 {α : Type} [Nonempty α] :
    good_dimindex α → dimword α ≤ MustTerminate_limit α - 2 := by
  replayed

/- HOL4: cut_env (fromList [()]) (insert 0 (Loc l1 l2) LN) = SOME (insert 0 (Loc l1 l2) LN) -/
theorem cut_env_fromList_sing {α : Type} [Nonempty α] (l1 : Nat) (l2 : Nat) :
    (cut_env (fromList [()]) (sptree.insert 0 (Loc l1 l2) LN) : Option (spt (word_loc α))) =
      some (sptree.insert 0 (Loc l1 l2) LN) := by
  replayed

/- HOL4: single_div_pre x1 x2 y ⇒ single_div x1 x2 y = single_div_full x1 x2 y -/
theorem single_div_pre_IMP_single_div_full {α : Type} [Nonempty α] (x1 : word α) (x2 : word α) (y : word α) :
    single_div_pre x1 x2 y → single_div x1 x2 y = single_div_full x1 x2 y := by
  replayed

/- HOL4: ∀t l1 l2 c w x1 x2 y d1 m1.
    arch_width_bits c.arch_width = dimindex (:α) ∧ single_div_pre x1 x2 y ∧ single_div x1 x2 y = (d1,m1) ∧
    (∃md. lookup LongDiv1_location t.code = SOME (7,LongDiv1_code c,md)) ∧ lookup 0 t.locals = SOME (Loc l1 l2) ∧
    lookup 2 t.locals = SOME (Word x1) ∧ lookup 4 t.locals = SOME (Word x2) ∧ lookup 6 t.locals = SOME (Word y) ∧
    dimword (:α) < t.clock ∧ good_dimindex (:α) ⇒
    ∃ck max.
      evaluate (LongDiv_code c,t) =
      (SOME (Result (Loc l1 l2) [Word d1]),
       t with
       <|clock := ck; locals := LN; locals_size := SOME 0; store := t.store⟨Temp 28w ↦ Word m1⟩; stack_max := max|>) ∧
      (max = t.stack_max ∨
       max = OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (lookup LongDiv1_location t.stack_size))) -/
theorem evaluate_LongDiv_code' {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (t : wordSem.state α γ ffi) (l1 : Nat) (l2 : Nat) (c : config) (w : β) (x1 : word α) (x2 : word α) (y : word α) (d1 : word α) (m1 : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        single_div_pre x1 x2 y ∧
          single_div x1 x2 y = (d1, m1) ∧
            (∃ md, lookup LongDiv1_location (wordSem.state.code t) = some (7, LongDiv1_code c, md)) ∧
              lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
                lookup 2 (wordSem.state.locals t) = some (Word x1) ∧
                  lookup 4 (wordSem.state.locals t) = some (Word x2) ∧
                    lookup 6 (wordSem.state.locals t) = some (Word y) ∧
                      dimword α < wordSem.state.clock t ∧ good_dimindex α →
      ∃ ck max,
        evaluate (LongDiv_code c, t) =
            (some (Result (Loc l1 l2) [Word d1]),
              { t with
                locals := LN, locals_size := some 0,
                store := FUPDATE (wordSem.state.store t) (Temp (n2w 28), Word m1), stack_max := max, clock := ck }) ∧
          (max = wordSem.state.stack_max t ∨
            max =
              OPTION_MAP2 MAX (wordSem.state.stack_max t)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                  (lookup LongDiv1_location (wordSem.state.stack_size t)))) := by
  replayed

/- HOL4: ∀t l1 l2 c w x1 x2 y d1 m1.
    arch_width_bits c.arch_width = dimindex (:α) ∧ single_div_pre x1 x2 y ∧ single_div x1 x2 y = (d1,m1) ∧
    (∃md. lookup LongDiv1_location t.code = SOME (7,LongDiv1_code c,md)) ∧ lookup 0 t.locals = SOME (Loc l1 l2) ∧
    lookup 2 t.locals = SOME (Word x1) ∧ lookup 4 t.locals = SOME (Word x2) ∧ lookup 6 t.locals = SOME (Word y) ∧
    dimword (:α) < t.clock ∧ good_dimindex (:α) ⇒
    ∃ck max.
      evaluate (LongDiv_code c,t) =
      (SOME (Result (Loc l1 l2) [Word d1]),
       t with
       <|clock := ck; locals := LN; locals_size := SOME 0; store := t.store⟨Temp 28w ↦ Word m1⟩; stack_max := max|>) ∧
      (option_le (OPTION_MAP2 $+ (stack_size t.stack) t.locals_size) t.stack_max ∧
       t.locals_size = lookup LongDiv1_location t.stack_size ⇒
       max = t.stack_max) -/
theorem evaluate_LongDiv_code {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (t : wordSem.state α γ ffi) (l1 : Nat) (l2 : Nat) (c : config) (w : β) (x1 : word α) (x2 : word α) (y : word α) (d1 : word α) (m1 : word α) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        single_div_pre x1 x2 y ∧
          single_div x1 x2 y = (d1, m1) ∧
            (∃ md, lookup LongDiv1_location (wordSem.state.code t) = some (7, LongDiv1_code c, md)) ∧
              lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
                lookup 2 (wordSem.state.locals t) = some (Word x1) ∧
                  lookup 4 (wordSem.state.locals t) = some (Word x2) ∧
                    lookup 6 (wordSem.state.locals t) = some (Word y) ∧
                      dimword α < wordSem.state.clock t ∧ good_dimindex α →
      ∃ ck max,
        evaluate (LongDiv_code c, t) =
            (some (Result (Loc l1 l2) [Word d1]),
              { t with
                locals := LN, locals_size := some 0,
                store := FUPDATE (wordSem.state.store t) (Temp (n2w 28), Word m1), stack_max := max, clock := ck }) ∧
          (option_le (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t)) (wordSem.state.locals_size t))
                (wordSem.state.stack_max t) ∧
              wordSem.state.locals_size t = lookup LongDiv1_location (wordSem.state.stack_size t) →
            max = wordSem.state.stack_max t) := by
  replayed

/- HOL4: state_rel c l1 l2 s t NONE locs ⇒ div_code_assum (:α) (:'ffi) (:γ) t.code -/
theorem div_code_assum_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 s t none locs → div_code_assum α ffi γ (wordSem.state.code t) := by
  replayed

/- HOL4: compile (arch_width_bits c.arch_width) Bignum_location 2 1 (Bignum_location + 1,[]) mc_iop_code =
  (xx1,xx2,xx3,xx4,xx5) ∧ state_rel c l1 l2 s t NONE locs ⇒
  code_rel (arch_width_bits c.arch_width) (xx4,xx5) t.code -/
theorem IMP_bignum_code_rel {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (xx1 : prog) (xx2 : Nat) (xx3 : Nat) (xx4 : Nat) (xx5 : List (mini × Nat × prog)) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) :
    compile (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) Bignum_location 2 1
            (Bignum_location + 1, []) mc_iop_code =
          (xx1, xx2, xx3, xx4, xx5) ∧
        state_rel c l1 l2 s t none locs →
      code_rel (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) (xx4, xx5) (wordSem.state.code t) := by
  replayed

/- HOL4: state_rel c l1 l2 x t NONE locs ∧ int_op index i1 i2 = SOME r ⇒
  ∃md. lookup (Arith_location index) t.code = SOME (3,Arith_code index,md) -/
theorem lookup_Arith_location {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (x : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (index : Nat) (i1 : Int) (i2 : Int) (r : Int) :
    state_rel c l1 l2 x t none locs ∧ int_op index i1 i2 = some r →
      ∃ md, lookup (Arith_location index) (wordSem.state.code t) = some (3, Arith_code index, md) := by
  replayed

/- HOL4: ∀n a r m1 a1 a2 a3 a4 a5 var.
    arch_width_bits c.arch_width = dimindex (:α) ∧
    (∃md. lookup Replicate_location r.code = SOME (5,Replicate_code c,md)) ∧
    store_list (a + bytes_in_word) (REPLICATE n v) r.memory r.mdomain = SOME m1 ∧ get_var a2 r = SOME (Word a) ∧
    get_var a3 r = SOME v ∧ get_var a4 r = SOME (Word (n2w (2 * n))) ∧ get_var 0 r = SOME ret_val ∧
    2 * n < dimword (:α) ∧ n < r.clock ⇒
    ∃max.
      evaluate (Call (SOME ([0],(fromList [()],LN),Skip,l1,l2)) (SOME Replicate_location) [a2; a3; a4; 0] NONE,r) =
      (NONE,
       r with
       <|memory := m1; clock := r.clock − n − 1; locals := insert 0 ret_val LN; stack_max := max;
         permute := (λn. r.permute (n + 1))|>) -/
theorem Replicate_code_alt_thm {α β γ δ ε ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty ffi] (c : config) (v : word_loc α) (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (n : Nat) (a : word α) (r : wordSem.state α γ ffi) (m1 : word α → word_loc α) (a1 : β) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : δ) (var : ε) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        (∃ md, lookup Replicate_location (wordSem.state.code r) = some (5, Replicate_code c, md)) ∧
          store_list (word_add a bytes_in_word) (REPLICATE n v) (wordSem.state.memory r) (wordSem.state.mdomain r) =
              some m1 ∧
            wordSem.get_var a2 r = some (Word a) ∧
              wordSem.get_var a3 r = some v ∧
                wordSem.get_var a4 r = some (Word (n2w (2 * n))) ∧
                  wordSem.get_var 0 r = some ret_val ∧ 2 * n < dimword α ∧ n < wordSem.state.clock r →
      ∃ max,
        evaluate
            (Call (some ([0], (fromList [()], LN), Skip, l1, l2)) (some Replicate_location) [a2, a3, a4, 0] none,
              r) =
          (none,
            { r with
              locals := sptree.insert 0 ret_val LN, stack_max := max, memory := m1,
              permute := fun n => wordSem.state.permute r (n + 1), clock := wordSem.state.clock r - n - 1 }) := by
  replayed

/- HOL4: good_dimindex (:α) ⇒ ∀n. bignum_digits (dimindex (:α) = 64) n = LENGTH (n2mw n) -/
theorem bignum_digits_LENGTH_n2mw {α : Type} [Nonempty α] :
    good_dimindex α → ∀ (n : Nat), bignum_digits (dimindex α = 64) n = LENGTH (n2mw n : List (word α)) := by
  replayed

/- HOL4: sh < dimindex (:α) ∧ k < 2 ** sh ∧ n < 2 ** (dimindex (:α) − sh) ⇒ w2n (n2w n ≪ sh ‖ n2w k) = n * 2 ** sh + k -/
theorem header_or_word {α : Type} [Nonempty α] (sh : Nat) (k : Nat) (n : Nat) :
    sh < dimindex α ∧ k < (2 : Nat) ^ sh ∧ n < (2 : Nat) ^ (dimindex α - sh) →
      w2n (word_or (word_lsl (n2w n) sh) (n2w k) : word α) = n * (2 : Nat) ^ sh + k := by
  replayed

/- HOL4: a ‖ b ‖ c = b ‖ a ‖ c -/
theorem word_or_swap {α : Type} [Nonempty α] (a : word α) (b : word α) (c : word α) :
    word_or a (word_or b c) = word_or b (word_or a c) := by
  simp only [HOL.word_or]
  rw [← BitVec.or_assoc, BitVec.or_comm a b, BitVec.or_assoc]

/- HOL4: ∀op_index i j v t s r2 r1 locs l2 l1 c.
    state_rel c l1 l2 s t NONE locs ∧ get_vars [0; 1; 2] s.locals = SOME [Number i; Number j; Number (&op_index)] ∧
    t.clock = MustTerminate_limit (:α) − 2 ∧ t.termdep ≠ 0 ∧ lookup 6 t.locals = SOME (Word (n2w (2 * op_index))) ∧
    int_op op_index i j = SOME v ⇒
    ∃q r new_c.
      evaluate (AnyArith_code c,t) = (q,r) ∧
      if q = SOME NotEnoughSpace then
        r.ffi = t.ffi ∧
        (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
         (let
            il = bignum_size s.limits.arch_64_bit i;
            jl = bignum_size s.limits.arch_64_bit j
          in
            il + jl ≤ 2 ** c.len_size ⇒
            s.limits.heap_limit < il + jl + size_of_heap (cut_locals (fromList [(); (); ()]) s)))
      else
        ∃rv.
          q = SOME (Result (Loc l1 l2) [rv]) ∧
          state_rel c r1 r2
            (s with <|locals := LN; locals_size := SOME 0; clock := new_c; space := 0; stack_max := NONE|>) r
            (SOME [(Number v,rv)]) locs -/
theorem AnyArith_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op_index : Nat) (i : Int) (j : Int) (v : Int) (t : wordSem.state α γ ffi) (s : dataSem.state γ ffi) (r2 : Nat) (r1 : Nat) (locs : List (Nat × Nat)) (l2 : Nat) (l1 : Nat) (c : config) :
    state_rel c l1 l2 s t none locs ∧
        get_vars [0, 1, 2] (dataSem.state.locals s) =
            some [dataSem.v.Number i, dataSem.v.Number j, dataSem.v.Number (int_of_num op_index)] ∧
          wordSem.state.clock t = MustTerminate_limit α - 2 ∧
            ¬wordSem.state.termdep t = 0 ∧
              lookup 6 (wordSem.state.locals t) = some (Word (n2w (2 * op_index))) ∧ int_op op_index i j = some v →
      ∃ q r new_c,
        evaluate (AnyArith_code c, t) = (q, r) ∧
          if q = some NotEnoughSpace then
            wordSem.state.ffi r = wordSem.state.ffi t ∧
              (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                let il := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) i;
                let jl := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) j;
                il + jl ≤ 2 ^ data_to_word.recordtype.config.seldef.len_size c →
                  limits.heap_limit (dataSem.state.limits s) <
                    il + jl + size_of_heap (cut_locals (fromList [(), (), ()]) s))
          else
            ∃ rv,
              q = some (Result (Loc l1 l2) [rv]) ∧
                state_rel c r1 r2
                  { s with locals := LN, locals_size := some 0, stack_max := none, clock := new_c, space := 0 } r
                  (some [(dataSem.v.Number v, rv)]) locs := by
  replayed

/- HOL4: ∀index r.
    state_rel c l1 l2 s t NONE locs ∧ names_opt ≠ NONE ∧ 1 < t.termdep ∧
    get_vars [a1; a2] s.locals = SOME [Number i1; Number i2] ∧ cut_state_opt names_opt s = SOME x ∧
    int_op index i1 i2 = SOME r ⇒
    ∃q r'.
      (λ(res,s1). if res = NONE then evaluate (list_Seq [Move 2 [(adjust_var dest,1)]],s1) else (res,s1))
        (evaluate
           (MustTerminate
              (Call (SOME ([1],adjust_sets (get_names names_opt),Skip,n,l)) (SOME (Arith_location index))
                 [adjust_var a1; adjust_var a2] NONE),t)) = (q,r') ∧
      (q = SOME NotEnoughSpace ⇒
       r'.ffi = s.ffi ∧
       (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
        (let
           il = bignum_size s.limits.arch_64_bit i1;
           jl = bignum_size s.limits.arch_64_bit i2
         in
           il + jl ≤ 2 ** c.len_size ⇒ s.limits.heap_limit < 2 * il + 2 * jl + size_of_heap x))) ∧
      (q ≠ SOME NotEnoughSpace ⇒
       state_rel c l1 l2 (x with <|locals := insert dest (Number r) x.locals; space := 0; stack_max := NONE|>) r' NONE
         locs ∧ q = NONE) -/
theorem eval_Call_Arith_max_stack_NONE {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (a1 : Nat) (a2 : Nat) (i1 : Int) (i2 : Int) (x : dataSem.state γ ffi) (dest : Nat) (n : Nat) (l : Nat) (index : Nat) (r : Int) :
    state_rel c l1 l2 s t none locs ∧
        ¬names_opt = none ∧
          1 < wordSem.state.termdep t ∧
            get_vars [a1, a2] (dataSem.state.locals s) = some [v.Number i1, v.Number i2] ∧
              cut_state_opt names_opt s = some x ∧ int_op index i1 i2 = some r →
      ∃ q r',
        (let (res, s1) :=
              evaluate
                (MustTerminate
                    (Call (some ([1], adjust_sets (get_names names_opt), Skip, n, l)) (some (Arith_location index))
                      [adjust_var a1, adjust_var a2] none),
                  t);
            if res = none then evaluate (list_Seq [Move 2 [(adjust_var dest, 1)]], s1) else (res, s1)) =
            (q, r') ∧
          (q = some NotEnoughSpace →
              wordSem.state.ffi r' = dataSem.state.ffi s ∧
                (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                  let il := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) i1;
                  let jl := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) i2;
                  il + jl ≤ 2 ^ data_to_word.recordtype.config.seldef.len_size c →
                    limits.heap_limit (dataSem.state.limits s) < 2 * il + 2 * jl + size_of_heap x)) ∧
            (¬q = some NotEnoughSpace →
              state_rel c l1 l2
                  { x with
                    locals := sptree.insert dest (v.Number r) (dataSem.state.locals x), stack_max := none,
                    space := 0 }
                  r' none locs ∧
                q = none) := by
  replayed

/- HOL4: ∀l x y. structure_le x y ⇒ option_le (max_depth l x) (max_depth l y) -/
theorem structure_le_IMP_option_le (l : spt Nat) (x : call_tree) (y : call_tree) :
    structure_le x y → option_le (max_depth l x) (max_depth l y) := by
  replayed

/- HOL4: evaluate (Assign n (Const w),s) = (NONE,s with locals := insert n (Word (i2w w)) s.locals) -/
theorem evaluate_Assign_Const {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (n : Nat) (w : Int) (s : wordSem.state α β γ) :
    evaluate (Assign n (Const w), s) =
      (none, { s with locals := sptree.insert n (Word (i2w w)) (wordSem.state.locals s) }) := by
  replayed

/- HOL4: ∀index r.
    state_rel c l1 l2 s t NONE locs ∧ names_opt ≠ NONE ∧ 1 < t.termdep ∧
    get_vars [a1; a2] s.locals = SOME [Number i1; Number i2] ∧ cut_state_opt names_opt s = SOME x ∧
    int_op index i1 i2 = SOME r ⇒
    ∃q r'.
      (λ(res,s1). if res = NONE then evaluate (list_Seq [Move 2 [(adjust_var dest,1)]],s1) else (res,s1))
        (evaluate
           (MustTerminate
              (Call (SOME ([1],adjust_sets (get_names names_opt),Skip,n,l)) (SOME (Arith_location index))
                 [adjust_var a1; adjust_var a2] NONE),t)) = (q,r') ∧
      (let
         max =
           OPTION_MAP2 MAX s.stack_max
             (OPTION_MAP2 $+ (stack_size t.stack)
                (OPTION_MAP2 $+ t.locals_size
                   (OPTION_MAP2 MAX (lookup (Arith_location index) t.stack_size)
                      (max_depth t.stack_size AnyArith_call_tree))))
       in
         option_le r'.stack_max max ∧
         (q = SOME NotEnoughSpace ⇒
          r'.ffi = s.ffi ∧
          (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
           (let
              il = bignum_size s.limits.arch_64_bit i1;
              jl = bignum_size s.limits.arch_64_bit i2
            in
              il + jl ≤ 2 ** c.len_size ⇒
              s.limits.heap_limit < 2 * il + 2 * jl + size_of_heap_args [Number i1; Number i2] x))) ∧
         (q ≠ SOME NotEnoughSpace ⇒
          state_rel c l1 l2 (x with <|locals := insert dest (Number r) x.locals; space := 0; stack_max := max|>) r' NONE
            locs ∧ q = NONE)) -/
theorem eval_Call_Arith {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (a1 : Nat) (a2 : Nat) (i1 : Int) (i2 : Int) (x : dataSem.state γ ffi) (dest : Nat) (n : Nat) (l : Nat) (index : Nat) (r : Int) :
    state_rel c l1 l2 s t none locs ∧
        ¬names_opt = none ∧
          1 < wordSem.state.termdep t ∧
            get_vars [a1, a2] (dataSem.state.locals s) = some [v.Number i1, v.Number i2] ∧
              cut_state_opt names_opt s = some x ∧ int_op index i1 i2 = some r →
      ∃ q r',
        (let (res, s1) :=
              evaluate
                (MustTerminate
                    (Call (some ([1], adjust_sets (get_names names_opt), Skip, n, l)) (some (Arith_location index))
                      [adjust_var a1, adjust_var a2] none),
                  t);
            if res = none then evaluate (list_Seq [Move 2 [(adjust_var dest, 1)]], s1) else (res, s1)) =
            (q, r') ∧
          let max :=
            OPTION_MAP2 MAX (dataSem.state.stack_max s)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                (OPTION_MAP2 HAdd.hAdd (wordSem.state.locals_size t)
                  (OPTION_MAP2 MAX (lookup (Arith_location index) (wordSem.state.stack_size t))
                    (max_depth (wordSem.state.stack_size t) AnyArith_call_tree))));
          option_le (wordSem.state.stack_max r') max ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r' = dataSem.state.ffi s ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                    let il := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) i1;
                    let jl := bignum_size (limits.arch_64_bit (dataSem.state.limits s)) i2;
                    il + jl ≤ 2 ^ data_to_word.recordtype.config.seldef.len_size c →
                      limits.heap_limit (dataSem.state.limits s) <
                        2 * il + 2 * jl + size_of_heap_args [v.Number i1, v.Number i2] x)) ∧
              (¬q = some NotEnoughSpace →
                state_rel c l1 l2
                    { x with
                      locals := sptree.insert dest (v.Number r) (dataSem.state.locals x), stack_max := max,
                      space := 0 }
                    r' none locs ∧
                  q = none) := by
  replayed

end data_to_word_bignumProof
