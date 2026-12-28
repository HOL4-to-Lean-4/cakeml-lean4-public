import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Basis.Pure.Mllist
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Gc.CopyingGcDefs
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GenGcPartialDefs
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Gc.GenGcDefs
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcCombined
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Proofs.WordSimpProof

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_gcProof
open HOL
open data_to_word (config gc_kind max_heap_limit)
open misc (word_list_exists)
open set_sep (fun2set)
open stackLang (BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd CurrHeap EndOfHeap GenStart GlobReal Globals HeapLength NextFree OtherHeap TriggerGC store_name)
open wordSem (Word buffer word_loc)

/- HOL4: ∀c store m dm code_buffer data_buffer.
    init_store_ok c store m dm code_buffer data_buffer ⇔
    ∃limit curr.
      limit ≤ max_heap_limit (dimindex (:α)) c ∧ FLOOKUP store Globals = SOME (Word 0w) ∧
      FLOOKUP store GlobReal = SOME (Word curr) ∧ FLOOKUP store GenStart = SOME (Word 0w) ∧
      FLOOKUP store CurrHeap = SOME (Word curr) ∧ FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap ∧
      FLOOKUP store NextFree = SOME (Word curr) ∧
      FLOOKUP store EndOfHeap = SOME (Word (curr + bytes_in_word * n2w limit)) ∧
      FLOOKUP store TriggerGC =
      SOME
        (Word
           (case c.gc_kind of
              None => curr + bytes_in_word * n2w limit
            | Simple => curr + bytes_in_word * n2w limit
            | Generational v1 => curr)) ∧ FLOOKUP store HeapLength = SOME (Word (bytes_in_word * n2w limit)) ∧
      FLOOKUP store CodeBuffer = SOME (Word code_buffer.position) ∧
      FLOOKUP store CodeBufferEnd = SOME (Word (code_buffer.position + n2w code_buffer.space_left)) ∧
      FLOOKUP store BitmapBuffer = SOME (Word data_buffer.position) ∧
      FLOOKUP store BitmapBufferEnd = SOME (Word (data_buffer.position + bytes_in_word * n2w data_buffer.space_left)) ∧
      code_buffer.buffer = [] ∧ data_buffer.buffer = [] ∧ word_list_exists curr (limit + limit) (fun2set (m,dm)) ∧
      byte_aligned curr -/
def init_store_ok {α β γ δ : Type} (c : config) (store : fmap store_name (word_loc α)) (m : word α → β) (dm : word α → Prop) (code_buffer : buffer α γ) (data_buffer : buffer α δ) : Prop :=
  ∃ limit curr,
    limit ≤ max_heap_limit (dimindex α) c ∧
      FLOOKUP store Globals = some (Word (n2w 0)) ∧
        FLOOKUP store GlobReal = some (Word curr) ∧
          FLOOKUP store GenStart = some (Word (n2w 0)) ∧
            FLOOKUP store CurrHeap = some (Word curr) ∧
              FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap ∧
                FLOOKUP store NextFree = some (Word curr) ∧
                  FLOOKUP store EndOfHeap = some (Word (word_add curr (word_mul bytes_in_word (n2w limit)))) ∧
                    FLOOKUP store TriggerGC =
                        some
                          (Word
                            (match data_to_word.recordtype.config.seldef.gc_kind c with
                            | .Generational _ => curr
                            | _ => word_add curr (word_mul bytes_in_word (n2w limit)))) ∧
                      FLOOKUP store HeapLength = some (Word (word_mul bytes_in_word (n2w limit))) ∧
                        FLOOKUP store CodeBuffer = some (Word (buffer.position code_buffer)) ∧
                          FLOOKUP store CodeBufferEnd =
                              some
                                (Word (word_add (buffer.position code_buffer) (n2w (buffer.space_left code_buffer)))) ∧
                            FLOOKUP store BitmapBuffer = some (Word (buffer.position data_buffer)) ∧
                              FLOOKUP store BitmapBufferEnd =
                                  some
                                    (Word
                                      (word_add (buffer.position data_buffer)
                                        (word_mul bytes_in_word (n2w (buffer.space_left data_buffer))))) ∧
                                buffer.buffer code_buffer = [] ∧
                                  buffer.buffer data_buffer = [] ∧
                                    word_list_exists curr (limit + limit) (fun2set (m, dm)) ∧ byte_aligned curr

end data_to_word_gcProof

namespace data_to_word_gcProof
open HOL
open asm (arch_width arch_width_bits)
open ast (Evaluated thunk_mode)
open backendProps (option_le)
open backend_common (bytes_to_mlstring data_num_stubs metadata)
open bvlSem (ref)
open dataSem (cut_env limits stack v)
open data_to_word (adjust_var comp compile_part config gc_kind shift_length stubs_md)
open data_to_word_memoryProof (heap_in_memory_store isRef tag word_heap word_ml_inv word_ptr_eq)
open ffi (ffi_state)
open gc_combined (gen_state)
open gc_shared (Data DataElement ForwardPointer Pointer Unused gc_state heap_address heap_element heap_length heap_lookup heap_split)
open misc (good_dimindex the word_list)
open mlstring (mlstring)
open set_sep (STAR)
open sptree (domain fromAList inter lookup toAList)
open stackLang (BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd Globals HeapLength store_name)
open wordSem (Loc StackFrame Word buffer stack_frame stack_size upper_w2w word_loc)
open word_gcFunctions (word_gc_fun word_gen_gc_can_do_partial)

/- HOL4: ∀names. adjust_set names = fromAList (MAP (λ(n,k). (adjust_var n,())) (toAList names)) -/
def adjust_set {α : Type} (names : spt α) : spt Unit :=
  fromAList (MAP (fun (n, _) => (adjust_var n, ())) (toAList names))

/- HOL4: ∀env vs. join_env env vs = MAP (λ(n,v). (THE (lookup ((n − 2) DIV 2) env),v)) (FILTER (λ(n,v). n ≠ 0 ∧ EVEN n) vs) -/
def join_env {α β : Type} [Nonempty α] (env : spt α) (vs : List (Nat × β)) : List (α × β) :=
  MAP (fun (n, v) => (THE (lookup ((n - 2) / 2) env), v)) (FILTER (fun (n, _) => ¬n = 0 ∧ EVEN n) vs)

/- HOL4: (∀ys xs vs v3 v2 v1 v0 env. flat (Env v0 env::xs) (StackFrame v1 v2 vs v3::ys) = join_env env vs ++ flat xs ys) ∧
  (∀ys xs vs v8 v7 v6 v5 v4 env. flat (Exc v4 env v5::xs) (StackFrame v6 v7 vs v8::ys) = join_env env vs ++ flat xs ys) ∧
  (∀v9. flat v9 [] = []) ∧ ∀v13 v12. flat [] (v12::v13) = [] -/
def flat {α : Type} : List stack → List (stack_frame α) → List (v × word_loc α)
  | stack.Env v0 env :: xs, StackFrame v1 v2 vs v3 :: ys => APPEND (join_env env vs) (flat xs ys)
  | stack.Exc v4 env v5 :: xs, StackFrame v6 v7 vs v8 :: ys => APPEND (join_env env vs) (flat xs ys)
  | v9, [] => []
  | [], v12 :: v13 => []

/- HOL4: ∀k n w. can_select k n w ⇔ (k − 1 -- n) (w ≪ n) = w -/
def can_select {α : Type} (k : Nat) (n : Nat) (w : word α) : Prop := word_bits (k - 1) n (word_lsl w n) = w

/- HOL4: (is_Ref is_ref_tag (DataElement xs l r) ⇔ is_ref_tag r) ∧ (is_Ref is_ref_tag (Unused v2) ⇔ F) ∧
  (is_Ref is_ref_tag (ForwardPointer v3 v4 v5) ⇔ F) -/
def is_Ref {α β : Type} : (α → Prop) → heap_element β α → Prop
  | is_ref_tag, heap_element.DataElement xs l r => is_ref_tag r
  | is_ref_tag, heap_element.Unused v2 => False
  | is_ref_tag, heap_element.ForwardPointer v3 v4 v5 => False

/- HOL4: ∀s. len_inv s ⇔ heap_length s.heap = heap_length (s.h1 ++ s.h2) + s.n + heap_length (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) -/
def len_inv {α β : Type} (s : gc_state α β) : Prop :=
  heap_length (gc_shared.recordtype.gc_state.seldef.heap s) =
    heap_length (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s) (gc_shared.recordtype.gc_state.seldef.h2 s)) +
        gc_shared.recordtype.gc_state.seldef.n s +
      heap_length
        (APPEND
          (APPEND (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s) (gc_shared.recordtype.gc_state.seldef.r3 s))
            (gc_shared.recordtype.gc_state.seldef.r2 s))
          (gc_shared.recordtype.gc_state.seldef.r1 s))

/- HOL4: ∀conf p s xs.
    word_heap_parts conf p s xs =
    word_heap p (s.h1 ++ s.h2) conf * word_list (p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2))) xs *
    word_heap (p + bytes_in_word * n2w (heap_length (s.h1 ++ s.h2) + LENGTH xs)) (s.r4 ++ s.r3 ++ s.r2 ++ s.r1) conf -/
def word_heap_parts {α β : Type} (conf : config) (p : word α) (s : gc_state (word_loc β) (tag × List (word_loc β))) (xs : List (word_loc β)) : (word α × word_loc β → Prop) → Prop :=
  STAR
    (STAR
      (word_heap p (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s) (gc_shared.recordtype.gc_state.seldef.h2 s))
        conf)
      (word_list
        (word_add p
          (word_mul bytes_in_word
            (n2w
              (heap_length
                (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s) (gc_shared.recordtype.gc_state.seldef.h2 s))))))
        xs))
    (word_heap
      (word_add p
        (word_mul bytes_in_word
          (n2w
            (heap_length
                (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s) (gc_shared.recordtype.gc_state.seldef.h2 s)) +
              LENGTH xs))))
      (APPEND
        (APPEND (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s) (gc_shared.recordtype.gc_state.seldef.r3 s))
          (gc_shared.recordtype.gc_state.seldef.r2 s))
        (gc_shared.recordtype.gc_state.seldef.r1 s))
      conf)

/- HOL4: muttag_header (ThunkTag e) = (if e = Evaluated then 14 else 6) ∧ muttag_header (BlockTag v) = 2 ∧
  muttag_header RefTag = 2 ∧ muttag_header (BytesTag v1 v2) = 2 ∧ muttag_header (NumTag v4) = 2 ∧
  muttag_header Word64Tag = 2 -/
def muttag_header : tag → Nat
  | tag.ThunkTag e => if e = Evaluated then 14 else 6
  | tag.BlockTag v => 2
  | tag.RefTag => 2
  | tag.BytesTag v1 v2 => 2
  | tag.NumTag v4 => 2
  | tag.Word64Tag => 2

/- HOL4: ∀s. partial_len_inv s ⇔
      heap_length s.heap = heap_length (s.h1 ++ s.h2) + s.n + heap_length (s.r4 ++ s.r3 ++ s.r2 ++ s.r1 ++ s.old) -/
def partial_len_inv {α β : Type} (s : gc_state α β) : Prop :=
  heap_length (gc_shared.recordtype.gc_state.seldef.heap s) =
    heap_length (APPEND (gc_shared.recordtype.gc_state.seldef.h1 s) (gc_shared.recordtype.gc_state.seldef.h2 s)) +
        gc_shared.recordtype.gc_state.seldef.n s +
      heap_length
        (APPEND
          (APPEND
            (APPEND (APPEND (gc_shared.recordtype.gc_state.seldef.r4 s) (gc_shared.recordtype.gc_state.seldef.r3 s))
              (gc_shared.recordtype.gc_state.seldef.r2 s))
            (gc_shared.recordtype.gc_state.seldef.r1 s))
          (gc_shared.recordtype.gc_state.seldef.old s))

/- HOL4: ∀rs heap. ends_with_refs rs heap ⇔ ∃h1 h2. heap_split rs heap = SOME (h1,h2) ∧ EVERY isRef h2 -/
def ends_with_refs {α β : Type} (rs : Nat) (heap : List (heap_element α (tag × β))) : Prop :=
  ∃ h1 h2, heap_split rs heap = some (h1, h2) ∧ EVERY isRef h2

/- HOL4: ∀c s. do_partial c s ⇔ case c.gc_kind of None => F | Simple => F | Generational l => word_gen_gc_can_do_partial l s -/
def do_partial {α : Type} (c : config) (s : fmap store_name (word_loc α)) : Prop :=
  match data_to_word.recordtype.config.seldef.gc_kind c with
  | .Generational l => word_gen_gc_can_do_partial l s
  | _ => False

/- HOL4: ∀k. alloc_size k = if k * (dimindex (:α) DIV 8) < dimword (:α) then n2w (k * (dimindex (:α) DIV 8)) else -1w -/
def alloc_size {α : Type} (k : Nat) : word α :=
  if k * (dimindex α / 8) < dimword α then n2w (k * (dimindex α / 8)) else word_2comp (n2w 1)

/- HOL4: ∀c s_code t_code.
    code_rel c s_code t_code ⇔
    domain t_code = domain s_code ∪ set (MAP FST (stubs_md c)) ∧ EVERY (λ(n,x). lookup n t_code = SOME x) (stubs_md c) ∧
    ∀n arg_count prog md.
      lookup n s_code = SOME (arg_count,prog,md) ⇒ lookup n t_code = SOME (arg_count + 1,FST (comp c n 2 prog),md) -/
def code_rel (c : config) (s_code : spt (Nat × dataLang.prog × metadata)) (t_code : spt (Nat × wordLang.prog × metadata)) : Prop :=
  domain t_code = UNION (domain s_code) (LIST_TO_SET (MAP Prod.fst (stubs_md c))) ∧
    EVERY (fun (n, x) => lookup n t_code = some x) (stubs_md c) ∧
      ∀ (n arg_count : Nat) (prog : dataLang.prog) (md : metadata),
        lookup n s_code = some (arg_count, prog, md) →
          lookup n t_code = some (arg_count + 1, Prod.fst (comp c n 2 prog), md)

/- HOL4: (∀ws vs s2 s1 env.
     stack_rel (Env s1 env) (StackFrame s2 ws vs NONE) ⇔
     EVERY (λ(x1,x2). x1 ≠ 0 ∧ EVEN x1) vs ∧ s1 = s2 ∧ EVERY (λ(x1,x2). x1 = 0) ws ∧ ALL_DISTINCT (MAP FST vs) ∧
     ∀n. IS_SOME (lookup n env) ⇔ IS_SOME (lookup (adjust_var n) (fromAList vs))) ∧
  (∀x3 x2 x1 ws vs s2 s1 n env.
     stack_rel (Exc s1 env n) (StackFrame s2 ws vs (SOME (x1,x2,x3))) ⇔
     stack_rel (Env s1 env) (StackFrame s2 ws vs NONE) ∧ x1 = n) ∧
  (∀v5 v4 v3 v21 v12 v11. stack_rel (Env v11 v12) (StackFrame v3 v4 v5 (SOME v21)) ⇔ F) ∧
  ∀v5 v4 v3 v15 v14 v13. stack_rel (Exc v13 v14 v15) (StackFrame v3 v4 v5 NONE) ⇔ F -/
def stack_rel {α : Type} : stack → stack_frame α → Prop
  | stack.Env s1 env, StackFrame s2 ws vs none =>
    EVERY (fun (x1, _) => ¬x1 = 0 ∧ EVEN x1) vs ∧
      s1 = s2 ∧
        EVERY (fun (x1, _) => x1 = 0) ws ∧
          ALL_DISTINCT (MAP Prod.fst vs) ∧
            ∀ (n : Nat), IS_SOME (lookup n env) = IS_SOME (lookup (adjust_var n) (fromAList vs))
  | stack.Exc s1 env n, StackFrame s2 ws vs (some (x1, x2, x3)) =>
    stack_rel (stack.Env s1 env) (StackFrame s2 ws vs none) ∧ x1 = n
  | stack.Env v11 v12, StackFrame v3 v4 v5 (some v21) => False
  | stack.Exc v13 v14 v15, StackFrame v3 v4 v5 none => False

/- HOL4: ∀g. the_global g = the (Number 0) (OPTION_MAP (RefPtr T) g) -/
def the_global (g : Option Nat) : v := the (v.Number (int_of_num 0)) (OPTION_MAP (v.RefPtr True) g)

/- HOL4: contains_loc (StackFrame v0 vs v1 v2) (l1,l2) ⇔ ALOOKUP vs 0 = SOME (Loc l1 l2) -/
def contains_loc {α : Type} : stack_frame α → Nat × Nat → Prop
  | StackFrame v0 vs v1 v2, (l1, l2) => ALOOKUP vs 0 = some (Loc l1 l2)

/- HOL4: ∀c s_compile s_compile_oracle t_store t_compile t_compile_oracle t_code_buffer t_data_buffer.
    code_oracle_rel c s_compile s_compile_oracle t_store t_compile t_compile_oracle t_code_buffer t_data_buffer ⇔
    t_code_buffer.buffer = [] ∧ t_data_buffer.buffer = [] ∧
    FLOOKUP t_store CodeBuffer = SOME (Word t_code_buffer.position) ∧
    FLOOKUP t_store CodeBufferEnd = SOME (Word (t_code_buffer.position + n2w t_code_buffer.space_left)) ∧
    FLOOKUP t_store BitmapBuffer = SOME (Word t_data_buffer.position) ∧
    FLOOKUP t_store BitmapBufferEnd =
    SOME (Word (t_data_buffer.position + bytes_in_word * n2w t_data_buffer.space_left)) ∧
    s_compile = (λcfg. OPTION_MAP (bytes_to_mlstring ## MAP upper_w2w ## I) ∘ t_compile cfg ∘ MAP (compile_part c)) ∧
    t_compile_oracle = (I ## MAP (compile_part c)) ∘ s_compile_oracle ∧
    ∀n. EVERY (λ(n,_0). data_num_stubs ≤ n) (SND (s_compile_oracle n)) -/
def code_oracle_rel {α β γ δ ε φ ζ η : Type} (c : config) (s_compile : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (s_compile_oracle : β → δ × List (Nat × Nat × dataLang.prog × ε)) (t_store : fmap store_name (word_loc φ)) (t_compile : γ → List (Nat × Nat × wordLang.prog × metadata) → Option (List (word (Fin 8)) × List (word α) × γ)) (t_compile_oracle : β → δ × List (Nat × Nat × wordLang.prog × ε)) (t_code_buffer : buffer φ ζ) (t_data_buffer : buffer φ η) : Prop :=
  buffer.buffer t_code_buffer = [] ∧
    buffer.buffer t_data_buffer = [] ∧
      FLOOKUP t_store CodeBuffer = some (Word (buffer.position t_code_buffer)) ∧
        FLOOKUP t_store CodeBufferEnd =
            some (Word (word_add (buffer.position t_code_buffer) (n2w (buffer.space_left t_code_buffer)))) ∧
          FLOOKUP t_store BitmapBuffer = some (Word (buffer.position t_data_buffer)) ∧
            FLOOKUP t_store BitmapBufferEnd =
                some
                  (Word
                    (word_add (buffer.position t_data_buffer)
                      (word_mul bytes_in_word (n2w (buffer.space_left t_data_buffer))))) ∧
              (s_compile = fun cfg =>
                  OPTION_MAP (PAIR_MAP bytes_to_mlstring (PAIR_MAP (MAP upper_w2w) I)) ∘
                    t_compile cfg ∘ MAP fun x => compile_part c x) ∧
                t_compile_oracle = PAIR_MAP I (MAP fun x => compile_part c x) ∘ s_compile_oracle ∧
                  ∀ (n : β), EVERY (fun (n, _) => data_num_stubs ≤ n) (Prod.snd (s_compile_oracle n))

/- HOL4: ∀lims heaplength t_stack_limit c_len_size c_has_fp_ops c_has_fp_tern.
    limits_inv lims heaplength t_stack_limit c_len_size c_has_fp_ops c_has_fp_tern ⇔
    lims.stack_limit = t_stack_limit ∧ lims.length_limit = c_len_size ∧ (lims.arch_64_bit ⇔ dimindex (:α) = 64) ∧
    heaplength = SOME (Word (bytes_in_word * n2w lims.heap_limit)) ∧
    lims.heap_limit * w2n bytes_in_word < dimword (:α) ∧ (lims.has_fp_ops ⇔ c_has_fp_ops) ∧
    (lims.has_fp_tops ⇔ c_has_fp_tern) -/
def limits_inv {α : Type} (lims : limits) (heaplength : Option (word_loc α)) (t_stack_limit : Nat) (c_len_size : Nat) (c_has_fp_ops : Prop) (c_has_fp_tern : Prop) : Prop :=
  limits.stack_limit lims = t_stack_limit ∧
    limits.length_limit lims = c_len_size ∧
      limits.arch_64_bit lims = (dimindex α = 64) ∧
        heaplength = some (Word (word_mul bytes_in_word (n2w (limits.heap_limit lims)))) ∧
          limits.heap_limit lims * w2n (bytes_in_word : word α) < dimword α ∧
            limits.has_fp_ops lims = c_has_fp_ops ∧ limits.has_fp_tops lims = c_has_fp_tern

/- HOL4: ∀c l1 l2 s t v1 locs.
    state_rel c l1 l2 s t v1 locs ⇔
    t.ffi = s.ffi ∧ t.clock = s.clock ∧ arch_width_bits s.arch_width = dimindex (:α) ∧ t.handler = s.handler ∧
    t.gc_fun = word_gc_fun c ∧ code_rel c s.code t.code ∧
    code_oracle_rel c s.compile s.compile_oracle t.store t.compile t.compile_oracle t.code_buffer t.data_buffer ∧
    good_dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ IS_SOME s.tstamps ∧ EVERY (λn. n ∈ FDOM t.store) [Globals] ∧
    (v1 = NONE ⇒ lookup 0 t.locals = SOME (Loc l1 l2)) ∧
    (∀n. IS_SOME (lookup n s.locals) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ∧ LIST_REL stack_rel s.stack t.stack ∧
    LIST_REL contains_loc t.stack locs ∧ option_le (OPTION_MAP2 $+ (stack_size t.stack) t.locals_size) t.stack_max ∧
    option_le t.stack_max s.stack_max ∧ t.stack_size = s.stack_frame_sizes ∧ t.locals_size = s.locals_size ∧
    limits_inv s.limits (FLOOKUP t.store HeapLength) t.stack_limit c.len_size c.has_fp_ops c.has_fp_tern ∧
    ∃heap limit a sp sp1 gens.
      heap_in_memory_store heap a sp sp1 gens c t.store t.memory t.mdomain limit ∧
      word_ml_inv (heap,t.be,a,sp,sp1,gens) limit (THE s.tstamps) c s.refs
        ((case v1 of NONE => [] | SOME vs => vs) ++
         join_env s.locals (toAList (inter t.locals (adjust_set s.locals))) ++
         [(the_global s.global,t.store⟨Globals⟩)] ++ flat s.stack t.stack) ∧
      (limit + 3) * (dimindex (:α) DIV 8) + 1 < dimword (:α) ∧ s.space ≤ sp -/
def state_rel {α γ ffi : Type} (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (v1 : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) : Prop :=
  wordSem.state.ffi t = dataSem.state.ffi s ∧
    wordSem.state.clock t = dataSem.state.clock s ∧
      arch_width_bits (dataSem.state.arch_width s) = dimindex α ∧
        wordSem.state.handler t = dataSem.state.handler s ∧
          wordSem.state.gc_fun t = word_gc_fun c ∧
            code_rel c (dataSem.state.code s) (wordSem.state.code t) ∧
              code_oracle_rel c (dataSem.state.compile s) (dataSem.state.compile_oracle s) (wordSem.state.store t)
                  (wordSem.state.compile t) (wordSem.state.compile_oracle t) (wordSem.state.code_buffer t)
                  (wordSem.state.data_buffer t) ∧
                good_dimindex α ∧
                  shift_length c < dimindex α ∧
                    IS_SOME (dataSem.state.tstamps s) ∧
                      EVERY (fun n => IN n (FDOM (wordSem.state.store t))) [Globals] ∧
                        (v1 = none → lookup 0 (wordSem.state.locals t) = some (Loc l1 l2)) ∧
                          (∀ (n : Nat),
                              IS_SOME (lookup n (dataSem.state.locals s)) →
                                IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) ∧
                            LIST_REL stack_rel (dataSem.state.stack s) (wordSem.state.stack t) ∧
                              LIST_REL contains_loc (wordSem.state.stack t) locs ∧
                                option_le
                                    (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                                      (wordSem.state.locals_size t))
                                    (wordSem.state.stack_max t) ∧
                                  option_le (wordSem.state.stack_max t) (dataSem.state.stack_max s) ∧
                                    wordSem.state.stack_size t = dataSem.state.stack_frame_sizes s ∧
                                      wordSem.state.locals_size t = dataSem.state.locals_size s ∧
                                        limits_inv (dataSem.state.limits s) (FLOOKUP (wordSem.state.store t) HeapLength)
                                            (wordSem.state.stack_limit t)
                                            (data_to_word.recordtype.config.seldef.len_size c)
                                            (data_to_word.recordtype.config.seldef.has_fp_ops c)
                                            (data_to_word.recordtype.config.seldef.has_fp_tern c) ∧
                                          ∃ heap limit a sp sp1 gens,
                                            heap_in_memory_store heap a sp sp1 gens c (wordSem.state.store t)
                                                (wordSem.state.memory t) (wordSem.state.mdomain t) limit ∧
                                              word_ml_inv (heap, wordSem.state.be t, a, sp, sp1, gens) limit
                                                  (THE (dataSem.state.tstamps s)) c (dataSem.state.refs s)
                                                  (APPEND
                                                    (APPEND
                                                      (APPEND
                                                        (match v1 with
                                                        | none => []
                                                        | some vs => vs)
                                                        (join_env (dataSem.state.locals s)
                                                          (toAList
                                                            (inter (wordSem.state.locals t)
                                                              (adjust_set (dataSem.state.locals s))))))
                                                      [(the_global (dataSem.state.global s),
                                                          FAPPLY (wordSem.state.store t) Globals)])
                                                    (flat (dataSem.state.stack s) (wordSem.state.stack t))) ∧
                                                (limit + 3) * (dimindex α / 8) + 1 < dimword α ∧
                                                  dataSem.state.space s ≤ sp

/- HOL4: ∀c s t. ptr_eq_link c s t ⇔ t.ptr_eq_rel = word_ptr_eq c ∧ t.ptr_eq_oracle = SOME s.ptr_eq_oracle -/
def ptr_eq_link {α γ ffi : Type} (c : config) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) : Prop :=
  wordSem.state.ptr_eq_rel t = word_ptr_eq c ∧ wordSem.state.ptr_eq_oracle t = some (dataSem.state.ptr_eq_oracle s)

/- HOL4: mk_loc (SOME (t1,d1,d2)) = Loc d1 d2 -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque mk_loc_unspecified {α β : Type} [Nonempty α] [Nonempty β] : Option (β × Nat × Nat) → word_loc α
def mk_loc {α β : Type} [Nonempty α] [Nonempty β] : Option (β × Nat × Nat) → word_loc α
  | some (t1, d1, d2) => Loc d1 d2
  | x1 => mk_loc_unspecified x1

/- HOL4: ∀n t. inc_clock n t = t with clock := t.clock + n -/
def inc_clock {α γ ffi : Type} (n : Nat) (t : wordSem.state α γ ffi) : wordSem.state α γ ffi :=
  { t with clock := wordSem.state.clock t + n }

/- HOL4: (loc_ok (Loc m n) ⇔ n = 0) ∧ (loc_ok (Word v) ⇔ T) -/
def loc_ok {α : Type} : word_loc α → Prop
  | Loc m n => n = 0
  | Word v => True

/- HOL4: (∀ys. loc_merge [] ys = []) ∧ (∀ys xs l2 l1. loc_merge (Loc l1 l2::xs) ys = Loc l1 l2::loc_merge xs ys) ∧
  (∀ys y xs w. loc_merge (Word w::xs) (y::ys) = y::loc_merge xs ys) ∧ ∀xs w. loc_merge (Word w::xs) [] = Word w::xs -/
def loc_merge {α : Type} : List (word_loc α) → List (word_loc α) → List (word_loc α)
  | [], ys => []
  | Loc l1 l2 :: xs, ys => Loc l1 l2 :: loc_merge xs ys
  | Word w :: xs, y :: ys => y :: loc_merge xs ys
  | Word w :: xs, [] => Word w :: xs

/- HOL4: (∀heap p1. traverse_heap heap p1 [] p1) ∧
  (∀heap vs1 vs2 vars p1 p2 p3.
     traverse_heap heap p1 vs1 p2 ∧ traverse_heap heap p2 vs2 p3 ∧ set vars = set (vs1 ++ vs2) ⇒
     traverse_heap heap p1 vars p3) ∧ (∀heap p1 d. traverse_heap heap p1 [Data d] p1) ∧
  (∀heap p1 n t. MEM n p1 ⇒ traverse_heap heap p1 [Pointer n t] p1) ∧
  ∀heap p1 n t p2 xs l d.
    heap_lookup n heap = SOME (DataElement xs l d) ∧ traverse_heap heap (n::p1) xs p2 ⇒
    traverse_heap heap p1 [Pointer n t] p2 -/
inductive traverse_heap : {α β : Type} → List (heap_element α β) → List Nat → List (heap_address α) → List Nat → Prop where
  | rule1 : ∀ (heap : List (heap_element α β)) (p1 : List Nat), traverse_heap heap p1 [] p1
  | rule2 : ∀ (heap : List (heap_element α β)) (vs1 vs2 vars : List (heap_address α)) (p1 p2 p3 : List Nat),
        traverse_heap heap p1 vs1 p2 →
          traverse_heap heap p2 vs2 p3 → LIST_TO_SET vars = LIST_TO_SET (APPEND vs1 vs2) → traverse_heap heap p1 vars p3
  | rule3 : ∀ (heap : List (heap_element α β)) (p1 : List Nat) (d : α), traverse_heap heap p1 [heap_address.Data d] p1
  | rule4 : ∀ (heap : List (heap_element α β)) (p1 : List Nat) (n : Nat) (t : α),
        IN n (LIST_TO_SET p1) → traverse_heap heap p1 [heap_address.Pointer n t] p1
  | rule5 : ∀ (heap : List (heap_element α β)) (p1 : List Nat) (n : Nat) (t : α) (p2 : List Nat) (xs : List (heap_address α))
        (l : Nat) (d : β),
        heap_lookup n heap = some (heap_element.DataElement xs l d) →
          traverse_heap heap (n :: p1) xs p2 → traverse_heap heap p1 [heap_address.Pointer n t] p2

/- HOL4: ∀names s.
    cut_locals names s = case cut_env names s.locals of NONE => s with locals := LN | SOME env => s with locals := env -/
def cut_locals {α β : Type} (names : spt Unit) (s : dataSem.state α β) : dataSem.state α β :=
  match cut_env names (dataSem.state.locals s) with
  | none => { s with locals := LN }
  | some env => { s with locals := env }

/- HOL4: ∀sl tl. join_env_locals sl tl = join_env sl (toAList (inter tl (adjust_set sl))) -/
def join_env_locals {α β : Type} [Nonempty α] (sl : spt α) (tl : spt β) : List (α × β) :=
  join_env sl (toAList (inter tl (adjust_set sl)))

end data_to_word_gcProof
