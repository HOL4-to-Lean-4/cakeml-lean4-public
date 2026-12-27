import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Prelude.M16Library
import CakeML.Aux.M20PartD.Copy
import CakeML.Aux.M20PartE.Alloc
import CakeML.Aux.M20PartF.Basic
import CakeML.Aux.M20PartF.Bridge
import CakeML.Aux.M20PartF.Install
import CakeML.Aux.M20PartF.Box
import CakeML.Aux.M20PartF.Refs
import CakeML.Aux.M20PartF.Scan
import CakeML.Aux.M20PartF.Semantics
import CakeML.Aux.M20PartF.Inst
import CakeML.Aux.M20PartF.NoGC
import CakeML.Aux.M20PartF.Stubs
import CakeML.Aux.M20PartF.Eval
import CakeML.Aux.M20PartF.Labels

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace stack_allocProof
open HOL
open backend_common (metadata)
open data_to_word (config)
open stackLang (prog store_name)
open stackSem (bit_length dec_stack enc_stack filter_bitmap full_read_bitmap map_bitmap state)
open stack_alloc (prog_comp)
open wordSem (word_loc)
open word_gcFunctions (word_gc_fun word_gc_move_roots word_gen_gc_move_roots word_gen_gc_partial_move_roots)

/- HOL4: ∀w. get_bits w = GENLIST (λi. w ' i) (bit_length w − 1) -/
def get_bits {α : Type} (w : word α) : List Prop := GENLIST (fun i => fcp_index w i) (bit_length w - 1)

/- HOL4: ∀conf stack bitmaps i1 pa1 curr m dm.
    word_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm) =
    case enc_stack bitmaps stack of
      NONE => (ARB,ARB,ARB,ARB,F)
    | SOME wl_list =>
      (let
         (wl,i2,pa2,m2,c2) = word_gc_move_roots conf (wl_list,i1,pa1,curr,m,dm)
       in
         case dec_stack bitmaps wl stack of NONE => (ARB,ARB,ARB,ARB,F) | SOME stack => (stack,i2,pa2,m2,c2)) -/
def word_gc_move_roots_bitmaps {α β : Type} : config → List (word_loc α) × List (word β) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → List (word_loc α) × word α × word α × (word α → word_loc α) × Prop
  | conf, (stack, bitmaps, i1, pa1, curr, m, dm) =>
    match enc_stack bitmaps stack with
    | none => (ARB, ARB, ARB, ARB, False)
    | some wl_list =>
      let (wl, (i2, (pa2, (m2, c2)))) := word_gc_move_roots conf (wl_list, i1, pa1, curr, m, dm);
      match dec_stack bitmaps wl stack with
      | none => (ARB, ARB, ARB, ARB, False)
      | some stack => (stack, i2, pa2, m2, c2)

/- HOL4: ∀conf w stack bitmaps i1 pa1 curr m dm.
    word_gc_move_bitmaps conf (w,stack,bitmaps,i1,pa1,curr,m,dm) =
    case full_read_bitmap bitmaps w of
      NONE => NONE
    | SOME bs =>
      case filter_bitmap bs stack of
        NONE => NONE
      | SOME (ts,ws) =>
        (let
           (wl,i2,pa2,m2,c2) = word_gc_move_roots conf (ts,i1,pa1,curr,m,dm)
         in
           case map_bitmap bs wl stack of NONE => NONE | SOME (v1,v2) => SOME (v1,ws,i2,pa2,m2,c2)) -/
def word_gc_move_bitmaps {α β γ : Type} : config → word_loc β × List (word_loc α) × List (word γ) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, bitmaps, i1, pa1, curr, m, dm) =>
    match Option.map (fun x => List.map (fun x => x = true) x) (full_read_bitmap bitmaps w) with
    | none => none
    | some bs =>
      match filter_bitmap (List.map (fun x => decide x) bs) stack with
      | none => none
      | some v3 =>
        match v3 with
        | (ts, ws) =>
          let (wl, (i2, (pa2, (m2, c2)))) := word_gc_move_roots conf (ts, i1, pa1, curr, m, dm);
          match map_bitmap (List.map (fun x => decide x) bs) wl stack with
          | none => none
          | some v =>
            match v with
            | (v1, _) => some (v1, ws, i2, pa2, m2, c2)

/- HOL4: ∀conf w stack i1 pa1 curr m dm.
    word_gc_move_bitmap conf (w,stack,i1,pa1,curr,m,dm) =
    (let
       bs = get_bits w
     in
       case filter_bitmap bs stack of
         NONE => NONE
       | SOME (ts,ws) =>
         (let
            (wl,i2,pa2,m2,c2) = word_gc_move_roots conf (ts,i1,pa1,curr,m,dm)
          in
            case map_bitmap bs wl stack of NONE => NONE | SOME (hd,v2) => SOME (hd,ws,i2,pa2,m2,c2))) -/
def word_gc_move_bitmap {α β : Type} : config → word β × List (word_loc α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, i1, pa1, curr, m, dm) =>
    let bs := get_bits w;
    match filter_bitmap (List.map (fun x => decide x) bs) stack with
    | none => none
    | some v1 =>
      match v1 with
      | (ts, ws) =>
        let (wl, (i2, (pa2, (m2, c2)))) := word_gc_move_roots conf (ts, i1, pa1, curr, m, dm);
        match map_bitmap (List.map (fun x => decide x) bs) wl stack with
        | none => none
        | some v =>
          match v with
          | (hd, _) => some (hd, ws, i2, pa2, m2, c2)

/- HOL4: ∀conf stack bitmaps i1 pa1 ib1 pb1 curr m dm.
    word_gen_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) =
    case enc_stack bitmaps stack of
      NONE => (ARB,ARB,ARB,ARB,ARB,ARB,F)
    | SOME wl_list =>
      (let
         (wl,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots conf (wl_list,i1,pa1,ib1,pb1,curr,m,dm)
       in
         case dec_stack bitmaps wl stack of
           NONE => (ARB,ARB,ARB,ARB,ARB,ARB,F)
         | SOME stack => (stack,i2,pa2,ib2,pb2,m2,c2)) -/
def word_gen_gc_move_roots_bitmaps {α β : Type} : config → List (word_loc α) ×
  List (word β) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop
  | conf, (stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =>
    match enc_stack bitmaps stack with
    | none => (ARB, ARB, ARB, ARB, ARB, ARB, False)
    | some wl_list =>
      let (wl, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) :=
        word_gen_gc_move_roots conf (wl_list, i1, pa1, ib1, pb1, curr, m, dm);
      match dec_stack bitmaps wl stack with
      | none => (ARB, ARB, ARB, ARB, ARB, ARB, False)
      | some stack => (stack, i2, pa2, ib2, pb2, m2, c2)

/- HOL4: ∀conf stack bitmaps i1 pa1 curr m dm gs rs.
    word_gen_gc_partial_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) =
    case enc_stack bitmaps stack of
      NONE => (ARB,ARB,ARB,ARB,F)
    | SOME wl_list =>
      (let
         (wl,i2,pa2,m2,c2) = word_gen_gc_partial_move_roots conf (wl_list,i1,pa1,curr,m,dm,gs,rs)
       in
         case dec_stack bitmaps wl stack of NONE => (ARB,ARB,ARB,ARB,F) | SOME stack => (stack,i2,pa2,m2,c2)) -/
def word_gen_gc_partial_move_roots_bitmaps {α β : Type} : config → List (word_loc α) ×
  List (word β) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → List (word_loc α) × word α × word α × (word α → word_loc α) × Prop
  | conf, (stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =>
    match enc_stack bitmaps stack with
    | none => (ARB, ARB, ARB, ARB, False)
    | some wl_list =>
      let (wl, (i2, (pa2, (m2, c2)))) := word_gen_gc_partial_move_roots conf (wl_list, i1, pa1, curr, m, dm, gs, rs);
      match dec_stack bitmaps wl stack with
      | none => (ARB, ARB, ARB, ARB, False)
      | some stack => (stack, i2, pa2, m2, c2)

/- HOL4: ∀conf w stack bitmaps i1 pa1 ib1 pb1 curr m dm.
    word_gen_gc_move_bitmaps conf (w,stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) =
    case full_read_bitmap bitmaps w of
      NONE => NONE
    | SOME bs =>
      case filter_bitmap bs stack of
        NONE => NONE
      | SOME (ts,ws) =>
        (let
           (wl,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots conf (ts,i1,pa1,ib1,pb1,curr,m,dm)
         in
           case map_bitmap bs wl stack of NONE => NONE | SOME (v1,v2) => SOME (v1,ws,i2,pa2,ib2,pb2,m2,c2)) -/
def word_gen_gc_move_bitmaps {α β γ : Type} : config → word_loc β ×
  List (word_loc α) ×
    List (word γ) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =>
    match Option.map (fun x => List.map (fun x => x = true) x) (full_read_bitmap bitmaps w) with
    | none => none
    | some bs =>
      match filter_bitmap (List.map (fun x => decide x) bs) stack with
      | none => none
      | some v3 =>
        match v3 with
        | (ts, ws) =>
          let (wl, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) :=
            word_gen_gc_move_roots conf (ts, i1, pa1, ib1, pb1, curr, m, dm);
          match map_bitmap (List.map (fun x => decide x) bs) wl stack with
          | none => none
          | some v =>
            match v with
            | (v1, _) => some (v1, ws, i2, pa2, ib2, pb2, m2, c2)

/- HOL4: ∀conf w stack bitmaps i1 pa1 curr m dm gs rs.
    word_gen_gc_partial_move_bitmaps conf (w,stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) =
    case full_read_bitmap bitmaps w of
      NONE => NONE
    | SOME bs =>
      case filter_bitmap bs stack of
        NONE => NONE
      | SOME (ts,ws) =>
        (let
           (wl,i2,pa2,m2,c2) = word_gen_gc_partial_move_roots conf (ts,i1,pa1,curr,m,dm,gs,rs)
         in
           case map_bitmap bs wl stack of NONE => NONE | SOME (v1,v2) => SOME (v1,ws,i2,pa2,m2,c2)) -/
def word_gen_gc_partial_move_bitmaps {α β γ : Type} : config → word_loc β ×
  List (word_loc α) ×
    List (word γ) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =>
    match Option.map (fun x => List.map (fun x => x = true) x) (full_read_bitmap bitmaps w) with
    | none => none
    | some bs =>
      match filter_bitmap (List.map (fun x => decide x) bs) stack with
      | none => none
      | some v3 =>
        match v3 with
        | (ts, ws) =>
          let (wl, (i2, (pa2, (m2, c2)))) := word_gen_gc_partial_move_roots conf (ts, i1, pa1, curr, m, dm, gs, rs);
          match map_bitmap (List.map (fun x => decide x) bs) wl stack with
          | none => none
          | some v =>
            match v with
            | (v1, _) => some (v1, ws, i2, pa2, m2, c2)

/- HOL4: ∀conf w stack i1 pa1 ib1 pb1 curr m dm.
    word_gen_gc_move_bitmap conf (w,stack,i1,pa1,ib1,pb1,curr,m,dm) =
    (let
       bs = get_bits w
     in
       case filter_bitmap bs stack of
         NONE => NONE
       | SOME (ts,ws) =>
         (let
            (wl,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots conf (ts,i1,pa1,ib1,pb1,curr,m,dm)
          in
            case map_bitmap bs wl stack of NONE => NONE | SOME (hd,v2) => SOME (hd,ws,i2,pa2,ib2,pb2,m2,c2))) -/
def word_gen_gc_move_bitmap {α β : Type} : config → word β × List (word_loc α) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, i1, pa1, ib1, pb1, curr, m, dm) =>
    let bs := get_bits w;
    match filter_bitmap (List.map (fun x => decide x) bs) stack with
    | none => none
    | some v1 =>
      match v1 with
      | (ts, ws) =>
        let (wl, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) := word_gen_gc_move_roots conf (ts, i1, pa1, ib1, pb1, curr, m, dm);
        match map_bitmap (List.map (fun x => decide x) bs) wl stack with
        | none => none
        | some v =>
          match v with
          | (hd, _) => some (hd, ws, i2, pa2, ib2, pb2, m2, c2)

/- HOL4: ∀conf w stack i1 pa1 curr m dm gs rs.
    word_gen_gc_partial_move_bitmap conf (w,stack,i1,pa1,curr,m,dm,gs,rs) =
    (let
       bs = get_bits w
     in
       case filter_bitmap bs stack of
         NONE => NONE
       | SOME (ts,ws) =>
         (let
            (wl,i2,pa2,m2,c2) = word_gen_gc_partial_move_roots conf (ts,i1,pa1,curr,m,dm,gs,rs)
          in
            case map_bitmap bs wl stack of NONE => NONE | SOME (hd,v2) => SOME (hd,ws,i2,pa2,m2,c2))) -/
def word_gen_gc_partial_move_bitmap {α β : Type} : config → word β × List (word_loc α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
  | conf, (w, stack, i1, pa1, curr, m, dm, gs, rs) =>
    let bs := get_bits w;
    match filter_bitmap (List.map (fun x => decide x) bs) stack with
    | none => none
    | some v1 =>
      match v1 with
      | (ts, ws) =>
        let (wl, (i2, (pa2, (m2, c2)))) := word_gen_gc_partial_move_roots conf (ts, i1, pa1, curr, m, dm, gs, rs);
        match map_bitmap (List.map (fun x => decide x) bs) wl stack with
        | none => none
        | some v =>
          match v with
          | (hd, _) => some (hd, ws, i2, pa2, m2, c2)

/- HOL4: ∀c code oracle s.
    make_init c code oracle s =
    s with
    <|code := code; use_alloc := T; use_stack := T; gc_fun := word_gc_fun c;
      compile := (λc. s.compile c ∘ MAP prog_comp); compile_oracle := oracle|> -/
def make_init {α β γ : Type} (c : config) (code : spt (prog × metadata)) (oracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (s : state α β γ) : state α β γ :=
  { s with
    compile := fun c => state.compile s c ∘ MAP prog_comp, compile_oracle := oracle, gc_fun := word_gc_fun c,
    use_stack := decide (K True (state.use_stack s = true)), use_alloc := decide (K True (state.use_alloc s = true)),
    code := code }

end stack_allocProof

namespace stack_allocProof
open HOL
open asm (addr arch_bytes arch_shift arch_width arch_width_bits arch_wordsize architecture asm_config binop cmp int_offset_ok memop reg_imm)
open backend_common (metadata word_shift)
open data_to_word (Generational None Simple conf_ok config gc_kind get_gen_size shift_length)
open ffi (Fail behaviour)
open misc (good_dimindex)
open mlstring (mlstring)
open sptree (fromAList lookup toAList)
open stackLang (AllocSize Call CurrHeap EndOfHeap GenStart GlobReal Globals HeapLength NextFree OtherHeap Skip Temp TriggerGC gc_stub_location prog store_name)
open stackProps (alloc_arg call_args extract_labels reg_bound reg_name stack_asm_name stack_asm_remove)
open stackSem (alloc bit_length dec_stack enc_stack evaluate filter_bitmap find_code gc get_labels get_var get_var_imm loc_check map_bitmap result semantics state)
open stack_alloc (SetNewTrigger comp compile memcpy_code next_lab prog_comp word_gc_code word_gc_move_bitmap_code word_gc_move_bitmaps_code word_gc_move_code word_gc_move_list_code word_gc_move_loop_code word_gc_move_roots_bitmaps_code word_gen_gc_move_bitmap_code word_gen_gc_move_bitmaps_code word_gen_gc_move_code word_gen_gc_move_data_code word_gen_gc_move_list_code word_gen_gc_move_loop_code word_gen_gc_move_refs_code word_gen_gc_move_roots_bitmaps_code word_gen_gc_partial_move_bitmap_code word_gen_gc_partial_move_bitmaps_code word_gen_gc_partial_move_code word_gen_gc_partial_move_data_code word_gen_gc_partial_move_list_code word_gen_gc_partial_move_ref_list_code word_gen_gc_partial_move_roots_bitmaps_code)
open wordSem (Word buffer isWord is_fwd_ptr theWord word_loc)
open word_gcFunctions (glob_real memcpy new_trig word_gc_fun word_gc_fun_assum word_gc_move word_gc_move_list word_gc_move_loop word_gc_move_roots word_gen_gc_can_do_partial word_gen_gc_move word_gen_gc_move_data word_gen_gc_move_list word_gen_gc_move_loop word_gen_gc_move_refs word_gen_gc_move_roots word_gen_gc_partial_move word_gen_gc_partial_move_data word_gen_gc_partial_move_list word_gen_gc_partial_move_ref_list word_gen_gc_partial_move_roots word_gen_size)

/- HOL4: arch_bytes aw = arch_width_bits aw DIV 8 ∧ arch_shift aw = shift (arch_width_bits aw) -/
theorem arch_size (aw : arch_width) :
    arch_bytes aw = arch_width_bits aw / 8 ∧ arch_shift aw = word_shift (arch_width_bits aw) := by
  cases aw <;> constructor <;> rfl

/- HOL4: &(arch_bytes aw − 1) = if arch_width_bits aw = 32 then 3 else 7 -/
theorem arch_byte_mask (aw : arch_width) :
    int_of_num (arch_bytes aw - 1) = if arch_width_bits aw = 32 then int_of_num 3 else int_of_num 7 := by
  cases aw <;> rfl

/- HOL4: w2n n * 2 ** a < dimword (:α) ⇒ n ≪ a ⋙ a = n -/
theorem lsl_lsr {α : Type} (n : word α) (a : Nat) :
    w2n n * 2 ^ a < dimword α → word_lsr (word_lsl n a) a = n := by
  intro h
  apply BitVec.eq_of_toNat_eq
  unfold w2n dimword at h
  unfold word_lsr word_lsl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/- HOL4: good_dimindex (:α) ∧ w2n bytes_in_word * w2n n < dimword (:α) ⇒ (bytes_in_word * n) ⋙ shift (dimindex (:α)) = n -/
theorem bytes_in_word_word_shift {α : Type} (n : word α) :
    good_dimindex α ∧ w2n (bytes_in_word : word α) * w2n n < dimword α →
      word_lsr (word_mul bytes_in_word n) (word_shift (dimindex α)) = n := by
  rintro ⟨hd, h⟩
  have he := Aux.M20PartD.byte_pow hd
  apply BitVec.eq_of_toNat_eq
  unfold w2n dimword at h
  unfold word_lsr word_mul
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  unfold w2n at he
  rw [he, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/- HOL4: get_var_imm ri s = case ri of Reg n => get_var n s | Imm w => SOME (Word (i2w w)) -/
theorem get_var_imm_case {γ β α : Type} (ri : reg_imm) (s : state α β γ) :
    get_var_imm ri s =
      match ri with
      | .Reg n => get_var n s
      | .Imm w => some (Word (i2w w)) := by
  cases ri <;> rfl

/- HOL4: prog_comp = (λ(n,p). (n,((λp. FST (comp n (next_lab p 2) p)) ## I) p)) -/
theorem prog_comp_lemma {α : Type} :
    (prog_comp : Nat × prog × α → Nat × prog × α) = fun (n, p) =>
      (n, PAIR_MAP (fun p => Prod.fst (comp n (next_lab p 2) p)) I p) := by
  rfl

/- HOL4: FST (prog_comp pp) = FST pp -/
theorem FST_prog_comp {α : Type} (pp : Nat × prog × α) : Prod.fst (prog_comp pp) = Prod.fst pp := by
  rfl

/- HOL4: lookup dest s.code = SOME x ∧ dest ≠ gc_stub_location ⇒
  ∃m1 n1. lookup dest (fromAList (compile aw c (toAList s.code))) = SOME (FST (comp m1 n1 (FST x)),SND x) -/
theorem lookup_IMP_lookup_compile {γ β α : Type} (dest : Nat) (s : state α β γ) (x : prog × metadata) (aw : arch_width) (c : config) :
    lookup dest (state.code s) = some x ∧ ¬dest = gc_stub_location →
      ∃ m1 n1,
        lookup dest (fromAList (compile aw c (toAList (state.code s)))) =
          some (Prod.fst (comp m1 n1 (Prod.fst x)), Prod.snd x) := by
  rintro ⟨hl, hn⟩
  refine ⟨dest, next_lab x.1 2, ?_⟩
  rw [Aux.lookup_fromAList, compile, stack_alloc.stubs, List.cons_append,
    List.nil_append, ALOOKUP, if_neg (Ne.symm hn), Aux.M20PartD.prog_lookup,
    Aux.M12PartC.alookup_toAList, hl]
  rfl

/- HOL4: ∀x q stack p0 p1.
    filter_bitmap x stack = SOME (p0,p1) ∧ LENGTH q = LENGTH p0 ⇒
    map_bitmap x (q ++ q') stack = case map_bitmap x q stack of NONE => NONE | SOME (hd,ts,ws) => SOME (hd,ts ++ q',ws) -/
theorem map_bitmap_APPEND {α : Type} (q' : List α) (x : List Prop) (q : List α) (stack : List α) (p0 : List α) (p1 : List α) :
    filter_bitmap (List.map (fun x => decide x) x) stack = some (p0, p1) ∧ LENGTH q = LENGTH p0 →
      map_bitmap (List.map (fun x => decide x) x) (APPEND q q') stack =
        match map_bitmap (List.map (fun x => decide x) x) q stack with
        | none => none
        | some v =>
          match v with
          | (hd, v2) =>
            match v2 with
            | (ts, ws) => some (hd, APPEND ts q', ws) := by
  rintro ⟨hf, hq⟩
  obtain ⟨ys, hy⟩ := Aux.M20PartD.map_extra _ _ q _ _ hf hq
  have he := hy []
  rw [List.append_nil] at he
  rw [APPEND, hy, he]
  rfl

/- HOL4: ∀x t q xs xs1 z ys ys1.
    filter_bitmap x t = SOME (xs,xs1) ∧ LENGTH q = LENGTH xs ∧ map_bitmap x q t = SOME (ys,z,ys1) ⇒ z = [] ∧ ys1 = xs1 -/
theorem filter_bitmap_map_bitmap {α : Type} (x : List Prop) (t : List α) (q : List α) (xs : List α) (xs1 : List α) (z : List α) (ys : List α) (ys1 : List α) :
    filter_bitmap (List.map (fun x => decide x) x) t = some (xs, xs1) ∧
        LENGTH q = LENGTH xs ∧ map_bitmap (List.map (fun x => decide x) x) q t = some (ys, z, ys1) →
      z = [] ∧ ys1 = xs1 := by
  rintro ⟨hf, hq, hm⟩
  obtain ⟨out, hy⟩ := Aux.M20PartD.map_extra _ _ q _ _ hf hq
  have he := hy []
  rw [List.append_nil, hm] at he
  exact (Prod.mk.inj (Option.some.inj he)).2 |> Prod.mk.inj

/- HOL4: ∀w. w ⋙ bit_length w = 0w ∧ ∀n. n < bit_length w ⇒ w ⋙ n ≠ 0w -/
theorem bit_length_thm {α : Type} (w : word α) :
    word_lsr w (bit_length w) = n2w 0 ∧ ∀ (n : Nat), n < bit_length w → ¬word_lsr w n = n2w 0 := by
  simp only [Aux.M20PartD.shift_zero, ← Aux.M20PartD.length_le]
  exact ⟨Nat.le_refl _, fun _ h => Nat.not_le.mpr h⟩

/- HOL4: w ⋙ dimindex (:α) = 0w -/
theorem word_lsr_dimindex {α : Type} (w : word α) : word_lsr w (dimindex α) = n2w 0 := by
  exact (Aux.M20PartD.shift_zero w _).2 w.isLt

/- HOL4: bit_length w ≤ dimindex (:α) -/
theorem bit_length_LESS_EQ_dimindex {α : Type} (w : word α) : bit_length w ≤ dimindex α := by
  exact (Aux.M20PartD.length_le w _).2 w.isLt

/- HOL4: w ⋙ n = 0w ∧ word_msb w ⇒ dimindex (:α) ≤ n -/
theorem shift_to_zero_word_msb {α : Type} (w : word α) (n : Nat) :
    word_lsr w n = n2w 0 ∧ word_msb w → dimindex α ≤ n := by
  rw [Aux.M20PartD.shift_zero, Aux.M20PartD.msb_bound]
  rintro ⟨h, hm⟩
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le_of_gt h (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hm)

/- HOL4: ∀h. word_msb h ⇒ bit_length h = dimindex (:α) -/
theorem word_msb_IMP_bit_length {α : Type} (h : word α) : word_msb h → bit_length h = dimindex α := by
  intro hm
  exact Nat.le_antisymm (bit_length_LESS_EQ_dimindex h)
    (shift_to_zero_word_msb h _ ⟨(bit_length_thm h).1, hm⟩)

/- HOL4: word_msb h ⇒ GENLIST (λi. h ' i) (dimindex (:α) − 1) = get_bits h -/
theorem get_bits_intro {α : Type} (h : word α) :
    word_msb h → GENLIST (fun i => fcp_index h i) (dimindex α - 1) = get_bits h := by
  intro hm
  rw [get_bits, word_msb_IMP_bit_length h hm]

/- HOL4: ∀xs stack ys.
    filter_bitmap (xs ++ ys) stack =
    case filter_bitmap xs stack of NONE => NONE | SOME (zs,rs) => case filter_bitmap ys rs of NONE => NONE | SOME (zs2,rs) => SOME (zs ++ zs2,rs) -/
theorem filter_bitmap_APPEND {α : Type} (xs : List Prop) (stack : List α) (ys : List Prop) :
    filter_bitmap (List.map (fun x => decide x) (APPEND xs ys)) stack =
      match filter_bitmap (List.map (fun x => decide x) xs) stack with
      | none => none
      | some v1 =>
        match v1 with
        | (zs, rs) =>
          match filter_bitmap (List.map (fun x => decide x) ys) rs with
          | none => none
          | some v =>
            match v with
            | (zs2, rs) => some (APPEND zs zs2, rs) := by
  unfold APPEND
  rw [List.map_append]
  generalize List.map (fun x : Prop => decide x) xs = bs
  induction bs generalizing stack with
  | nil =>
    simp only [List.nil_append, filter_bitmap]
    cases filter_bitmap (List.map (fun x => decide x) ys) stack <;> rfl
  | cons b bs ih =>
    cases stack with
    | nil => cases b <;> rfl
    | cons a t =>
      cases b with
      | false => exact ih t
      | true =>
        simp only [List.cons_append, filter_bitmap, ih]
        cases filter_bitmap bs t with
        | none => rfl
        | some p =>
          simp only [Option.map_some]
          cases filter_bitmap (List.map (fun x => decide x) ys) p.2 <;> rfl

/- HOL4: w ≠ 0w ⇒ bit_length w − 1 = bit_length (w ⋙ 1) -/
theorem bit_length_minus_1 {α : Type} (w : word α) :
    ¬w = n2w 0 → bit_length w - 1 = bit_length (word_lsr w 1) := by
  intro _
  have he (n : Nat) : bit_length w - 1 ≤ n ↔ bit_length (word_lsr w 1) ≤ n := by
    rw [Nat.sub_le_iff_le_add, Aux.M20PartD.length_le, Aux.M20PartD.length_le,
      word_lsr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.pow_succ, Nat.pow_one]
  exact Nat.le_antisymm ((he _).2 (Nat.le_refl _)) ((he _).1 (Nat.le_refl _))

/- HOL4: bit_length w = 1 ⇔ w = 1w -/
theorem bit_length_eq_1 {α : Type} (w : word α) : (bit_length w = 1) = (w = n2w 1) := by
  have h0 := Aux.M20PartD.length_le w 0
  have h1 := Aux.M20PartD.length_le w 1
  have hd := Nat.one_lt_two_pow (dimindex_ne_zero α)
  rw [BitVec.toNat_eq (x := w), n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  simp only [Nat.pow_zero, Nat.pow_one] at h0 h1
  apply propext
  omega

/- HOL4: ∀w. w && 1w = 0w ⇔ ¬w ' 0 -/
theorem word_and_one_eq_0_iff {α : Type} (w : word α) : (word_and w (n2w 1) = n2w 0) = ¬fcp_index w 0 := by
  have hd := dimindex_ne_zero α
  rw [BitVec.toNat_eq, word_and, BitVec.toNat_and, fcp_index, if_pos (by omega)]
  change (_ &&& (n2w (α := α) 1).toNat = (n2w (α := α) 0).toNat) = (¬w.toNat.testBit 0 = true)
  simp only [n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hd),
    Nat.zero_mod, Nat.and_one_is_mod, Nat.testBit_zero, decide_eq_true_eq]
  apply propext
  omega

/- HOL4: $! P ⇔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ ∀x. 9 < x ⇒ P x -/
theorem split_num_forall_to_10 (P : Nat → Prop) :
    (∀ (x : Nat), P x) = (P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ ∀ (x : Nat), 9 < x → P x) := by
  apply propext
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, fun x _ => h x⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h⟩ x
    by_cases hx : 9 < x
    · exact h x hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
        x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
    rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> subst x <;> assumption

/- HOL4: shift (dimindex (:α)) ≠ 0 -/
theorem word_shift_not_0 {α : Type} : ¬word_shift (dimindex α) = 0 := by
  unfold word_shift
  split <;> decide

/- HOL4: (n -- 0) w = w ≪ (dimindex (:α) − n − 1) ⋙ (dimindex (:α) − n − 1) -/
theorem select_lower_lemma {α : Type} (n : Nat) (w : word α) :
    word_bits n 0 w = word_lsr (word_lsl w (dimindex α - n - 1)) (dimindex α - n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits, BITS, n2w, w2n, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one,
    Nat.sub_zero, word_lsr, word_lsl, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Aux.M20PartD.lower_mod _ _ _ w.isLt

/- HOL4: k ≤ n ⇒ (n -- k) w = (n − k -- 0) (w ⋙ k) -/
theorem select_eq_select_0 {α : Type} (k : Nat) (n : Nat) (w : word α) :
    k ≤ n → word_bits n k w = word_bits (n - k) 0 (word_lsr w k) := by
  intro hk
  simp only [word_bits, BITS, w2n, word_lsr, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.sub_zero,
    show n + 1 - k = n - k + 1 by omega]

/- HOL4: ∀w. is_fwd_ptr w ⇔ ∃v. w = Word v ∧ v && 3w = 0w -/
theorem is_fwd_ptr_iff {α : Type} (w : word_loc α) :
    is_fwd_ptr w = ∃ v, w = Word v ∧ word_and v (n2w 3) = n2w 0 := by
  cases w <;> simp [is_fwd_ptr]

/- HOL4: ∀w. isWord w ⇔ ∃v. w = Word v -/
theorem isWord_thm {α : Type} (w : word_loc α) : isWord w = ∃ v, w = Word v := by
  cases w <;> simp [isWord]

/- HOL4: ∀w. good_dimindex (:α) ⇒ (w <₊ 2w ⇔ w = 0w ∨ w = 1w) -/
theorem lower_2w_eq {α : Type} (w : word α) : good_dimindex α → word_lo w (n2w 2) = (w = n2w 0 ∨ w = n2w 1) := by
  intro hd
  have hb : 2 < 2 ^ dimindex α := by rcases hd with h | h <;> rw [h] <;> decide
  simp only [word_lo, w2n, BitVec.toNat_eq, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show 1 < 2 ^ dimindex α by omega), Nat.zero_mod]
  apply propext
  omega

/- HOL4: (init ++ old ++ [x] ++ st1)❲LENGTH init + LENGTH old❳ = x -/
theorem EL_LENGTH_ADD_LEMMA {α : Type} [Nonempty α] (init : List α) (old : List α) (x : α) (st1 : List α) :
    EL (LENGTH init + LENGTH old) (APPEND (APPEND (APPEND init old) [x]) st1) = x := by
  unfold LENGTH APPEND
  rw [← List.length_append, List.append_assoc]
  generalize init ++ old = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/- HOL4: (init ++ old ++ [x] ++ st1)❲LENGTH init + LENGTH old ↦ w❳ = init ++ old ++ [w] ++ st1 -/
theorem LUPDATE_LENGTH_ADD_LEMMA {α : Type} (w : α) (init : List α) (old : List α) (x : α) (st1 : List α) :
    LUPDATE w (LENGTH init + LENGTH old) (APPEND (APPEND (APPEND init old) [x]) st1) =
      APPEND (APPEND (APPEND init old) [w]) st1 := by
  unfold LENGTH APPEND
  rw [← List.length_append, List.append_assoc, List.append_assoc (init ++ old) [w]]
  generalize init ++ old = xs
  induction xs with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

/- HOL4: word_msb h ⇔ h ⋙ (dimindex (:α) − 1) ≠ 0w -/
theorem word_msb_IFF_lsr_EQ_0 {α : Type} (h : word α) : word_msb h = ¬word_lsr h (dimindex α - 1) = n2w 0 := by
  apply propext
  rw [Aux.M20PartD.msb_bound, Aux.M20PartD.shift_zero, Nat.not_lt]

/- HOL4: ∀x wl stack xs ys. map_bitmap x wl stack = SOME (xs,ys) ⇒ LENGTH xs = LENGTH x -/
theorem map_bitmap_IMP_LENGTH {α : Type} (x : List Prop) (wl : List α) (stack : List α) (xs : List α) (ys : List α × List α) :
    map_bitmap (List.map (fun x => decide x) x) wl stack = some (xs, ys) → LENGTH xs = LENGTH x := by
  unfold LENGTH
  rw [← List.length_map (f := fun p : Prop => decide p) (as := x)]
  generalize List.map (fun p : Prop => decide p) x = bs
  induction bs generalizing stack wl xs ys with
  | nil => simp [map_bitmap]; grind
  | cons b bs ih =>
    cases stack <;> cases b <;> cases wl <;>
      simp only [map_bitmap, Option.map_eq_some_iff, List.length_cons] <;>
      first | intro h; contradiction
            | rintro ⟨⟨zs, ts, rs⟩, hz, he⟩
              cases he
              exact congrArg Nat.succ (ih _ _ _ _ hz)

/- HOL4: ∀x stack q r. filter_bitmap x stack = SOME (q,r) ⇒ LENGTH stack = LENGTH x + LENGTH r -/
theorem filter_bitmap_IMP_LENGTH {α : Type} (x : List Prop) (stack : List α) (q : List α) (r : List α) :
    filter_bitmap (List.map (fun x => decide x) x) stack = some (q, r) → LENGTH stack = LENGTH x + LENGTH r := by
  unfold LENGTH
  rw [← List.length_map (f := fun p : Prop => decide p) (as := x)]
  generalize List.map (fun p : Prop => decide p) x = bs
  induction bs generalizing stack q r with
  | nil => simp [filter_bitmap]; grind
  | cons b bs ih =>
    cases stack with
    | nil => cases b <;> simp [filter_bitmap]
    | cons a t =>
      cases b with
      | false =>
        intro h
        simp [ih t q r h, Nat.succ_add]
      | true =>
        simp only [filter_bitmap, Option.map_eq_some_iff]
        rintro ⟨⟨zs, rs⟩, hz, he⟩
        cases he
        simp [ih t zs rs hz, Nat.succ_add]

/- HOL4: ∀n xs y ys. LENGTH xs = n ⇒ (xs ++ y::ys)❲n❳ = y -/
theorem EL_LENGTH_ADD_LEMMA_2 {α : Type} [Nonempty α] (n : Nat) (xs : List α) (y : α) (ys : List α) :
    LENGTH xs = n → EL n (APPEND xs (y :: ys)) = y := by
  rintro rfl
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/- HOL4: good_dimindex (:α) ∧ dimindex (:α) DIV 8 * n < dimword (:α) ⇒ (bytes_in_word * n2w n) ⋙ shift (dimindex (:α)) = n2w n -/
theorem bytes_in_word_word_shift_n2w {α : Type} (n : Nat) :
    good_dimindex α ∧ dimindex α / (8 : Nat) * n < dimword α →
      (word_lsr (word_mul bytes_in_word (n2w n)) (word_shift (dimindex α)) : word α) = n2w n := by
  rintro ⟨hd, hn⟩
  apply bytes_in_word_word_shift
  refine ⟨hd, Nat.lt_of_le_of_lt ?_ hn⟩
  unfold bytes_in_word w2n n2w
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)

/- HOL4: n < dimindex (:α) ⇒ n MOD dimword (:α) = n -/
theorem lt_dimindex_MOD_dimword {α : Type} (n : Nat) : n < dimindex α → n % dimword α = n := by
  intro h
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (Nat.lt_two_pow_self))

/- HOL4: ∀n a b m dm b1 m1 s.
    memcpy (n2w n) a b m dm = (b1,m1,T) ∧ n < dimword (:α) ∧ s.memory = m ∧ s.mdomain = dm ∧ get_var 0 s = SOME (Word (n2w n)) ∧ 1 ∈ FDOM s.regs ∧
    get_var 2 s = SOME (Word a) ∧ get_var 3 s = SOME (Word b) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃r1.
      evaluate (memcpy_code aw,s with clock := s.clock + n) =
      (NONE,s with <|memory := m1; regs := s.regs |++ [(0,Word 0w); (1,r1); (2,Word (a + n2w n * bytes_in_word)); (3,Word b1)]|>) -/
theorem memcpy_code_thm {β γ α : Type} (aw : arch_width) (n : Nat) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (b1 : word α) (m1 : word α → word_loc α) (s : state α γ β) :
    memcpy (n2w n : word α) a b m dm = (b1, m1, True) ∧
        n < dimword α ∧
          state.memory s = m ∧
            state.mdomain s = dm ∧
              get_var 0 s = some (Word (n2w n)) ∧
                IN 1 (FDOM (state.regs s)) ∧
                  get_var 2 s = some (Word a) ∧ get_var 3 s = some (Word b) ∧ arch_width_bits aw = dimindex α →
      ∃ r1,
        evaluate (memcpy_code aw, { s with clock := state.clock s + n }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, Word (n2w 0)), (1, r1), (2, Word (word_add a (word_mul (n2w n) bytes_in_word))), (3, Word b1)],
              memory := m1 }) := by
  rintro ⟨hm, hn, hs, hd, h0, h1, ha, hb, hw⟩
  subst m dm
  exact Aux.M20PartD.copy_run aw n s a b b1 m1 hn hm h0 h1 ha hb hw

/- HOL4: ∀w a b m dm b1 m1 s.
    memcpy w a b m dm = (b1,m1,T) ∧ s.memory = m ∧ s.mdomain = dm ∧ get_var 0 s = SOME (Word w) ∧ 1 ∈ FDOM s.regs ∧
    get_var 2 s = SOME (Word a) ∧ get_var 3 s = SOME (Word b) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃r1.
      evaluate (memcpy_code aw,s with clock := s.clock + w2n w) =
      (NONE,
       s with <|memory := m1; regs := s.regs |++ [(0,Word 0w); (1,r1); (2,Word (a + w * bytes_in_word)); (3,Word b1)]|>) -/
theorem memcpy_code_thm_2 {α β γ : Type} (aw : arch_width) (w : word α) (a : word α) (b : word α) (m : word α → word_loc α) (dm : word α → Prop) (b1 : word α) (m1 : word α → word_loc α) (s : state α γ β) :
    memcpy w a b m dm = (b1, m1, True) ∧
        state.memory s = m ∧
          state.mdomain s = dm ∧
            get_var 0 s = some (Word w) ∧
              IN 1 (FDOM (state.regs s)) ∧
                get_var 2 s = some (Word a) ∧ get_var 3 s = some (Word b) ∧ arch_width_bits aw = dimindex α →
      ∃ r1,
        evaluate (memcpy_code aw, { s with clock := state.clock s + w2n w }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, Word (n2w 0)), (1, r1), (2, Word (word_add a (word_mul w bytes_in_word))), (3, Word b1)],
              memory := m1 }) := by
  rintro ⟨hm, hs⟩
  have hw : (n2w (w2n w) : word α) = w := by simp [n2w, w2n]
  have ht := memcpy_code_thm aw (w2n w) a b m dm b1 m1 s
  rw [hw] at ht
  exact ht ⟨hm, w.isLt, hs⟩

/- HOL4: conf.gc_kind = Simple ⇒
  word_gc_fun conf (roots,m,dm,s) =
  (let
     (w1,i1,pa1,m1,c1) = word_gc_move conf (s⟨Globals⟩,0w,theWord s⟨OtherHeap⟩,theWord s⟨CurrHeap⟩,m,dm);
     (ws2,i2,pa2,m2,c2) = word_gc_move_roots conf (roots,i1,pa1,theWord s⟨CurrHeap⟩,m1,dm);
     (i1,pa1,m1,c2) = word_gc_move_loop (dimword (:α)) conf (theWord s⟨OtherHeap⟩,i2,pa2,theWord s⟨CurrHeap⟩,m2,dm,c1 ∧ c2);
     s1 =
       s |++
       [(CurrHeap,Word (theWord s⟨OtherHeap⟩)); (OtherHeap,Word (theWord s⟨CurrHeap⟩)); (NextFree,Word pa1);
        (TriggerGC,Word (theWord s⟨OtherHeap⟩ + theWord s⟨HeapLength⟩)); (EndOfHeap,Word (theWord s⟨OtherHeap⟩ + theWord s⟨HeapLength⟩)); (Globals,w1);
        (GlobReal,glob_real conf (theWord s⟨OtherHeap⟩) w1)]
   in
     if word_gc_fun_assum conf s ∧ c2 then SOME (ws2,m1,s1) else NONE) -/
theorem word_gc_fun_thm {α : Type} (conf : config) (roots : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) :
    data_to_word.recordtype.config.seldef.gc_kind conf = Simple →
      word_gc_fun conf (roots, m, dm, s) =
        let (w1, (i1, (pa1, (m1, c1)))) :=
          word_gc_move conf (FAPPLY s Globals, n2w 0, theWord (FAPPLY s OtherHeap), theWord (FAPPLY s CurrHeap), m, dm);
        let (ws2, (i2, (pa2, (m2, c2)))) := word_gc_move_roots conf (roots, i1, pa1, theWord (FAPPLY s CurrHeap), m1, dm);
        let (_, (pa1, (m1, c2))) :=
          word_gc_move_loop (dimword α) conf
            (theWord (FAPPLY s OtherHeap), i2, pa2, theWord (FAPPLY s CurrHeap), m2, dm, c1 ∧ c2);
        let s1 :=
          FUPDATE_LIST s
            [(CurrHeap, Word (theWord (FAPPLY s OtherHeap))), (OtherHeap, Word (theWord (FAPPLY s CurrHeap))),
              (NextFree, Word pa1),
              (TriggerGC, Word (word_add (theWord (FAPPLY s OtherHeap)) (theWord (FAPPLY s HeapLength)))),
              (EndOfHeap, Word (word_add (theWord (FAPPLY s OtherHeap)) (theWord (FAPPLY s HeapLength)))), (Globals, w1),
              (GlobReal, glob_real conf (theWord (FAPPLY s OtherHeap)) w1)];
        if word_gc_fun_assum conf s ∧ c2 then some (ws2, m1, s1) else none := by
  intro h
  change conf.gc_kind = .Simple at h
  simp only [word_gc_fun, h, word_gcFunctions.word_full_gc]
  rfl

/- HOL4: ∀k conf pb i pa old m dm i1 pa1 m1 c1. word_gc_move_loop k conf (pb,i,pa,old,m,dm,F) = (i1,pa1,m1,c1) ⇒ ¬c1 -/
theorem word_gc_move_loop_F {α : Type} (k : Nat) (conf : config) (pb : word α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    word_gc_move_loop k conf (pb, i, pa, old, m, dm, False) = (i1, pa1, m1, c1) → ¬c1 := by
  intro h
  have ho := Aux.M20PartD.loop_ok k conf pb i pa old m dm False
  rw [h] at ho
  exact ho

/- HOL4: word_gc_move_loop k conf (pb,i,pa,old,m,dm,c) = (i1,pa1,m1,c1) ⇒ c1 ⇒ c -/
theorem word_gc_move_loop_ok {α : Type} (k : Nat) (conf : config) (pb : word α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (c1 : Prop) :
    word_gc_move_loop k conf (pb, i, pa, old, m, dm, c) = (i1, pa1, m1, c1) → c1 → c := by
  intro h
  have ho := Aux.M20PartD.loop_ok k conf pb i pa old m dm c
  rw [h] at ho
  exact ho

/- HOL4: s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = Simple ⇒
  gc s =
  if LENGTH s.stack < s.stack_space then NONE
  else
    (let
       unused = TAKE s.stack_space s.stack;
       stack = DROP s.stack_space s.stack;
       (w1,i1,pa1,m1,c1) = word_gc_move conf (s.store⟨Globals⟩,0w,theWord s.store⟨OtherHeap⟩,theWord s.store⟨CurrHeap⟩,s.memory,s.mdomain);
       (stack,i2,pa2,m2,c2) = word_gc_move_roots_bitmaps conf (stack,s.bitmaps,i1,pa1,theWord s.store⟨CurrHeap⟩,m1,s.mdomain);
       (i1,pa1,m1,c2) = word_gc_move_loop (dimword (:α)) conf (theWord s.store⟨OtherHeap⟩,i2,pa2,theWord s.store⟨CurrHeap⟩,m2,s.mdomain,c1 ∧ c2);
       s1 =
         s.store |++
         [(CurrHeap,Word (theWord s.store⟨OtherHeap⟩)); (OtherHeap,Word (theWord s.store⟨CurrHeap⟩)); (NextFree,Word pa1);
          (TriggerGC,Word (theWord s.store⟨OtherHeap⟩ + theWord s.store⟨HeapLength⟩));
          (EndOfHeap,Word (theWord s.store⟨OtherHeap⟩ + theWord s.store⟨HeapLength⟩)); (Globals,w1);
          (GlobReal,glob_real conf (theWord ... .store⟨OtherHeap⟩) w1)]
     in
       if word_gc_fun_assum conf s.store ∧ c2 then SOME (s with <|stack := unused ++ stack; store := s1; regs := FEMPTY; memory := m1|>) else NONE) -/
theorem gc_thm {β γ α : Type} (s : state α γ β) (conf : config) :
    state.gc_fun s = word_gc_fun conf ∧ data_to_word.recordtype.config.seldef.gc_kind conf = Simple →
      gc s =
        if LENGTH (state.stack s) < state.stack_space s then none
        else
          let unused := TAKE (state.stack_space s) (state.stack s);
          let stack := DROP (state.stack_space s) (state.stack s);
          let (w1, (i1, (pa1, (m1, c1)))) :=
            word_gc_move conf
              (FAPPLY (state.store s) Globals, n2w 0, theWord (FAPPLY (state.store s) OtherHeap),
                theWord (FAPPLY (state.store s) CurrHeap), state.memory s, state.mdomain s);
          let (stack, (i2, (pa2, (m2, c2)))) :=
            word_gc_move_roots_bitmaps conf
              (stack, state.bitmaps s, i1, pa1, theWord (FAPPLY (state.store s) CurrHeap), m1, state.mdomain s);
          let (_, (pa1, (m1, c2))) :=
            word_gc_move_loop (dimword α) conf
              (theWord (FAPPLY (state.store s) OtherHeap), i2, pa2, theWord (FAPPLY (state.store s) CurrHeap), m2,
                state.mdomain s, c1 ∧ c2);
          let s1 :=
            FUPDATE_LIST (state.store s)
              [(CurrHeap, Word (theWord (FAPPLY (state.store s) OtherHeap))),
                (OtherHeap, Word (theWord (FAPPLY (state.store s) CurrHeap))), (NextFree, Word pa1),
                (TriggerGC,
                  Word
                    (word_add (theWord (FAPPLY (state.store s) OtherHeap))
                      (theWord (FAPPLY (state.store s) HeapLength)))),
                (EndOfHeap,
                  Word
                    (word_add (theWord (FAPPLY (state.store s) OtherHeap))
                      (theWord (FAPPLY (state.store s) HeapLength)))),
                (Globals, w1), (GlobReal, glob_real conf (theWord (FAPPLY (state.store s) OtherHeap)) w1)];
          if word_gc_fun_assum conf (state.store s) ∧ c2 then
            some { s with regs := FEMPTY, store := s1, stack := APPEND unused stack, memory := m1 }
          else none := by
  rintro ⟨hf,hk⟩
  have bad (a i p old : word α) (m : word α → word_loc α) :
      ¬(word_gc_move_loop (dimword α) conf (a,i,p,old,m,s.mdomain,False)).2.2.2 :=
    word_gc_move_loop_F _ _ _ _ _ _ _ _ _ _ _ _ rfl
  simp only [gc, hf, LENGTH, DROP, APPEND, TAKE]
  split
  · rfl
  simp only [word_gc_move_roots_bitmaps]
  cases he : enc_stack s.bitmaps (s.stack.drop s.stack_space) with
  | none => simp only [and_false, bad, if_false]
  | some wl =>
    dsimp only
    rw [word_gc_fun_thm conf wl s.memory s.mdomain s.store hk]
    dsimp only
    cases hd : dec_stack s.bitmaps _ (s.stack.drop s.stack_space) with
    | none =>
      simp only [and_false, bad, if_false]
      split <;> rename_i heq <;> split at heq <;> cases heq <;>
        first | rfl | simp only [Option.map_none, *] <;> rfl
    | some st =>
      dsimp only
      split <;> rename_i heq <;> split at heq <;> cases heq <;>
        first | rfl | simp only [Option.map_some, *] <;> rfl

/- HOL4: ∀xs ys i1 pa1 m.
    word_gc_move_roots conf (xs ++ ys,i1,pa1,curr,m,dm) =
    (let
       (ws1,i1,pa1,m1,c1) = word_gc_move_roots conf (xs,i1,pa1,curr,m,dm);
       (ws2,i2,pa2,m2,c2) = word_gc_move_roots conf (ys,i1,pa1,curr,m1,dm)
     in
       (ws1 ++ ws2,i2,pa2,m2,c1 ∧ c2)) -/
theorem word_gc_move_roots_APPEND {α : Type} (conf : config) (curr : word α) (dm : word α → Prop) (xs : List (word_loc α)) (ys : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) :
    word_gc_move_roots conf (APPEND xs ys, i1, pa1, curr, m, dm) =
      let (ws1, (i1, (pa1, (m1, c1)))) := word_gc_move_roots conf (xs, i1, pa1, curr, m, dm);
      let (ws2, (i2, (pa2, (m2, c2)))) := word_gc_move_roots conf (ys, i1, pa1, curr, m1, dm);
      (APPEND ws1 ws2, i2, pa2, m2, c1 ∧ c2) := by
  simp only [word_gc_move_roots, APPEND]
  induction xs generalizing i1 pa1 m with
  | nil => simp [word_gc_move_roots.go]
  | cons x xs ih => simp only [List.cons_append, word_gc_move_roots.go, ih, and_assoc]

/- HOL4: ∀xs r0 r1 curr r2 dm ys i2 pa2 m2 c conf.
    word_gc_move_roots conf (xs,r0,r1,curr,r2,dm) = (ys,i2,pa2,m2,c) ⇒ LENGTH ys = LENGTH xs -/
theorem word_gc_move_roots_IMP_LENGTH {α : Type} (xs : List (word_loc α)) (r0 : word α) (r1 : word α) (curr : word α) (r2 : word α → word_loc α) (dm : word α → Prop) (ys : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c : Prop) (conf : config) :
    word_gc_move_roots conf (xs, r0, r1, curr, r2, dm) = (ys, i2, pa2, m2, c) → LENGTH ys = LENGTH xs := by
  intro h
  have hl : (word_gc_move_roots conf (xs, r0, r1, curr, r2, dm)).1.length = xs.length := by
    clear h
    simp only [word_gc_move_roots]
    induction xs generalizing r0 r1 r2 with
    | nil => rfl
    | cons x xs ih => simp only [word_gc_move_roots.go, List.length_cons, ih]
  rw [h] at hl
  exact hl

/- HOL4: ∀stack i1 pa1 m stack2 i2 pa2 m2.
    word_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm) = (stack2,i2,pa2,m2,T) ⇒
    word_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm) =
    case stack of
      [] => (ARB,ARB,ARB,ARB,F)
    | Word 0w::ws => (stack,i1,pa1,m,ws = [])
    | w::ws =>
      case word_gc_move_bitmaps conf (w,ws,bitmaps,i1,pa1,curr,m,dm) of
        NONE => (ARB,ARB,ARB,ARB,F)
      | SOME (new,stack,i2,pa2,m2,c2) =>
        (let (stack,i,pa,m,c3) = word_gc_move_roots_bitmaps conf (stack,bitmaps,i2,pa2,curr,m2,dm) in (w::new ++ stack,i,pa,m,c2 ∧ c3)) -/
theorem word_gc_move_roots_bitmaps_thm {β α : Type} (conf : config) (bitmaps : List (word β)) (curr : word α) (dm : word α → Prop) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) :
    word_gc_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, curr, m, dm) = (stack2, i2, pa2, m2, True) →
      word_gc_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, curr, m, dm) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, m, ws = [])
          else
            match word_gc_move_bitmaps conf (w, ws, bitmaps, i1, pa1, curr, m, dm) with
            | none => (ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (m2, c2) =>
                        let (stack, (i, (pa, (m, c3)))) :=
                          word_gc_move_roots_bitmaps conf (stack, bitmaps, i2, pa2, curr, m2, dm);
                        (APPEND (w :: new) stack, i, pa, m, c2 ∧ c3) := by
  intro h
  cases stack with
  | nil => rfl
  | cons w ws =>
    cases w with
    | Loc a b =>
      simp [word_gc_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel] at h
    | Word w =>
      by_cases hw : w = 0
      · subst w
        cases ws <;> simp only [if_true, if_false, List.cons_ne_nil, and_true, Prod.mk.injEq, eq_iff_iff, false_iff, not_true_eq_false, and_false, word_gc_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel,
          dec_stack, stackSem.dec_stack_fuel, word_gc_move_roots, word_gc_move_roots.go, show (n2w 0 : word α) = 0 by rfl] at h ⊢
      have hw' : w ≠ n2w 0 := hw
      simp only [word_gc_move_roots_bitmaps, Aux.M20PartE.encStep _ _ _ hw,
        word_loc.Word.injEq, hw', if_false, word_gc_move_bitmaps] at h ⊢
      cases hr : stackSem.full_read_bitmap bitmaps (Word w) with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, Option.bind_some, Option.map_some, Aux.M20PartE.bools] at h ⊢
        cases hf : filter_bitmap bs ws with
        | none => simp [hf] at h
        | some p =>
          obtain ⟨ts,rest⟩ := p
          simp only [hf, Option.bind_some] at h ⊢
          cases he : enc_stack bitmaps rest with
          | none => simp [he] at h
          | some us =>
            have hl : LENGTH (word_gc_move_roots conf (ts, i1, pa1, curr, m, dm)).1 = LENGTH ts :=
              word_gc_move_roots_IMP_LENGTH ts i1 pa1 curr m dm _ _ _ _ _ conf rfl
            obtain ⟨hd,hmap,hcat⟩ := Aux.M20PartE.decMap hf hl
            simp only [he, Option.map_some, word_gc_move_roots_APPEND conf curr dm ts us i1 pa1 m,
              Aux.M20PartE.decStep _ _ _ _ hw, hr, Option.bind_some, APPEND, hcat, hmap] at h ⊢
            cases hd' : dec_stack bitmaps _ rest with
            | none => simp [hd'] at h
            | some s => rfl

/- HOL4: word_gc_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,curr,m,dm) = SOME x ∧ LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ⇒
  word_gc_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,curr,m,dm) =
  case DROP (w2n (w − 1w)) bitmaps of
    [] => NONE
  | y::ys =>
    case word_gc_move_bitmap conf (y,stack,i1,pa1,curr,m,dm) of
      NONE => NONE
    | SOME (hd,ws,i2,pa2,m2,c2) =>
      if ¬word_msb y then SOME (hd,ws,i2,pa2,m2,c2)
      else
        case word_gc_move_bitmaps conf (Word (w + 1w),ws,bitmaps,i2,pa2,curr,m2,dm) of
          NONE => NONE
        | SOME (hd3,ws3,i3,pa3,m3,c3) => SOME (hd ++ hd3,ws3,i3,pa3,m3,c2 ∧ c3) -/
theorem word_gc_move_bitmaps_unroll {γ α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (bitmaps : List (word γ)) (i1 : word β) (pa1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) (x : List (word_loc β) × List (word_loc β) × word β × word β × (word β → word_loc β) × Prop) :
    word_gc_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, curr, m, dm) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ good_dimindex α →
      word_gc_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, curr, m, dm) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match word_gc_move_bitmap conf (y, stack, i1, pa1, curr, m, dm) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v11) =>
                  match v11 with
                  | (pa2, v13) =>
                    match v13 with
                    | (m2, c2) =>
                      if ¬word_msb y then some (hd, ws, i2, pa2, m2, c2)
                      else
                        match
                          word_gc_move_bitmaps conf (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, curr, m2, dm) with
                        | none => none
                        | some v =>
                          match v with
                          | (hd3, v2) =>
                            match v2 with
                            | (ws3, v4) =>
                              match v4 with
                              | (i3, v6) =>
                                match v6 with
                                | (pa3, v8) =>
                                  match v8 with
                                  | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, m3, c2 ∧ c3) := by
  rintro ⟨h,hl,_⟩
  have hw : w ≠ 0 := by
    intro hz
    simp [word_gc_move_bitmaps, stackSem.full_read_bitmap, hz] at h
  have hread : stackSem.full_read_bitmap bitmaps (Word w) =
      stackSem.read_bitmap (DROP (w2n (word_sub w (n2w 1))) bitmaps) := by
    rw [stackSem.full_read_bitmap, if_neg hw]
    rfl
  rw [word_gc_move_bitmaps, hread] at h ⊢
  cases hd : DROP (w2n (word_sub w (n2w 1))) bitmaps with
  | nil => rfl
  | cons y ys =>
    rw [Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)]
    by_cases hy : word_msb y
    · have hn : stackSem.full_read_bitmap bitmaps (Word (word_add w (n2w 1))) =
          stackSem.read_bitmap ys := Aux.M20PartE.nextDrop w bitmaps y ys hw hl hd
      simp only [hy, if_true, not_true_eq_false, if_false, word_gc_move_bitmap,
        word_gc_move_bitmaps, hn, get_bits]
      cases ht : stackSem.read_bitmap ys with
      | none =>
        rw [hd, Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)] at h
        simp only [hy, if_true, ht, Option.map_none, reduceCtorEq] at h
      | some bs =>
        simp only [Option.map_some, Aux.M20PartE.bools, Aux.M20PartE.filterCat]
        cases hf : filter_bitmap ((GENLIST (fcp_index y) (bit_length y - 1)).map (fun p => decide p)) stack with
        | none => rfl
        | some p =>
          obtain ⟨ts,rest⟩ := p
          have hl' : LENGTH (word_gc_move_roots conf (ts, i1, pa1, curr, m, dm)).1 = LENGTH ts :=
            word_gc_move_roots_IMP_LENGTH ts i1 pa1 curr m dm _ _ _ _ _ conf rfl
          obtain ⟨hd',hmap,hcat⟩ := Aux.M20PartE.mapCat hf hl'
          simp only [hmap, Option.bind_some]
          cases hu : filter_bitmap bs rest with
          | none => rfl
          | some u =>
            obtain ⟨us,rs'⟩ := u
            simp only [Option.map_some, APPEND, word_gc_move_roots_APPEND conf curr dm ts us i1 pa1 m, hcat]
            generalize map_bitmap bs _ rest = z
            cases z <;> rfl
    · simp only [hy, if_false, not_false_eq_true, if_true, Option.map_some,
        Aux.M20PartE.bools, word_gc_move_bitmap, get_bits]
      generalize filter_bitmap _ stack = q
      cases q with
      | none => rfl
      | some p =>
        obtain ⟨ts,rest⟩ := p
        dsimp only
        generalize map_bitmap _ _ stack = q'
        cases q' <;> rfl

/- HOL4: word_gc_move_bitmap conf (w,stack,i1,pa1,curr,m,dm) =
  if w = 0w then SOME ([],stack,i1,pa1,m,T)
  else if w = 1w then SOME ([],stack,i1,pa1,m,T)
  else
    case stack of
      [] => NONE
    | x::xs =>
      if w && 1w = 0w then
        case word_gc_move_bitmap conf (w ⋙ 1,xs,i1,pa1,curr,m,dm) of NONE => NONE | SOME (new,stack,i1,pa1,m,c) => SOME (x::new,stack,i1,pa1,m,c)
      else
        (let
           (x1,i1,pa1,m1,c1) = word_gc_move conf (x,i1,pa1,curr,m,dm)
         in
           case word_gc_move_bitmap conf (w ⋙ 1,xs,i1,pa1,curr,m1,dm) of NONE => NONE | SOME (new,stack,i1,pa1,m,c) => SOME (x1::new,stack,i1,pa1,m,c1 ∧ c)) -/
theorem word_gc_move_bitmap_unroll {α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (i1 : word β) (pa1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) :
    word_gc_move_bitmap conf (w, stack, i1, pa1, curr, m, dm) =
      if w = n2w 0 then some ([], stack, i1, pa1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match word_gc_move_bitmap conf (word_lsr w 1, xs, i1, pa1, curr, m, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x :: new, stack, i1, pa1, m, c)
            else
              let (x1, (i1, (pa1, (m1, c1)))) := word_gc_move conf (x, i1, pa1, curr, m, dm);
              match word_gc_move_bitmap conf (word_lsr w 1, xs, i1, pa1, curr, m1, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x1 :: new, stack, i1, pa1, m, c1 ∧ c) := by
  have hz : get_bits (n2w 0 : word α) = [] := by
    rw [get_bits, bit_length, if_pos (show (n2w 0 : word α) = 0 by rfl)]
    rfl
  have ho : get_bits (n2w 1 : word α) = [] := by
    rw [get_bits, (bit_length_eq_1 _).mpr rfl]
    rfl
  by_cases h0 : w = n2w 0
  · subst w
    simp [word_gc_move_bitmap, hz, filter_bitmap, map_bitmap, word_gc_move_roots, word_gc_move_roots.go]
  rw [if_neg h0]
  by_cases h1 : w = n2w 1
  · subst w
    simp [word_gc_move_bitmap, ho, filter_bitmap, map_bitmap, word_gc_move_roots, word_gc_move_roots.go]
  rw [if_neg h1]
  have hlen : 1 < bit_length w := by
    have hne := mt (bit_length_eq_1 w).mp h1
    have hp : 0 < bit_length w := by
      rw [bit_length, if_neg (show w ≠ 0 from h0)]
      omega
    omega
  have he : get_bits w = fcp_index w 0 :: get_bits (word_lsr w 1) :=
    Aux.M20PartE.bitStep w hlen (bit_length_LESS_EQ_dimindex w) (bit_length_minus_1 w h0)
  simp only [word_and_one_eq_0_iff]
  cases stack with
  | nil =>
    by_cases hb : fcp_index w 0 <;> simp [word_gc_move_bitmap, he, hb, filter_bitmap]
  | cons a as =>
    by_cases hb : fcp_index w 0 <;>
      simp only [word_gc_move_bitmap, he, List.map_cons, hb, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, if_true, if_false, filter_bitmap]
    all_goals
      cases hf : filter_bitmap (List.map (fun p => decide p) (get_bits (word_lsr w 1))) as with
      | none => rfl
      | some p =>
        obtain ⟨ts,ws⟩ := p
        simp only [Option.map_some, word_gc_move_roots, word_gc_move_roots.go, map_bitmap]
        generalize map_bitmap _ _ as = z
        cases z <;> rfl

/- HOL4: word_gc_move conf (w,i,pa,old,m,dm) = (w1,i1,pa1,m1,T) ∧ shift_length conf < dimindex (:α) ∧
  shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
  (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
  s.memory = m ∧ s.mdomain = dm ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧
  get_var 4 s = SOME (Word i) ∧ get_var 5 s = SOME w ∧ 6 ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck r0 r1 r2 r6.
    evaluate (word_gc_move_code aw conf,s with clock := s.clock + ck) =
    (NONE,
     s with <|memory := m1; regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,w1); (6,r6)]|>) -/
theorem word_gc_move_code_thm {α β γ : Type} (conf : config) (w : word_loc α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (s : state α γ β) (aw : arch_width) :
    word_gc_move conf (w, i, pa, old, m, dm) = (w1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          IN 0 (FDOM (state.regs s)) ∧
                            IN 1 (FDOM (state.regs s)) ∧
                              IN 2 (FDOM (state.regs s)) ∧
                                get_var 3 s = some (Word pa) ∧
                                  get_var 4 s = some (Word i) ∧
                                    get_var 5 s = some w ∧ IN 6 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r6,
        evaluate (word_gc_move_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s) [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, w1), (6, r6)],
              memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,h0,h1,h2,h3,h4,h5,h6,ha⟩
  subst dm
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨r0,r1,r2,r6,he⟩ := Aux.M20PartE.word_gc_moveProof
    (aw := aw) (conf := conf) ⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩
    (memcpy_code_thm_2 aw) s m m1 i pa old i1 pa1 x0 x1 x2 x6 w w1 hs ho h
  rw [Aux.M20PartE.bankInit hm h0 h1 h2 h3 h4 h5 h6] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,r0,r1,r2,r6,hk⟩

/- HOL4: ∀l a s pa1 pa old m1 m i1 i dm conf a1.
    word_gc_move_list conf (a,l,i,pa,old,m,dm) = (a1,i1,pa1,m1,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧
    get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ⇒
    6 ∈ FDOM s.regs ⇒
    get_var 7 s = SOME (Word l) ∧ get_var 8 s = SOME (Word a) ⇒
    ∃ck r0 r1 r2 r5 r6.
      evaluate (word_gc_move_list_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1;
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,Word 0w); (8,Word a1)]|>) -/
theorem word_gc_move_list_code_thm {α β γ : Type} (aw : arch_width) (l : word α) (a : word α) (s : state α γ β) (pa1 : word α) (pa : word α) (old : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (i : word α) (dm : word α → Prop) (conf : config) (a1 : word α) :
    word_gc_move_list conf (a, l, i, pa, old, m, dm) = (a1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          IN 0 (FDOM (state.regs s)) ∧
                            IN 1 (FDOM (state.regs s)) ∧
                              IN 2 (FDOM (state.regs s)) ∧
                                get_var 3 s = some (Word pa) ∧
                                  get_var 4 s = some (Word i) ∧
                                    IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        get_var 7 s = some (Word l) ∧ get_var 8 s = some (Word a) →
          ∃ ck r0 r1 r2 r5 r6,
            evaluate (word_gc_move_list_code aw conf, { s with clock := state.clock s + ck }) =
              (none,
                { s with
                  regs :=
                    FUPDATE_LIST (state.regs s)
                      [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, Word (n2w 0)),
                        (8, Word a1)],
                  memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,h0,h1,h2,h3,h4,h5,ha⟩ h6 ⟨h7,h8⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf old :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (Word l) (Word a) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,he⟩ := Aux.M20PartE.word_gc_moveCopies b h s rfl rfl rfl x
  rw [Aux.M20PartE.fitFrame fit] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,hk⟩

/- HOL4: ∀k pb1 i1 pa1 old1 m1 dm1 c1 i2 pa2 m2 s.
    word_gc_move_loop k conf (pb1,i1,pa1,old1,m1,dm1,c1) = (i2,pa2,m2,T) ∧ shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧
    2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧ (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧
    FLOOKUP s.store CurrHeap = SOME (Word old1) ∧ s.use_store ∧ s.memory = m1 ∧ s.mdomain = dm1 ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM ... .regs ∧ 2 ∈ ... ... ∧
    ... = ... ∧ ... ∧ ... ⇒
    6 ∈ FDOM s.regs ⇒
    7 ∈ FDOM s.regs ⇒
    get_var 8 s = SOME (Word pb1) ∧ c1 ⇒
    ∃ck r0 r1 r2 r5 r6 r7.
      evaluate (word_gc_move_loop_code aw conf,s with clock := s.clock + ck) =
      (NONE,s with <|memory := m2; regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,... ... ); (... ,... ); ... ; ... ]|>) -/
theorem word_gc_move_loop_code_thm {β γ α : Type} (conf : config) (aw : arch_width) (k : Nat) (pb1 : word α) (i1 : word α) (pa1 : word α) (old1 : word α) (m1 : word α → word_loc α) (dm1 : word α → Prop) (c1 : Prop) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (s : state α γ β) :
    word_gc_move_loop k conf (pb1, i1, pa1, old1, m1, dm1, c1) = (i2, pa2, m2, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word old1) ∧
                      state.use_store s = true ∧
                        state.memory s = m1 ∧
                          state.mdomain s = dm1 ∧
                            IN 0 (FDOM (state.regs s)) ∧
                              IN 1 (FDOM (state.regs s)) ∧
                                IN 2 (FDOM (state.regs s)) ∧
                                  get_var 3 s = some (Word pa1) ∧
                                    get_var 4 s = some (Word i1) ∧
                                      IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        IN 7 (FDOM (state.regs s)) →
          get_var 8 s = some (Word pb1) ∧ c1 →
            ∃ ck r0 r1 r2 r5 r6 r7,
              evaluate (word_gc_move_loop_code aw conf, { s with clock := state.clock s + ck }) =
                (none,
                  { s with
                    regs :=
                      FUPDATE_LIST (state.regs s)
                        [(0, r0), (1, r1), (2, r2), (3, Word pa2), (4, Word i2), (5, r5), (6, r6), (7, r7),
                          (8, Word pa2)],
                    memory := m2 }) := by
  rintro ⟨h,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,h0,h1,h2,h3,h4,h5,ha⟩ h6 h7 ⟨h8,_⟩
  subst dm1
  have b : Aux.M20PartE.Base s aw conf old1 :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i1 pa1 m1) x (x7) (Word pb1) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r7,he⟩ := (Aux.M20PartE.word_gc_move_loopRun b h).2 x x7
  rw [Aux.M20PartE.fitFrame fit] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r7,hk⟩

/- HOL4: ∀w stack s i pa curr m dm new stack1 a1 i1 pa1 m1 old.
    word_gc_move_bitmap conf (w,stack,i,pa,curr,m,dm) = SOME (new,stack1,i1,pa1,m1,T) ∧
    shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    good_dimindex (:α) ∧ (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧
    FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧ s.memory = m ∧ s.mdomain = dm ∧ s.use_stack ∧
    0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧
    5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ get_var 7 s = SOME (Word w) ∧
    get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ s.stack = init ++ old ++ stack ∧
    s.stack_space = LENGTH init ∧ dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧
    arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7.
      evaluate (word_gc_move_bitmap_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1;
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new))))]|>) -/
theorem word_gc_move_bitmap_code_thm {α β γ δ : Type} (conf : config) (init : List (word_loc α)) (aw : arch_width) (w : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : δ) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gc_move_bitmap conf (w, stack, i, pa, curr, m, dm) = some (new, stack1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                good_dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                      state.use_store s = true ∧
                        state.memory s = m ∧
                          state.mdomain s = dm ∧
                            state.use_stack s = true ∧
                              IN 0 (FDOM (state.regs s)) ∧
                                IN 1 (FDOM (state.regs s)) ∧
                                  IN 2 (FDOM (state.regs s)) ∧
                                    get_var 3 s = some (Word pa) ∧
                                      get_var 4 s = some (Word i) ∧
                                        IN 5 (FDOM (state.regs s)) ∧
                                          IN 6 (FDOM (state.regs s)) ∧
                                            get_var 7 s = some (Word w) ∧
                                              get_var 8 s = some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                state.stack s = APPEND (APPEND init old) stack ∧
                                                  state.stack_space s = LENGTH init ∧
                                                    dimindex α / 8 * LENGTH (state.stack s) < dimword α ∧
                                                      arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7,
        evaluate (word_gc_move_bitmap_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7),
                    (8, Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new)))))],
              stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,hst,hsp,hroom,ha⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (Word w) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,he⟩ := Aux.M20PartE.bitExec (used := old) fit hst hu hsp hroom
    (Aux.M20PartE.word_gc_moveBits b (word_gc_move_bitmap conf) (word_gc_move_bitmap_unroll conf) h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: word_gc_move_bitmaps conf (w,stack,bitmaps,i,pa,curr,m,dm) = SOME (xs,stack1,i1,pa1,m1,T) ⇒
  LENGTH stack = LENGTH xs + LENGTH stack1 -/
theorem word_gc_move_bitmaps_LENGTH {α β γ : Type} (conf : config) (w : word_loc β) (stack : List (word_loc α)) (bitmaps : List (word γ)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) :
    word_gc_move_bitmaps conf (w, stack, bitmaps, i, pa, curr, m, dm) = some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1 := by
  intro h
  rw [word_gc_move_bitmaps] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hf =>
    dsimp only at h
    split at h <;> try contradiction
    next hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,_⟩ := h
      have h₁ := Aux.M20PartE.filterLen hf
      have h₂ := (Aux.M20PartE.mapLen hm).1
      unfold LENGTH
      omega

/- HOL4: ∀w bitmaps z stack s i pa curr m dm new stack1 a1 i1 pa1 m1 old.
    word_gc_move_bitmaps conf (Word w,stack,bitmaps,i,pa,curr,m,dm) = SOME (new,stack1,i1,pa1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ get_var 0 s = SOME (Word z) ∧ z ≠ 0w ∧
    1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧
    6 ∈ FDOM s.regs ∧ 7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧
    get_var 9 s = SOME (Word (w − 1w)) ∧ s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧
    dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r9.
      evaluate (word_gc_move_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1; clock := s.clock;
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new)))); (9,r9)]|>) -/
theorem word_gc_move_bitmaps_code_thm {α β γ δ : Type} (conf : config) (init : List (word_loc α)) (aw : arch_width) (w : word α) (bitmaps : List (word α)) (z : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : δ) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gc_move_bitmaps conf (Word w, stack, bitmaps, i, pa, curr, m, dm) = some (new, stack1, i1, pa1, m1, True) ∧
        LENGTH bitmaps < dimword α - 1 ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                2 < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    get_var 0 s = some (Word z) ∧
                                      ¬z = n2w 0 ∧
                                        IN 1 (FDOM (state.regs s)) ∧
                                          IN 2 (FDOM (state.regs s)) ∧
                                            get_var 3 s = some (Word pa) ∧
                                              get_var 4 s = some (Word i) ∧
                                                IN 5 (FDOM (state.regs s)) ∧
                                                  IN 6 (FDOM (state.regs s)) ∧
                                                    IN 7 (FDOM (state.regs s)) ∧
                                                      get_var 8 s =
                                                          some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                        get_var 9 s = some (Word (word_sub w (n2w 1))) ∧
                                                          state.stack s = APPEND (APPEND init old) stack ∧
                                                            state.stack_space s = LENGTH init ∧
                                                              dimindex α / 8 * LENGTH (state.stack s) < dimword α ∧
                                                                arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7 r9,
        evaluate (word_gc_move_bitmaps_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7),
                    (8, Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new))))), (9, r9)],
              stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1, clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,hz,h1,h2,h3,h4,h5,h6,h7,h8,h9,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨Word z,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.mapsExec (used := old) (w := w) fit h9 hst hu hsp hroom rfl hz
    (Aux.M20PartE.word_gc_moveMaps b (word_gc_move_bitmap conf) (word_gc_move_bitmap_unroll conf)
      (word_gc_move_bitmaps conf) (word_gc_move_bitmaps_unroll conf)
      (word_gc_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: ∀bitmaps s i pa curr m dm new stack1 a1 i1 pa1 m1 old.
    word_gc_move_roots_bitmaps conf (stack,bitmaps,i,pa,curr,m,dm) = (stack1,i1,pa1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧
    2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧
    7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ get_var 9 s = SOME (HD stack) ∧
    s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧ dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧
    arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r8 r9.
      evaluate (word_gc_move_roots_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ stack1; clock := s.clock;
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7); (8,r8); (9,Word 0w)]|>) -/
theorem word_gc_move_roots_bitmaps_code_thm {α β γ δ ε φ : Type} [Nonempty φ] (conf : config) (stack : List (word_loc α)) (init : List (word_loc α)) (aw : arch_width) (bitmaps : List (word α)) (s : state α γ β) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : δ) (stack1 : List (word_loc α)) (a1 : ε) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gc_move_roots_bitmaps conf (stack, bitmaps, i, pa, curr, m, dm) = (stack1, i1, pa1, m1, True) ∧
        LENGTH bitmaps < dimword α - ((1 : Nat) : Nat) ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                (2 : Nat) < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = (0 : Nat) ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    IN (0 : Nat) (FDOM (state.regs s)) ∧
                                      IN (1 : Nat) (FDOM (state.regs s)) ∧
                                        IN (2 : Nat) (FDOM (state.regs s)) ∧
                                          get_var (3 : Nat) s = some (Word pa) ∧
                                            get_var (4 : Nat) s = some (Word i) ∧
                                              IN (5 : Nat) (FDOM (state.regs s)) ∧
                                                IN (6 : Nat) (FDOM (state.regs s)) ∧
                                                  IN (7 : Nat) (FDOM (state.regs s)) ∧
                                                    get_var (8 : Nat) s =
                                                        some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                      get_var (9 : Nat) s = some (HD stack) ∧
                                                        state.stack s = APPEND (APPEND init old) stack ∧
                                                          state.stack_space s = LENGTH init ∧
                                                            dimindex α / ((8 : Nat) : Nat) * LENGTH (state.stack s) <
                                                                dimword α ∧
                                                              arch_width_bits aw = dimindex α →
      ∃ (ck : Nat),
        ∃ (r0 : word_loc α),
          ∃ (r1 : word_loc α),
            ∃ (r2 : word_loc α),
              ∃ (r5 : word_loc α),
                ∃ (r6 : word_loc α),
                  ∃ (r7 : word_loc α),
                    ∃ (r8 : word_loc α),
                      ∃ (r9 : φ),
                        evaluate (word_gc_move_roots_bitmaps_code aw conf, { s with clock := state.clock s + ck }) =
                          (none,
                            { s with
                              regs :=
                                FUPDATE_LIST (state.regs s)
                                  [((0 : Nat), r0), ((1 : Nat), r1), ((2 : Nat), r2), ((3 : Nat), Word pa1),
                                    ((4 : Nat), Word i1), ((5 : Nat), r5), ((6 : Nat), r6), ((7 : Nat), r7),
                                    ((8 : Nat), r8), ((9 : Nat), Word (n2w (0 : Nat)))],
                              stack := APPEND (APPEND init old) stack1, memory := m1, clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.rootExec (used := old) fit h9 hst hu hsp hroom
    (Aux.M20PartE.word_gc_moveRoots b (word_gc_move_bitmap conf) (word_gc_move_bitmap_unroll conf)
      (word_gc_move_bitmaps conf) (word_gc_move_bitmaps_unroll conf)
      (word_gc_move_roots_bitmaps conf) (word_gc_move_roots_bitmaps_thm conf)
      (word_gc_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound (by intros; rfl) h)
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,ARB,hk⟩

/- HOL4: alloc w s = (r,t) ∧ r ≠ SOME Error ∧ s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = Simple ∧
  LENGTH s.bitmaps < dimword (:α) − 1 ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP l 0 = SOME ret ∧
  FLOOKUP l 1 = SOME (Word w) ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck l2.
    evaluate
      (word_gc_code aw conf,
       s with
       <|use_store := T; use_stack := T; use_alloc := F; clock := s.clock + ck; regs := l; gc_fun := anything;
         [HOL4 proof text removed]
    (r,
     t with
     <|use_store := T; use_stack := T; use_alloc := F; code := fromAList (compile aw c (toAList s.code)); regs := l2;
       gc_fun := anything|>) ∧ (r ≠ NONE ⇒ r = SOME (Halt (Word 1w))) ∧ t.regs ⊑ l2 ∧
    (r = NONE ⇒ FLOOKUP l2 0 = SOME ret) -/
theorem alloc_correct_lemma_Simple {α β γ : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (conf : config) (l : fmap Nat (word_loc α)) (ret : word_loc α) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (c : config) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun conf ∧
            data_to_word.recordtype.config.seldef.gc_kind conf = Simple ∧
              LENGTH (state.bitmaps s) < dimword α - 1 ∧
                LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                  FLOOKUP l 0 = some ret ∧ FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (word_gc_code aw conf,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          (¬r = none → r = some (result.Halt (Word (n2w 1)))) ∧
            SUBMAP (state.regs t) l2 ∧ (r = none → FLOOKUP l2 0 = some ret) := by
  refine Aux.M20PartE.allocation w s r t conf l ret aw anything c
    (memcpy_code_thm_2 aw) select_lower_lemma (word_gc_move_roots_bitmaps conf)
    ?_ (fun u => gc_thm u conf)
  intro u old i pa i' pa' m m' stk dst b hbound h
  exact Aux.M20PartE.word_gc_moveRoots b (word_gc_move_bitmap conf) (word_gc_move_bitmap_unroll conf)
      (word_gc_move_bitmaps conf) (word_gc_move_bitmaps_unroll conf)
      (word_gc_move_roots_bitmaps conf) (word_gc_move_roots_bitmaps_thm conf)
      (word_gc_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound (by intros; rfl) h

/- HOL4: conf.gc_kind = Generational gen_sizes ⇒
  word_gc_fun conf (roots,m,dm,s) =
  if ¬word_gc_fun_assum conf s then NONE
  else if word_gen_gc_can_do_partial gen_sizes s then
    (λ(roots1,i1,pa1,m1,c2).
       if
         c2 ∧ theWord s⟨AllocSize⟩ ≤₊ -1w * pa1 + theWord s⟨EndOfHeap⟩ ∧
         theWord s⟨AllocSize⟩ ≤₊ new_trig (theWord s⟨EndOfHeap⟩ − pa1) (theWord s⟨AllocSize⟩) gen_sizes
       then
         SOME
           (TL roots1,m1,
            s |++
            [(CurrHeap,Word (theWord s⟨CurrHeap⟩)); (OtherHeap,Word (theWord s⟨OtherHeap⟩)); (NextFree,Word pa1); (GenStart,Word (pa1 + ... * ... ));
             (TriggerGC,Word (... + ... )); (Globals,... ... ); (... ,... ); ... ; ... ])
       else NONE)
      ((λ(roots,i,pa,m,c1).
          (λ(b1,m,c2). (roots,i,b1,m,c1 ∧ c2))
            (memcpy ((pa + -1w * theWord s⟨OtherHeap⟩) ⋙ shift (dimindex (:α))) (theWord s⟨OtherHeap⟩) (theWord s⟨CurrHeap⟩ + theWord s⟨GenStart⟩) m dm))
         ((λ(roots,i,pa,m,c1).
             (λ(i,pa,m,c2).
                (λ(i,pa,m,c3). (roots,i,pa,m,c2 ∧ c3))
                  (word_gen_gc_partial_move_data conf (dimword (:α)) (theWord s⟨OtherHeap⟩,i,pa,theWord s⟨CurrHeap⟩,m,dm,... ,... )))
               (word_gen_gc_partial_move_ref_list (dimword (:α)) conf (theWord s⟨EndOfHeap⟩,i,pa,theWord s⟨CurrHeap⟩,m,dm,c1,... s⟨GenStart⟩,... ,... )))
            (word_gen_gc_partial_move_roots conf
               (s⟨Globals⟩::roots,theWord s⟨GenStart⟩ ⋙ shift (dimindex (:α)),theWord s⟨OtherHeap⟩,theWord s⟨CurrHeap⟩,m,dm,theWord s⟨GenStart⟩,
                -1w * theWord ... ⟨... ⟩ + theWord s⟨EndOfHeap⟩))))
  else
    (let
       new_end = theWord s⟨OtherHeap⟩ + theWord s⟨HeapLength⟩;
       len = theWord s⟨HeapLength⟩ ⋙ shift (dimindex (:α));
       (w1,i1,pa1,ib',pb',m1,c1) = word_gen_gc_move conf (s⟨Globals⟩,0w,theWord s⟨OtherHeap⟩,len,new_end,theWord s⟨CurrHeap⟩,m,dm);
       (ws2,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots conf (roots,i1,pa1,ib',pb',theWord s⟨CurrHeap⟩,m1,dm);
       (i3,pa3,ib3,pb3,m3,c3) = word_gen_gc_move_loop conf (w2n len) (theWord s⟨OtherHeap⟩,i2,pa2,ib2,pb2,new_end,theWord s⟨CurrHeap⟩,m2,dm);
       a = theWord s⟨AllocSize⟩;
       s1 =
         s |++
         [(CurrHeap,Word (theWord s⟨OtherHeap⟩)); (OtherHeap,Word (theWord s⟨CurrHeap⟩)); (NextFree,Word pa3); (GenStart,Word (pa3 − theWord s⟨OtherHeap⟩));
          (TriggerGC,Word (pa3 + new_trig (pb3 − pa3) a gen_sizes)); (EndOfHeap,Word pb3); (Globals,w1); (GlobReal,glob_real conf (theWord ... ⟨... ⟩) w1);
          (Temp 0w,Word 0w); (Temp 1w,Word 0w); (... 2w,... 0w); (... ,... ); ... ; ... ]
     in
       if word_gc_fun_assum conf s ∧ c1 ∧ c2 ∧ c3 then SOME (ws2,m3,s1) else NONE) -/
theorem word_gc_fun_thm_2 {α : Type} (conf : config) (gen_sizes : List Nat) (roots : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) :
    data_to_word.recordtype.config.seldef.gc_kind conf = Generational gen_sizes →
      word_gc_fun conf (roots, m, dm, s) =
        if ¬word_gc_fun_assum conf s then none
        else
          if word_gen_gc_can_do_partial gen_sizes s then
            let (roots1, (_, (pa1, (m1, c2)))) :=
              let (roots, (i, (pa, (m, c1)))) :=
                let (roots, (i, (pa, (m, c1)))) :=
                  word_gen_gc_partial_move_roots conf
                    (FAPPLY s Globals :: roots, word_lsr (theWord (FAPPLY s GenStart)) (word_shift (dimindex α)),
                      theWord (FAPPLY s OtherHeap), theWord (FAPPLY s CurrHeap), m, dm, theWord (FAPPLY s GenStart),
                      word_add (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY s CurrHeap)))
                        (theWord (FAPPLY s EndOfHeap)));
                let (i, (pa, (m, c2))) :=
                  word_gen_gc_partial_move_ref_list (dimword α) conf
                    (theWord (FAPPLY s EndOfHeap), i, pa, theWord (FAPPLY s CurrHeap), m, dm, c1,
                      theWord (FAPPLY s GenStart),
                      word_add (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY s CurrHeap)))
                        (theWord (FAPPLY s EndOfHeap)),
                      word_add (theWord (FAPPLY s CurrHeap)) (theWord (FAPPLY s HeapLength)));
                let (i, (pa, (m, c3))) :=
                  word_gen_gc_partial_move_data conf (dimword α)
                    (theWord (FAPPLY s OtherHeap), i, pa, theWord (FAPPLY s CurrHeap), m, dm, theWord (FAPPLY s GenStart),
                      word_add (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY s CurrHeap)))
                        (theWord (FAPPLY s EndOfHeap)));
                (roots, i, pa, m, c2 ∧ c3);
              let (b1, (m, c2)) :=
                memcpy
                  (word_lsr (word_add pa (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY s OtherHeap))))
                    (word_shift (dimindex α)))
                  (theWord (FAPPLY s OtherHeap)) (word_add (theWord (FAPPLY s CurrHeap)) (theWord (FAPPLY s GenStart))) m
                  dm;
              (roots, i, b1, m, c1 ∧ c2);
            if
                c2 ∧
                  word_ls (theWord (FAPPLY s AllocSize))
                      (word_add (word_mul (word_2comp (n2w 1)) pa1) (theWord (FAPPLY s EndOfHeap))) ∧
                    word_ls (theWord (FAPPLY s AllocSize))
                      (new_trig (word_sub (theWord (FAPPLY s EndOfHeap)) pa1) (theWord (FAPPLY s AllocSize))
                        gen_sizes) then
              some
                (TL roots1, m1,
                  FUPDATE_LIST s
                    [(CurrHeap, Word (theWord (FAPPLY s CurrHeap))), (OtherHeap, Word (theWord (FAPPLY s OtherHeap))),
                      (NextFree, Word pa1),
                      (GenStart, Word (word_add pa1 (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY s CurrHeap))))),
                      (TriggerGC,
                        Word
                          (word_add pa1
                            (new_trig (word_sub (theWord (FAPPLY s EndOfHeap)) pa1) (theWord (FAPPLY s AllocSize))
                              gen_sizes))),
                      (Globals, HD roots1), (GlobReal, glob_real conf (theWord (FAPPLY s CurrHeap)) (HD roots1)),
                      (Temp (n2w 0), Word (n2w 0)), (Temp (n2w 1), Word (n2w 0))])
            else none
          else
            let new_end := word_add (theWord (FAPPLY s OtherHeap)) (theWord (FAPPLY s HeapLength));
            let len := word_lsr (theWord (FAPPLY s HeapLength)) (word_shift (dimindex α));
            let (w1, (i1, (pa1, (ib', (pb', (m1, c1)))))) :=
              word_gen_gc_move conf
                (FAPPLY s Globals, n2w 0, theWord (FAPPLY s OtherHeap), len, new_end, theWord (FAPPLY s CurrHeap), m, dm);
            let (ws2, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) :=
              word_gen_gc_move_roots conf (roots, i1, pa1, ib', pb', theWord (FAPPLY s CurrHeap), m1, dm);
            let (_, (pa3, (_, (pb3, (m3, c3))))) :=
              word_gen_gc_move_loop conf (w2n len)
                (theWord (FAPPLY s OtherHeap), i2, pa2, ib2, pb2, new_end, theWord (FAPPLY s CurrHeap), m2, dm);
            let a := theWord (FAPPLY s AllocSize);
            let s1 :=
              FUPDATE_LIST s
                [(CurrHeap, Word (theWord (FAPPLY s OtherHeap))), (OtherHeap, Word (theWord (FAPPLY s CurrHeap))),
                  (NextFree, Word pa3), (GenStart, Word (word_sub pa3 (theWord (FAPPLY s OtherHeap)))),
                  (TriggerGC, Word (word_add pa3 (new_trig (word_sub pb3 pa3) a gen_sizes))), (EndOfHeap, Word pb3),
                  (Globals, w1), (GlobReal, glob_real conf (theWord (FAPPLY s OtherHeap)) w1),
                  (Temp (n2w 0), Word (n2w 0)), (Temp (n2w 1), Word (n2w 0)), (Temp (n2w 2), Word (n2w 0)),
                  (Temp (n2w 3), Word (n2w 0)), (Temp (n2w 4), Word (n2w 0)), (Temp (n2w 5), Word (n2w 0)),
                  (Temp (n2w 6), Word (n2w 0))];
            if word_gc_fun_assum conf s ∧ c1 ∧ c2 ∧ c3 then some (ws2, m3, s1) else none := by
  intro h
  change conf.gc_kind = data_to_word.gc_kind.Generational gen_sizes at h
  by_cases ha : word_gc_fun_assum conf s
  · by_cases hp : word_gen_gc_can_do_partial gen_sizes s
    · simp only [word_gc_fun, h, ha, hp, not_true_eq_false, if_false, if_true,
        word_gcFunctions.word_gen_gc_partial_full, word_gcFunctions.word_gen_gc_partial,
        Aux.M20PartE.minusOne, Aux.M20PartE.minusRight, Aux.M20PartE.addSub]
      rfl
    · simp only [word_gc_fun, h, ha, hp, not_true_eq_false, if_false,
        word_gcFunctions.word_gen_gc, word_gen_gc_move_roots, word_gen_gc_move_roots.go,
        true_and, and_assoc]
      rfl
  · simp only [word_gc_fun, h, if_pos ha]

/- HOL4: ∀k rs re pb pa old m i gs dm conf c i1 pa1 m1. word_gen_gc_partial_move_ref_list k conf (pb,i,pa,old,m,dm,c,gs,rs,re) = (i1,pa1,m1,T) ⇒ c -/
theorem word_gen_gc_partial_move_ref_list_ok {α : Type} (k : Nat) (rs : word α) (re : word α) (pb : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (i : word α) (gs : word α) (dm : word α → Prop) (conf : config) (c : Prop) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) :
    word_gen_gc_partial_move_ref_list k conf (pb, i, pa, old, m, dm, c, gs, rs, re) = (i1, pa1, m1, True) → c := by
  induction k generalizing pb i pa m c with
  | zero =>
    rw [Aux.M20PartE.refZero]
    split <;> simp <;> grind
  | succ k ih =>
    rw [Aux.M20PartE.refStep]
    split
    · simp
    · intro h
      exact (ih _ _ _ _ _ h).1.1

/- HOL4: s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = Generational gen_sizes ⇒
  gc s =
  if LENGTH s.stack < s.stack_space then NONE
  else if ¬word_gc_fun_assum conf s.store then NONE
  else if word_gen_gc_can_do_partial gen_sizes s.store then
    (let
       unused = TAKE s.stack_space s.stack;
       stack = DROP s.stack_space s.stack;
       gs = theWord s.store⟨GenStart⟩;
       other = theWord s.store⟨OtherHeap⟩;
       curr = theWord s.store⟨CurrHeap⟩;
       endh = theWord s.store⟨EndOfHeap⟩;
       (w1,i1,pa1,m1,c1) = word_gen_gc_partial_move conf (s.store⟨Globals⟩,gs ⋙ shift (dimindex (:α)),other,curr,s.memory,s.mdomain,gs,endh − curr);
       (ws2,i1,pa1,m1,c2) = word_gen_gc_partial_move_roots_bitmaps conf (stack,s.bitmaps,i1,pa1,curr,m1,s.mdomain,gs,endh − curr);
       (i1,pa1,m1,c3) =
         word_gen_gc_partial_move_ref_list (dimword (:α)) conf (endh,i1,pa1,curr,m1,s.mdomain,c1 ∧ c2,gs,endh − curr,curr + theWord ... .store⟨HeapLength⟩);
       (i1,pa1,m1,c4) = word_gen_gc_partial_move_data conf (dimword (:α)) (other,i1,pa1,curr,m1,s.mdomain,gs,endh − curr);
       (b1,m1,c5) = memcpy ((pa1 − other) ⋙ shift (dimindex (:α))) other (curr + gs) m1 s.mdomain;
       s1 =
         s.store |++
         [(CurrHeap,Word curr); (OtherHeap,Word other); (NextFree,Word b1); (GenStart,Word (b1 − curr));
          (TriggerGC,Word (b1 + new_trig (... s.store⟨EndOfHeap⟩ − b1) (theWord ... .store⟨AllocSize⟩) gen_sizes)); (Globals,w1);
          (GlobReal,glob_real conf (theWord ... .store⟨CurrHeap⟩) w1); (Temp 0w,Word 0w); (Temp 1w,Word 0w)];
       c6 =
         (theWord s.store⟨AllocSize⟩ ≤₊ theWord s.store⟨EndOfHeap⟩ − b1 ∧
          theWord s.store⟨AllocSize⟩ ≤₊ new_trig (theWord s.store⟨EndOfHeap⟩ − b1) (theWord s.store⟨AllocSize⟩) gen_sizes)
     in
       if word_gc_fun_assum conf s.store ∧ c3 ∧ c4 ∧ c5 ∧ c6 then SOME (s with <|stack := unused ++ ws2; store := s1; regs := FEMPTY; memory := m1|>) else NONE)
  else
    (let
       unused = TAKE s.stack_space s.stack;
       stack = DROP s.stack_space s.stack;
       new_end = theWord s.store⟨OtherHeap⟩ + theWord s.store⟨HeapLength⟩;
       len = theWord s.store⟨HeapLength⟩ ⋙ shift (dimindex (:α));
       (w1,i1,pa1,ib',pb',m1,c1) =
         word_gen_gc_move conf (s.store⟨Globals⟩,0w,theWord s.store⟨OtherHeap⟩,len,new_end,theWord s.store⟨CurrHeap⟩,s.memory,s.mdomain);
       (ws2,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots_bitmaps conf (stack,s.bitmaps,i1,pa1,ib',pb',theWord s.store⟨CurrHeap⟩,m1,s.mdomain);
       (i3,pa3,ib3,pb3,m3,c3) = word_gen_gc_move_loop conf (w2n len) (theWord s.store⟨OtherHeap⟩,i2,pa2,ib2,pb2,new_end,theWord s.store⟨CurrHeap⟩,m2,s.mdomain);
       s1 =
         s.store |++
         [(CurrHeap,Word (theWord s.store⟨OtherHeap⟩)); (OtherHeap,Word (theWord s.store⟨CurrHeap⟩)); (NextFree,Word pa3);
          (GenStart,Word (pa3 + -1w * theWord s.store⟨OtherHeap⟩)); (TriggerGC,Word (pa3 + new_trig (pb3 − pa3) (theWord ... .store⟨AllocSize⟩) gen_sizes));
          (EndOfHeap,Word pb3); (Globals,w1); (GlobReal,glob_real conf (theWord ... ⟨... ⟩) w1); (Temp 0w,Word 0w); (Temp 1w,Word 0w); (... 2w,... 0w);
          (... ,... ); ... ; ... ]
     in
       if word_gc_fun_assum conf s.store ∧ c1 ∧ c2 ∧ c3 then SOME (s with <|stack := unused ++ ws2; store := s1; regs := FEMPTY; memory := m3|>) else NONE) -/
theorem gc_thm_2 {β γ α : Type} (s : state α γ β) (conf : config) (gen_sizes : List Nat) :
    state.gc_fun s = word_gc_fun conf ∧ data_to_word.recordtype.config.seldef.gc_kind conf = Generational gen_sizes →
      gc s =
        if LENGTH (state.stack s) < state.stack_space s then none
        else
          if ¬word_gc_fun_assum conf (state.store s) then none
          else
            if word_gen_gc_can_do_partial gen_sizes (state.store s) then
              let unused := TAKE (state.stack_space s) (state.stack s);
              let stack := DROP (state.stack_space s) (state.stack s);
              let gs := theWord (FAPPLY (state.store s) GenStart);
              let other := theWord (FAPPLY (state.store s) OtherHeap);
              let curr := theWord (FAPPLY (state.store s) CurrHeap);
              let endh := theWord (FAPPLY (state.store s) EndOfHeap);
              let (w1, (i1, (pa1, (m1, c1)))) :=
                word_gen_gc_partial_move conf
                  (FAPPLY (state.store s) Globals, word_lsr gs (word_shift (dimindex α)), other, curr, state.memory s,
                    state.mdomain s, gs, word_sub endh curr);
              let (ws2, (i1, (pa1, (m1, c2)))) :=
                word_gen_gc_partial_move_roots_bitmaps conf
                  (stack, state.bitmaps s, i1, pa1, curr, m1, state.mdomain s, gs, word_sub endh curr);
              let (i1, (pa1, (m1, c3))) :=
                word_gen_gc_partial_move_ref_list (dimword α) conf
                  (endh, i1, pa1, curr, m1, state.mdomain s, c1 ∧ c2, gs, word_sub endh curr,
                    word_add curr (theWord (FAPPLY (state.store s) HeapLength)));
              let (_, (pa1, (m1, c4))) :=
                word_gen_gc_partial_move_data conf (dimword α)
                  (other, i1, pa1, curr, m1, state.mdomain s, gs, word_sub endh curr);
              let (b1, (m1, c5)) :=
                memcpy (word_lsr (word_sub pa1 other) (word_shift (dimindex α))) other (word_add curr gs) m1
                  (state.mdomain s);
              let s1 :=
                FUPDATE_LIST (state.store s)
                  [(CurrHeap, Word curr), (OtherHeap, Word other), (NextFree, Word b1),
                    (GenStart, Word (word_sub b1 curr)),
                    (TriggerGC,
                      Word
                        (word_add b1
                          (new_trig (word_sub (theWord (FAPPLY (state.store s) EndOfHeap)) b1)
                            (theWord (FAPPLY (state.store s) AllocSize)) gen_sizes))),
                    (Globals, w1), (GlobReal, glob_real conf (theWord (FAPPLY (state.store s) CurrHeap)) w1),
                    (Temp (n2w 0), Word (n2w 0)), (Temp (n2w 1), Word (n2w 0))];
              let c6 :=
                word_ls (theWord (FAPPLY (state.store s) AllocSize))
                    (word_sub (theWord (FAPPLY (state.store s) EndOfHeap)) b1) ∧
                  word_ls (theWord (FAPPLY (state.store s) AllocSize))
                    (new_trig (word_sub (theWord (FAPPLY (state.store s) EndOfHeap)) b1)
                      (theWord (FAPPLY (state.store s) AllocSize)) gen_sizes);
              if word_gc_fun_assum conf (state.store s) ∧ c3 ∧ c4 ∧ c5 ∧ c6 then
                some { s with regs := FEMPTY, store := s1, stack := APPEND unused ws2, memory := m1 }
              else none
            else
              let unused := TAKE (state.stack_space s) (state.stack s);
              let stack := DROP (state.stack_space s) (state.stack s);
              let new_end :=
                word_add (theWord (FAPPLY (state.store s) OtherHeap)) (theWord (FAPPLY (state.store s) HeapLength));
              let len := word_lsr (theWord (FAPPLY (state.store s) HeapLength)) (word_shift (dimindex α));
              let (w1, (i1, (pa1, (ib', (pb', (m1, c1)))))) :=
                word_gen_gc_move conf
                  (FAPPLY (state.store s) Globals, n2w 0, theWord (FAPPLY (state.store s) OtherHeap), len, new_end,
                    theWord (FAPPLY (state.store s) CurrHeap), state.memory s, state.mdomain s);
              let (ws2, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) :=
                word_gen_gc_move_roots_bitmaps conf
                  (stack, state.bitmaps s, i1, pa1, ib', pb', theWord (FAPPLY (state.store s) CurrHeap), m1,
                    state.mdomain s);
              let (_, (pa3, (_, (pb3, (m3, c3))))) :=
                word_gen_gc_move_loop conf (w2n len)
                  (theWord (FAPPLY (state.store s) OtherHeap), i2, pa2, ib2, pb2, new_end,
                    theWord (FAPPLY (state.store s) CurrHeap), m2, state.mdomain s);
              let s1 :=
                FUPDATE_LIST (state.store s)
                  [(CurrHeap, Word (theWord (FAPPLY (state.store s) OtherHeap))),
                    (OtherHeap, Word (theWord (FAPPLY (state.store s) CurrHeap))), (NextFree, Word pa3),
                    (GenStart,
                      Word (word_add pa3 (word_mul (word_2comp (n2w 1)) (theWord (FAPPLY (state.store s) OtherHeap))))),
                    (TriggerGC,
                      Word
                        (word_add pa3
                          (new_trig (word_sub pb3 pa3) (theWord (FAPPLY (state.store s) AllocSize)) gen_sizes))),
                    (EndOfHeap, Word pb3), (Globals, w1),
                    (GlobReal, glob_real conf (theWord (FAPPLY (state.store s) OtherHeap)) w1),
                    (Temp (n2w 0), Word (n2w 0)), (Temp (n2w 1), Word (n2w 0)), (Temp (n2w 2), Word (n2w 0)),
                    (Temp (n2w 3), Word (n2w 0)), (Temp (n2w 4), Word (n2w 0)), (Temp (n2w 5), Word (n2w 0)),
                    (Temp (n2w 6), Word (n2w 0))];
              if word_gc_fun_assum conf (state.store s) ∧ c1 ∧ c2 ∧ c3 then
                some { s with regs := FEMPTY, store := s1, stack := APPEND unused ws2, memory := m3 }
              else none := by
  rintro ⟨hf,hk⟩
  have bad (a i p old : word α) (m : word α → word_loc α) (gs rs re : word α) :
      ¬(word_gen_gc_partial_move_ref_list (dimword α) conf
        (a,i,p,old,m,s.mdomain,False,gs,rs,re)).2.2.2 := by
    generalize he : word_gen_gc_partial_move_ref_list _ _ _ = z
    obtain ⟨i',p',m',c⟩ := z
    intro hc
    have ht : c = True := eq_true hc
    subst c
    exact word_gen_gc_partial_move_ref_list_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he
  simp only [gc, hf, LENGTH, DROP, APPEND, TAKE]
  split
  · rfl
  by_cases ha : word_gc_fun_assum conf s.store
  · by_cases hp : word_gen_gc_can_do_partial gen_sizes s.store
    · simp only [ha, hp, not_true_eq_false, if_false, if_true, true_and,
        word_gen_gc_partial_move_roots_bitmaps, word_sub]
      cases he : enc_stack s.bitmaps (s.stack.drop s.stack_space) with
      | none => simp only [and_false, bad, false_and, if_false]
      | some wl =>
        dsimp only
        rw [word_gc_fun_thm_2 conf gen_sizes wl s.memory s.mdomain s.store hk]
        simp only [ha, hp, not_true_eq_false, if_false, if_true, true_and, Aux.M20PartE.minusOne,
          Aux.M20PartE.minusRight, word_gen_gc_partial_move_roots, word_gen_gc_partial_move_roots.go,
          and_assoc, word_sub, TL, HD]
        cases hd : dec_stack s.bitmaps _ (s.stack.drop s.stack_space) with
        | none =>
          simp only [and_false, bad, false_and, if_false]
          split <;> rename_i heq <;> split at heq <;> cases heq <;>
            first | rfl | simp only [Option.map_none, *] <;> rfl
        | some st =>
          dsimp only
          split <;> rename_i heq <;> split at heq <;> cases heq <;>
            first | rfl | simp only [Option.map_some, *] <;> rfl
    · simp only [ha, hp, not_true_eq_false, if_false, true_and,
        word_gen_gc_move_roots_bitmaps, Aux.M20PartE.minusRight]
      cases he : enc_stack s.bitmaps (s.stack.drop s.stack_space) with
      | none => simp only [and_false, false_and, if_false]
      | some wl =>
        dsimp only
        rw [word_gc_fun_thm_2 conf gen_sizes wl s.memory s.mdomain s.store hk]
        simp only [ha, hp, not_true_eq_false, if_false, true_and, word_sub]
        cases hd : dec_stack s.bitmaps _ (s.stack.drop s.stack_space) with
        | none =>
          simp only [and_false, false_and, if_false]
          split <;> rename_i heq <;> split at heq <;> cases heq <;>
            first | rfl | simp only [Option.map_none, *] <;> rfl
        | some st =>
          dsimp only
          split <;> rename_i heq <;> split at heq <;> cases heq <;>
            first | rfl | simp only [Option.map_some, *] <;> rfl
  · simp only [if_pos ha]
    cases he : enc_stack s.bitmaps (s.stack.drop s.stack_space) with
    | none => rfl
    | some wl =>
      dsimp only
      rw [word_gc_fun_thm_2 conf gen_sizes wl s.memory s.mdomain s.store hk, if_pos ha]

/- HOL4: ∀xs ys i1 pa1 ib1 pb1 m.
    word_gen_gc_move_roots conf (xs ++ ys,i1,pa1,ib1,pb1,curr,m,dm) =
    (let
       (ws1,i1,pa1,ib1,pb1,m1,c1) = word_gen_gc_move_roots conf (xs,i1,pa1,ib1,pb1,curr,m,dm);
       (ws2,i2,pa2,ib2,pb2,m2,c2) = word_gen_gc_move_roots conf (ys,i1,pa1,ib1,pb1,curr,m1,dm)
     in
       (ws1 ++ ws2,i2,pa2,ib2,pb2,m2,c1 ∧ c2)) -/
theorem word_gen_gc_move_roots_APPEND {α : Type} (conf : config) (curr : word α) (dm : word α → Prop) (xs : List (word_loc α)) (ys : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m : word α → word_loc α) :
    word_gen_gc_move_roots conf (APPEND xs ys, i1, pa1, ib1, pb1, curr, m, dm) =
      let (ws1, (i1, (pa1, (ib1, (pb1, (m1, c1)))))) := word_gen_gc_move_roots conf (xs, i1, pa1, ib1, pb1, curr, m, dm);
      let (ws2, (i2, (pa2, (ib2, (pb2, (m2, c2)))))) := word_gen_gc_move_roots conf (ys, i1, pa1, ib1, pb1, curr, m1, dm);
      (APPEND ws1 ws2, i2, pa2, ib2, pb2, m2, c1 ∧ c2) := by
  simp only [word_gen_gc_move_roots, APPEND]
  induction xs generalizing i1 pa1 ib1 pb1 m with
  | nil => simp [word_gen_gc_move_roots.go]
  | cons x xs ih => simp only [List.cons_append, word_gen_gc_move_roots.go, ih, and_assoc]

/- HOL4: ∀xs ys i1 pa1 ib1 pb1 m.
    word_gen_gc_partial_move_roots conf (xs ++ ys,i1,pa1,curr,m,dm,gs,rs) =
    (let
       (ws1,i1,pa1,m1,c1) = word_gen_gc_partial_move_roots conf (xs,i1,pa1,curr,m,dm,gs,rs);
       (ws2,i2,pa2,m2,c2) = word_gen_gc_partial_move_roots conf (ys,i1,pa1,curr,m1,dm,gs,rs)
     in
       (ws1 ++ ws2,i2,pa2,m2,c1 ∧ c2)) -/
theorem word_gen_gc_partial_move_roots_APPEND {γ β α : Type} (conf : config) (curr : word α) (dm : word α → Prop) (gs : word α) (rs : word α) (xs : List (word_loc α)) (ys : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : β) (pb1 : γ) (m : word α → word_loc α) :
    word_gen_gc_partial_move_roots conf (APPEND xs ys, i1, pa1, curr, m, dm, gs, rs) =
      let (ws1, (i1, (pa1, (m1, c1)))) := word_gen_gc_partial_move_roots conf (xs, i1, pa1, curr, m, dm, gs, rs);
      let (ws2, (i2, (pa2, (m2, c2)))) := word_gen_gc_partial_move_roots conf (ys, i1, pa1, curr, m1, dm, gs, rs);
      (APPEND ws1 ws2, i2, pa2, m2, c1 ∧ c2) := by
  simp only [word_gen_gc_partial_move_roots, APPEND]
  induction xs generalizing i1 pa1 m with
  | nil => simp [word_gen_gc_partial_move_roots.go]
  | cons x xs ih => simp only [List.cons_append, word_gen_gc_partial_move_roots.go, ih, and_assoc]

/- HOL4: ∀xs r0 r1 r3 r4 curr r2 dm ys i2 pa2 m2 c conf ib2 pb2.
    word_gen_gc_move_roots conf (xs,r0,r1,r3,r4,curr,r2,dm) = (ys,i2,pa2,ib2,pb2,m2,c) ⇒ LENGTH ys = LENGTH xs -/
theorem word_gen_gc_move_roots_IMP_LENGTH {α : Type} (xs : List (word_loc α)) (r0 : word α) (r1 : word α) (r3 : word α) (r4 : word α) (curr : word α) (r2 : word α → word_loc α) (dm : word α → Prop) (ys : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c : Prop) (conf : config) (ib2 : word α) (pb2 : word α) :
    word_gen_gc_move_roots conf (xs, r0, r1, r3, r4, curr, r2, dm) = (ys, i2, pa2, ib2, pb2, m2, c) →
      LENGTH ys = LENGTH xs := by
  intro h
  have hl : (word_gen_gc_move_roots conf (xs, r0, r1, r3, r4, curr, r2, dm)).1.length = xs.length := by
    clear h
    simp only [word_gen_gc_move_roots]
    induction xs generalizing r0 r1 r3 r4 r2 with
    | nil => rfl
    | cons x xs ih => simp only [word_gen_gc_move_roots.go, List.length_cons, ih]
  rw [h] at hl
  exact hl

/- HOL4: ∀xs r0 r1 r3 r4 curr r2 dm ys i2 pa2 m2 c conf.
    word_gen_gc_partial_move_roots conf (xs,r0,r1,curr,r2,dm,r3,r4) = (ys,i2,pa2,m2,c) ⇒ LENGTH ys = LENGTH xs -/
theorem word_gen_gc_partial_move_roots_IMP_LENGTH {α : Type} (xs : List (word_loc α)) (r0 : word α) (r1 : word α) (r3 : word α) (r4 : word α) (curr : word α) (r2 : word α → word_loc α) (dm : word α → Prop) (ys : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (c : Prop) (conf : config) :
    word_gen_gc_partial_move_roots conf (xs, r0, r1, curr, r2, dm, r3, r4) = (ys, i2, pa2, m2, c) → LENGTH ys = LENGTH xs := by
  intro h
  have hl : (word_gen_gc_partial_move_roots conf (xs, r0, r1, curr, r2, dm, r3, r4)).1.length = xs.length := by
    clear h
    simp only [word_gen_gc_partial_move_roots]
    induction xs generalizing r0 r1 r2 with
    | nil => rfl
    | cons x xs ih => simp only [word_gen_gc_partial_move_roots.go, List.length_cons, ih]
  rw [h] at hl
  exact hl

/- HOL4: ∀stack i1 pa1 m stack2 i2 pa2 m2.
    word_gen_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) = (stack2,i2,pa2,ib2,pb2,m2,T) ⇒
    word_gen_gc_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) =
    case stack of
      [] => (ARB,ARB,ARB,ARB,ARB,ARB,F)
    | Word 0w::ws => (stack,i1,pa1,ib1,pb1,m,ws = [])
    | w::ws =>
      case word_gen_gc_move_bitmaps conf (w,ws,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) of
        NONE => (ARB,ARB,ARB,ARB,ARB,ARB,F)
      | SOME (new,stack,i2,pa2,ib2,pb2,m2,c2) =>
        (let
           (stack,i,pa,ib1,pb1,m,c3) = word_gen_gc_move_roots_bitmaps conf (stack,bitmaps,i2,pa2,ib2,pb2,curr,m2,dm)
         in
           (w::new ++ stack,i,pa,ib1,pb1,m,c2 ∧ c3)) -/
theorem word_gen_gc_move_roots_bitmaps_thm {β α : Type} (conf : config) (bitmaps : List (word β)) (ib1 : word α) (pb1 : word α) (curr : word α) (dm : word α → Prop) (ib2 : word α) (pb2 : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) :
    word_gen_gc_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        (stack2, i2, pa2, ib2, pb2, m2, True) →
      word_gen_gc_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, ib1, pb1, m, ws = [])
          else
            match word_gen_gc_move_bitmaps conf (w, ws, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) with
            | none => (ARB, ARB, ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (ib2, v10) =>
                        match v10 with
                        | (pb2, v12) =>
                          match v12 with
                          | (m2, c2) =>
                            let (stack, (i, (pa, (ib1, (pb1, (m, c3)))))) :=
                              word_gen_gc_move_roots_bitmaps conf (stack, bitmaps, i2, pa2, ib2, pb2, curr, m2, dm);
                            (APPEND (w :: new) stack, i, pa, ib1, pb1, m, c2 ∧ c3) := by
  intro h
  cases stack with
  | nil => rfl
  | cons w ws =>
    cases w with
    | Loc a b =>
      simp [word_gen_gc_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel] at h
    | Word w =>
      by_cases hw : w = 0
      · subst w
        cases ws <;> simp only [if_true, if_false, List.cons_ne_nil, and_true, Prod.mk.injEq, eq_iff_iff, false_iff, not_true_eq_false, and_false, word_gen_gc_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel,
          dec_stack, stackSem.dec_stack_fuel, word_gen_gc_move_roots, word_gen_gc_move_roots.go, show (n2w 0 : word α) = 0 by rfl] at h ⊢
      have hw' : w ≠ n2w 0 := hw
      simp only [word_gen_gc_move_roots_bitmaps, Aux.M20PartE.encStep _ _ _ hw,
        word_loc.Word.injEq, hw', if_false, word_gen_gc_move_bitmaps] at h ⊢
      cases hr : stackSem.full_read_bitmap bitmaps (Word w) with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, Option.bind_some, Option.map_some, Aux.M20PartE.bools] at h ⊢
        cases hf : filter_bitmap bs ws with
        | none => simp [hf] at h
        | some p =>
          obtain ⟨ts,rest⟩ := p
          simp only [hf, Option.bind_some] at h ⊢
          cases he : enc_stack bitmaps rest with
          | none => simp [he] at h
          | some us =>
            have hl : LENGTH (word_gen_gc_move_roots conf (ts, i1, pa1, ib1, pb1, curr, m, dm)).1 = LENGTH ts :=
              word_gen_gc_move_roots_IMP_LENGTH ts i1 pa1 ib1 pb1 curr m dm _ _ _ _ _ conf _ _ rfl
            obtain ⟨hd,hmap,hcat⟩ := Aux.M20PartE.decMap hf hl
            simp only [he, Option.map_some, word_gen_gc_move_roots_APPEND conf curr dm ts us i1 pa1 ib1 pb1 m,
              Aux.M20PartE.decStep _ _ _ _ hw, hr, Option.bind_some, APPEND, hcat, hmap] at h ⊢
            cases hd' : dec_stack bitmaps _ rest with
            | none => simp [hd'] at h
            | some s => rfl

/- HOL4: ∀stack i1 pa1 m stack2 i2 pa2 m2.
    word_gen_gc_partial_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) = (stack2,i2,pa2,m2,T) ⇒
    word_gen_gc_partial_move_roots_bitmaps conf (stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) =
    case stack of
      [] => (ARB,ARB,ARB,ARB,F)
    | Word 0w::ws => (stack,i1,pa1,m,ws = [])
    | w::ws =>
      case word_gen_gc_partial_move_bitmaps conf (w,ws,bitmaps,i1,pa1,curr,m,dm,gs,rs) of
        NONE => (ARB,ARB,ARB,ARB,F)
      | SOME (new,stack,i2,pa2,m2,c2) =>
        (let (stack,i,pa,m,c3) = word_gen_gc_partial_move_roots_bitmaps conf (stack,bitmaps,i2,pa2,curr,m2,dm,gs,rs) in (w::new ++ stack,i,pa,m,c2 ∧ c3)) -/
theorem word_gen_gc_partial_move_roots_bitmaps_thm {β α : Type} (conf : config) (bitmaps : List (word β)) (curr : word α) (dm : word α → Prop) (gs : word α) (rs : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) :
    word_gen_gc_partial_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        (stack2, i2, pa2, m2, True) →
      word_gen_gc_partial_move_roots_bitmaps conf (stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, m, ws = [])
          else
            match word_gen_gc_partial_move_bitmaps conf (w, ws, bitmaps, i1, pa1, curr, m, dm, gs, rs) with
            | none => (ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (m2, c2) =>
                        let (stack, (i, (pa, (m, c3)))) :=
                          word_gen_gc_partial_move_roots_bitmaps conf (stack, bitmaps, i2, pa2, curr, m2, dm, gs, rs);
                        (APPEND (w :: new) stack, i, pa, m, c2 ∧ c3) := by
  intro h
  cases stack with
  | nil => rfl
  | cons w ws =>
    cases w with
    | Loc a b =>
      simp [word_gen_gc_partial_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel] at h
    | Word w =>
      by_cases hw : w = 0
      · subst w
        cases ws <;> simp only [if_true, if_false, List.cons_ne_nil, and_true, Prod.mk.injEq, eq_iff_iff, false_iff, not_true_eq_false, and_false, word_gen_gc_partial_move_roots_bitmaps, enc_stack, stackSem.enc_stack_fuel,
          dec_stack, stackSem.dec_stack_fuel, word_gen_gc_partial_move_roots, word_gen_gc_partial_move_roots.go, show (n2w 0 : word α) = 0 by rfl] at h ⊢
      have hw' : w ≠ n2w 0 := hw
      simp only [word_gen_gc_partial_move_roots_bitmaps, Aux.M20PartE.encStep _ _ _ hw,
        word_loc.Word.injEq, hw', if_false, word_gen_gc_partial_move_bitmaps] at h ⊢
      cases hr : stackSem.full_read_bitmap bitmaps (Word w) with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, Option.bind_some, Option.map_some, Aux.M20PartE.bools] at h ⊢
        cases hf : filter_bitmap bs ws with
        | none => simp [hf] at h
        | some p =>
          obtain ⟨ts,rest⟩ := p
          simp only [hf, Option.bind_some] at h ⊢
          cases he : enc_stack bitmaps rest with
          | none => simp [he] at h
          | some us =>
            have hl : LENGTH (word_gen_gc_partial_move_roots conf (ts, i1, pa1, curr, m, dm, gs, rs)).1 = LENGTH ts :=
              word_gen_gc_partial_move_roots_IMP_LENGTH ts i1 pa1 gs rs curr m dm _ _ _ _ _ conf rfl
            obtain ⟨hd,hmap,hcat⟩ := Aux.M20PartE.decMap hf hl
            simp only [he, Option.map_some, word_gen_gc_partial_move_roots_APPEND conf curr dm gs rs ts us i1 pa1 gs rs m,
              Aux.M20PartE.decStep _ _ _ _ hw, hr, Option.bind_some, APPEND, hcat, hmap] at h ⊢
            cases hd' : dec_stack bitmaps _ rest with
            | none => simp [hd'] at h
            | some s => rfl

/- HOL4: word_gen_gc_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) = SOME x ∧ LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ⇒
  word_gen_gc_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,ib1,pb1,curr,m,dm) =
  case DROP (w2n (w − 1w)) bitmaps of
    [] => NONE
  | y::ys =>
    case word_gen_gc_move_bitmap conf (y,stack,i1,pa1,ib1,pb1,curr,m,dm) of
      NONE => NONE
    | SOME (hd,ws,i2,pa2,ib2,pb2,m2,c2) =>
      if ¬word_msb y then SOME (hd,ws,i2,pa2,ib2,pb2,m2,c2)
      else
        case word_gen_gc_move_bitmaps conf (Word (w + 1w),ws,bitmaps,i2,pa2,ib2,pb2,curr,m2,dm) of
          NONE => NONE
        | SOME (hd3,ws3,i3,pa3,ib3,pb3,m3,c3) => SOME (hd ++ hd3,ws3,i3,pa3,ib3,pb3,m3,c2 ∧ c3) -/
theorem word_gen_gc_move_bitmaps_unroll {γ α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (bitmaps : List (word γ)) (i1 : word β) (pa1 : word β) (ib1 : word β) (pb1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) (x : List (word_loc β) × List (word_loc β) × word β × word β × word β × word β × (word β → word_loc β) × Prop) :
    word_gen_gc_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ good_dimindex α →
      word_gen_gc_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match word_gen_gc_move_bitmap conf (y, stack, i1, pa1, ib1, pb1, curr, m, dm) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v13) =>
                  match v13 with
                  | (pa2, v15) =>
                    match v15 with
                    | (ib2, v17) =>
                      match v17 with
                      | (pb2, v19) =>
                        match v19 with
                        | (m2, c2) =>
                          if ¬word_msb y then some (hd, ws, i2, pa2, ib2, pb2, m2, c2)
                          else
                            match
                              word_gen_gc_move_bitmaps conf
                                (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, ib2, pb2, curr, m2, dm) with
                            | none => none
                            | some v =>
                              match v with
                              | (hd3, v2) =>
                                match v2 with
                                | (ws3, v4) =>
                                  match v4 with
                                  | (i3, v6) =>
                                    match v6 with
                                    | (pa3, v8) =>
                                      match v8 with
                                      | (ib3, v10) =>
                                        match v10 with
                                        | (pb3, v12) =>
                                          match v12 with
                                          | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, ib3, pb3, m3, c2 ∧ c3) := by
  rintro ⟨h,hl,_⟩
  have hw : w ≠ 0 := by
    intro hz
    simp [word_gen_gc_move_bitmaps, stackSem.full_read_bitmap, hz] at h
  have hread : stackSem.full_read_bitmap bitmaps (Word w) =
      stackSem.read_bitmap (DROP (w2n (word_sub w (n2w 1))) bitmaps) := by
    rw [stackSem.full_read_bitmap, if_neg hw]
    rfl
  rw [word_gen_gc_move_bitmaps, hread] at h ⊢
  cases hd : DROP (w2n (word_sub w (n2w 1))) bitmaps with
  | nil => rfl
  | cons y ys =>
    rw [Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)]
    by_cases hy : word_msb y
    · have hn : stackSem.full_read_bitmap bitmaps (Word (word_add w (n2w 1))) =
          stackSem.read_bitmap ys := Aux.M20PartE.nextDrop w bitmaps y ys hw hl hd
      simp only [hy, if_true, not_true_eq_false, if_false, word_gen_gc_move_bitmap,
        word_gen_gc_move_bitmaps, hn, get_bits]
      cases ht : stackSem.read_bitmap ys with
      | none =>
        rw [hd, Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)] at h
        simp only [hy, if_true, ht, Option.map_none, reduceCtorEq] at h
      | some bs =>
        simp only [Option.map_some, Aux.M20PartE.bools, Aux.M20PartE.filterCat]
        cases hf : filter_bitmap ((GENLIST (fcp_index y) (bit_length y - 1)).map (fun p => decide p)) stack with
        | none => rfl
        | some p =>
          obtain ⟨ts,rest⟩ := p
          have hl' : LENGTH (word_gen_gc_move_roots conf (ts, i1, pa1, ib1, pb1, curr, m, dm)).1 = LENGTH ts :=
            word_gen_gc_move_roots_IMP_LENGTH ts i1 pa1 ib1 pb1 curr m dm _ _ _ _ _ conf _ _ rfl
          obtain ⟨hd',hmap,hcat⟩ := Aux.M20PartE.mapCat hf hl'
          simp only [hmap, Option.bind_some]
          cases hu : filter_bitmap bs rest with
          | none => rfl
          | some u =>
            obtain ⟨us,rs'⟩ := u
            simp only [Option.map_some, APPEND, word_gen_gc_move_roots_APPEND conf curr dm ts us i1 pa1 ib1 pb1 m, hcat]
            generalize map_bitmap bs _ rest = z
            cases z <;> rfl
    · simp only [hy, if_false, not_false_eq_true, if_true, Option.map_some,
        Aux.M20PartE.bools, word_gen_gc_move_bitmap, get_bits]
      generalize filter_bitmap _ stack = q
      cases q with
      | none => rfl
      | some p =>
        obtain ⟨ts,rest⟩ := p
        dsimp only
        generalize map_bitmap _ _ stack = q'
        cases q' <;> rfl

/- HOL4: word_gen_gc_partial_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) = SOME x ∧ LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ⇒
  word_gen_gc_partial_move_bitmaps conf (Word w,stack,bitmaps,i1,pa1,curr,m,dm,gs,rs) =
  case DROP (w2n (w − 1w)) bitmaps of
    [] => NONE
  | y::ys =>
    case word_gen_gc_partial_move_bitmap conf (y,stack,i1,pa1,curr,m,dm,gs,rs) of
      NONE => NONE
    | SOME (hd,ws,i2,pa2,m2,c2) =>
      if ¬word_msb y then SOME (hd,ws,i2,pa2,m2,c2)
      else
        case word_gen_gc_partial_move_bitmaps conf (Word (w + 1w),ws,bitmaps,i2,pa2,curr,m2,dm,gs,rs) of
          NONE => NONE
        | SOME (hd3,ws3,i3,pa3,m3,c3) => SOME (hd ++ hd3,ws3,i3,pa3,m3,c2 ∧ c3) -/
theorem word_gen_gc_partial_move_bitmaps_unroll {γ α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (bitmaps : List (word γ)) (i1 : word β) (pa1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) (gs : word β) (rs : word β) (x : List (word_loc β) × List (word_loc β) × word β × word β × (word β → word_loc β) × Prop) :
    word_gen_gc_partial_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ good_dimindex α →
      word_gen_gc_partial_move_bitmaps conf (Word w, stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match word_gen_gc_partial_move_bitmap conf (y, stack, i1, pa1, curr, m, dm, gs, rs) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v11) =>
                  match v11 with
                  | (pa2, v13) =>
                    match v13 with
                    | (m2, c2) =>
                      if ¬word_msb y then some (hd, ws, i2, pa2, m2, c2)
                      else
                        match
                          word_gen_gc_partial_move_bitmaps conf
                            (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, curr, m2, dm, gs, rs) with
                        | none => none
                        | some v =>
                          match v with
                          | (hd3, v2) =>
                            match v2 with
                            | (ws3, v4) =>
                              match v4 with
                              | (i3, v6) =>
                                match v6 with
                                | (pa3, v8) =>
                                  match v8 with
                                  | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, m3, c2 ∧ c3) := by
  rintro ⟨h,hl,_⟩
  have hw : w ≠ 0 := by
    intro hz
    simp [word_gen_gc_partial_move_bitmaps, stackSem.full_read_bitmap, hz] at h
  have hread : stackSem.full_read_bitmap bitmaps (Word w) =
      stackSem.read_bitmap (DROP (w2n (word_sub w (n2w 1))) bitmaps) := by
    rw [stackSem.full_read_bitmap, if_neg hw]
    rfl
  rw [word_gen_gc_partial_move_bitmaps, hread] at h ⊢
  cases hd : DROP (w2n (word_sub w (n2w 1))) bitmaps with
  | nil => rfl
  | cons y ys =>
    rw [Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)]
    by_cases hy : word_msb y
    · have hn : stackSem.full_read_bitmap bitmaps (Word (word_add w (n2w 1))) =
          stackSem.read_bitmap ys := Aux.M20PartE.nextDrop w bitmaps y ys hw hl hd
      simp only [hy, if_true, not_true_eq_false, if_false, word_gen_gc_partial_move_bitmap,
        word_gen_gc_partial_move_bitmaps, hn, get_bits]
      cases ht : stackSem.read_bitmap ys with
      | none =>
        rw [hd, Aux.M20PartE.readStep y ys (word_msb_IMP_bit_length y)] at h
        simp only [hy, if_true, ht, Option.map_none, reduceCtorEq] at h
      | some bs =>
        simp only [Option.map_some, Aux.M20PartE.bools, Aux.M20PartE.filterCat]
        cases hf : filter_bitmap ((GENLIST (fcp_index y) (bit_length y - 1)).map (fun p => decide p)) stack with
        | none => rfl
        | some p =>
          obtain ⟨ts,rest⟩ := p
          have hl' : LENGTH (word_gen_gc_partial_move_roots conf (ts, i1, pa1, curr, m, dm, gs, rs)).1 = LENGTH ts :=
            word_gen_gc_partial_move_roots_IMP_LENGTH ts i1 pa1 gs rs curr m dm _ _ _ _ _ conf rfl
          obtain ⟨hd',hmap,hcat⟩ := Aux.M20PartE.mapCat hf hl'
          simp only [hmap, Option.bind_some]
          cases hu : filter_bitmap bs rest with
          | none => rfl
          | some u =>
            obtain ⟨us,rs'⟩ := u
            simp only [Option.map_some, APPEND, word_gen_gc_partial_move_roots_APPEND conf curr dm gs rs ts us i1 pa1 gs rs m, hcat]
            generalize map_bitmap bs _ rest = z
            cases z <;> rfl
    · simp only [hy, if_false, not_false_eq_true, if_true, Option.map_some,
        Aux.M20PartE.bools, word_gen_gc_partial_move_bitmap, get_bits]
      generalize filter_bitmap _ stack = q
      cases q with
      | none => rfl
      | some p =>
        obtain ⟨ts,rest⟩ := p
        dsimp only
        generalize map_bitmap _ _ stack = q'
        cases q' <;> rfl

/- HOL4: word_gen_gc_move_bitmap conf (w,stack,i1,pa1,ib1,pb1,curr,m,dm) =
  if w = 0w then SOME ([],stack,i1,pa1,ib1,pb1,m,T)
  else if w = 1w then SOME ([],stack,i1,pa1,ib1,pb1,m,T)
  else
    case stack of
      [] => NONE
    | x::xs =>
      if w && 1w = 0w then
        case word_gen_gc_move_bitmap conf (w ⋙ 1,xs,i1,pa1,ib1,pb1,curr,m,dm) of
          NONE => NONE
        | SOME (new,stack,i1,pa1,ib1,pb1,m,c) => SOME (x::new,stack,i1,pa1,ib1,pb1,m,c)
      else
        (let
           (x1,i1,pa1,ib1,pb1,m1,c1) = word_gen_gc_move conf (x,i1,pa1,ib1,pb1,curr,m,dm)
         in
           case word_gen_gc_move_bitmap conf (w ⋙ 1,xs,i1,pa1,ib1,pb1,curr,m1,dm) of
             NONE => NONE
           | SOME (new,stack,i1,pa1,ib1,pb1,m,c) => SOME (x1::new,stack,i1,pa1,ib1,pb1,m,c1 ∧ c)) -/
theorem word_gen_gc_move_bitmap_unroll {α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (i1 : word β) (pa1 : word β) (ib1 : word β) (pb1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) :
    word_gen_gc_move_bitmap conf (w, stack, i1, pa1, ib1, pb1, curr, m, dm) =
      if w = n2w 0 then some ([], stack, i1, pa1, ib1, pb1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, ib1, pb1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match word_gen_gc_move_bitmap conf (word_lsr w 1, xs, i1, pa1, ib1, pb1, curr, m, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (ib1, v10) =>
                          match v10 with
                          | (pb1, v12) =>
                            match v12 with
                            | (m, c) => some (x :: new, stack, i1, pa1, ib1, pb1, m, c)
            else
              let (x1, (i1, (pa1, (ib1, (pb1, (m1, c1)))))) := word_gen_gc_move conf (x, i1, pa1, ib1, pb1, curr, m, dm);
              match word_gen_gc_move_bitmap conf (word_lsr w 1, xs, i1, pa1, ib1, pb1, curr, m1, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (ib1, v10) =>
                          match v10 with
                          | (pb1, v12) =>
                            match v12 with
                            | (m, c) => some (x1 :: new, stack, i1, pa1, ib1, pb1, m, c1 ∧ c) := by
  have hz : get_bits (n2w 0 : word α) = [] := by
    rw [get_bits, bit_length, if_pos (show (n2w 0 : word α) = 0 by rfl)]
    rfl
  have ho : get_bits (n2w 1 : word α) = [] := by
    rw [get_bits, (bit_length_eq_1 _).mpr rfl]
    rfl
  by_cases h0 : w = n2w 0
  · subst w
    simp [word_gen_gc_move_bitmap, hz, filter_bitmap, map_bitmap, word_gen_gc_move_roots, word_gen_gc_move_roots.go]
  rw [if_neg h0]
  by_cases h1 : w = n2w 1
  · subst w
    simp [word_gen_gc_move_bitmap, ho, filter_bitmap, map_bitmap, word_gen_gc_move_roots, word_gen_gc_move_roots.go]
  rw [if_neg h1]
  have hlen : 1 < bit_length w := by
    have hne := mt (bit_length_eq_1 w).mp h1
    have hp : 0 < bit_length w := by
      rw [bit_length, if_neg (show w ≠ 0 from h0)]
      omega
    omega
  have he : get_bits w = fcp_index w 0 :: get_bits (word_lsr w 1) :=
    Aux.M20PartE.bitStep w hlen (bit_length_LESS_EQ_dimindex w) (bit_length_minus_1 w h0)
  simp only [word_and_one_eq_0_iff]
  cases stack with
  | nil =>
    by_cases hb : fcp_index w 0 <;> simp [word_gen_gc_move_bitmap, he, hb, filter_bitmap]
  | cons a as =>
    by_cases hb : fcp_index w 0 <;>
      simp only [word_gen_gc_move_bitmap, he, List.map_cons, hb, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, if_true, if_false, filter_bitmap]
    all_goals
      cases hf : filter_bitmap (List.map (fun p => decide p) (get_bits (word_lsr w 1))) as with
      | none => rfl
      | some p =>
        obtain ⟨ts,ws⟩ := p
        simp only [Option.map_some, word_gen_gc_move_roots, word_gen_gc_move_roots.go, map_bitmap]
        generalize map_bitmap _ _ as = z
        cases z <;> rfl

/- HOL4: word_gen_gc_partial_move_bitmap conf (w,stack,i1,pa1,curr,m,dm,gs,rs) =
  if w = 0w then SOME ([],stack,i1,pa1,m,T)
  else if w = 1w then SOME ([],stack,i1,pa1,m,T)
  else
    case stack of
      [] => NONE
    | x::xs =>
      if w && 1w = 0w then
        case word_gen_gc_partial_move_bitmap conf (w ⋙ 1,xs,i1,pa1,curr,m,dm,gs,rs) of
          NONE => NONE
        | SOME (new,stack,i1,pa1,m,c) => SOME (x::new,stack,i1,pa1,m,c)
      else
        (let
           (x1,i1,pa1,m1,c1) = word_gen_gc_partial_move conf (x,i1,pa1,curr,m,dm,gs,rs)
         in
           case word_gen_gc_partial_move_bitmap conf (w ⋙ 1,xs,i1,pa1,curr,m1,dm,gs,rs) of
             NONE => NONE
           | SOME (new,stack,i1,pa1,m,c) => SOME (x1::new,stack,i1,pa1,m,c1 ∧ c)) -/
theorem word_gen_gc_partial_move_bitmap_unroll {α β : Type} (conf : config) (w : word α) (stack : List (word_loc β)) (i1 : word β) (pa1 : word β) (curr : word β) (m : word β → word_loc β) (dm : word β → Prop) (gs : word β) (rs : word β) :
    word_gen_gc_partial_move_bitmap conf (w, stack, i1, pa1, curr, m, dm, gs, rs) =
      if w = n2w 0 then some ([], stack, i1, pa1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match word_gen_gc_partial_move_bitmap conf (word_lsr w 1, xs, i1, pa1, curr, m, dm, gs, rs) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x :: new, stack, i1, pa1, m, c)
            else
              let (x1, (i1, (pa1, (m1, c1)))) := word_gen_gc_partial_move conf (x, i1, pa1, curr, m, dm, gs, rs);
              match word_gen_gc_partial_move_bitmap conf (word_lsr w 1, xs, i1, pa1, curr, m1, dm, gs, rs) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x1 :: new, stack, i1, pa1, m, c1 ∧ c) := by
  have hz : get_bits (n2w 0 : word α) = [] := by
    rw [get_bits, bit_length, if_pos (show (n2w 0 : word α) = 0 by rfl)]
    rfl
  have ho : get_bits (n2w 1 : word α) = [] := by
    rw [get_bits, (bit_length_eq_1 _).mpr rfl]
    rfl
  by_cases h0 : w = n2w 0
  · subst w
    simp [word_gen_gc_partial_move_bitmap, hz, filter_bitmap, map_bitmap, word_gen_gc_partial_move_roots, word_gen_gc_partial_move_roots.go]
  rw [if_neg h0]
  by_cases h1 : w = n2w 1
  · subst w
    simp [word_gen_gc_partial_move_bitmap, ho, filter_bitmap, map_bitmap, word_gen_gc_partial_move_roots, word_gen_gc_partial_move_roots.go]
  rw [if_neg h1]
  have hlen : 1 < bit_length w := by
    have hne := mt (bit_length_eq_1 w).mp h1
    have hp : 0 < bit_length w := by
      rw [bit_length, if_neg (show w ≠ 0 from h0)]
      omega
    omega
  have he : get_bits w = fcp_index w 0 :: get_bits (word_lsr w 1) :=
    Aux.M20PartE.bitStep w hlen (bit_length_LESS_EQ_dimindex w) (bit_length_minus_1 w h0)
  simp only [word_and_one_eq_0_iff]
  cases stack with
  | nil =>
    by_cases hb : fcp_index w 0 <;> simp [word_gen_gc_partial_move_bitmap, he, hb, filter_bitmap]
  | cons a as =>
    by_cases hb : fcp_index w 0 <;>
      simp only [word_gen_gc_partial_move_bitmap, he, List.map_cons, hb, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, if_true, if_false, filter_bitmap]
    all_goals
      cases hf : filter_bitmap (List.map (fun p => decide p) (get_bits (word_lsr w 1))) as with
      | none => rfl
      | some p =>
        obtain ⟨ts,ws⟩ := p
        simp only [Option.map_some, word_gen_gc_partial_move_roots, word_gen_gc_partial_move_roots.go, map_bitmap]
        generalize map_bitmap _ _ as = z
        cases z <;> rfl

/- HOL4: word_gen_gc_move conf (w,i,pa,ib,pb,old,m,dm) = (w1,i1,pa1,ib1,pb1,m1,T) ∧ shift_length conf < dimindex (:α) ∧
  shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
  (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
  s.memory = m ∧ s.mdomain = dm ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧
  get_var 4 s = SOME (Word i) ∧ get_var 5 s = SOME w ∧ Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM s.store ∧
  FLOOKUP s.store (Temp 2w) = SOME (Word pb) ∧ FLOOKUP s.store (Temp 3w) = SOME (Word ib) ∧ 1 ∈ FDOM s.regs ∧
  2 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck r0 r1 r2 r6 t0 t1.
    evaluate (word_gen_gc_move_code aw conf,s with clock := s.clock + ck) =
    (NONE,
     s with
     <|memory := m1; store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1)];
       regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,w1); (6,r6)]|>) -/
theorem word_gen_gc_move_code_thm {α β γ : Type} (conf : config) (w : word_loc α) (i : word α) (pa : word α) (ib : word α) (pb : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (s : state α γ β) (aw : arch_width) :
    word_gen_gc_move conf (w, i, pa, ib, pb, old, m, dm) = (w1, i1, pa1, ib1, pb1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          IN 0 (FDOM (state.regs s)) ∧
                            IN 1 (FDOM (state.regs s)) ∧
                              IN 2 (FDOM (state.regs s)) ∧
                                get_var 3 s = some (Word pa) ∧
                                  get_var 4 s = some (Word i) ∧
                                    get_var 5 s = some w ∧
                                      IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                                        IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                          FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb) ∧
                                            FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib) ∧
                                              IN 1 (FDOM (state.regs s)) ∧
                                                IN 2 (FDOM (state.regs s)) ∧
                                                  IN 6 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r6 t0 t1,
        evaluate (word_gen_gc_move_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s) [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, w1), (6, r6)],
              store :=
                FUPDATE_LIST (state.store s)
                  [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb1), (Temp (n2w 3), Word ib1)],
              memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,h0,h1,h2,h3,h4,h5,ht0,ht1,ht2,ht3,_,_,h6,ha⟩
  subst dm
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨t0,ht0⟩ := Aux.M20PartE.domVal ht0
  obtain ⟨t1,ht1⟩ := Aux.M20PartE.domVal ht1
  obtain ⟨r0,r1,r2,r6,z0,z1,he⟩ := Aux.M20PartE.word_gen_gc_moveProof
    (aw := aw) (conf := conf) ⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩
    (memcpy_code_thm_2 aw) s m m1 i pa ib pb old i1 pa1 ib1 pb1 x0 x1 x2 x6 w w1 hs ho t0 t1 ht0 ht1 ht2 ht3 h
  rw [Aux.M20PartE.bankInit hm h0 h1 h2 h3 h4 h5 h6] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,r0,r1,r2,r6,z0,z1,hk⟩

/- HOL4: word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs) = (w1,i1,pa1,m1,T) ∧ shift_length conf < dimindex (:α) ∧
  shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
  (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
  s.memory = m ∧ s.mdomain = dm ∧ good_dimindex (:α) ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧
  get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ get_var 5 s = SOME w ∧
  FLOOKUP s.store (Temp 0w) = SOME (Word gs) ∧ FLOOKUP s.store (Temp 1w) = SOME (Word rs) ∧ 1 ∈ FDOM s.regs ∧
  2 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck r0 r1 r2 r6.
    evaluate (word_gen_gc_partial_move_code aw conf,s with clock := s.clock + ck) =
    (NONE,
     s with <|memory := m1; regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,w1); (6,r6)]|>) -/
theorem word_gen_gc_partial_move_code_thm {α β γ : Type} (conf : config) (w : word_loc α) (i : word α) (pa : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (w1 : word_loc α) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (s : state α γ β) (aw : arch_width) :
    word_gen_gc_partial_move conf (w, i, pa, old, m, dm, gs, rs) = (w1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          good_dimindex α ∧
                            IN 0 (FDOM (state.regs s)) ∧
                              IN 1 (FDOM (state.regs s)) ∧
                                IN 2 (FDOM (state.regs s)) ∧
                                  get_var 3 s = some (Word pa) ∧
                                    get_var 4 s = some (Word i) ∧
                                      get_var 5 s = some w ∧
                                        FLOOKUP (state.store s) (Temp (n2w 0)) = some (Word gs) ∧
                                          FLOOKUP (state.store s) (Temp (n2w 1)) = some (Word rs) ∧
                                            IN 1 (FDOM (state.regs s)) ∧
                                              IN 2 (FDOM (state.regs s)) ∧
                                                IN 6 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r6,
        evaluate (word_gen_gc_partial_move_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s) [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, w1), (6, r6)],
              memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,_,h0,h1,h2,h3,h4,h5,hg,hr,_,_,h6,ha⟩
  subst dm
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨r0,r1,r2,r6,he⟩ := Aux.M20PartE.word_gen_gc_partial_moveProof
    (aw := aw) (conf := conf) ⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩
    (memcpy_code_thm_2 aw) s m m1 i pa old gs rs i1 pa1 x0 x1 x2 x6 w w1 hs ho hg hr h
  rw [Aux.M20PartE.bankInit hm h0 h1 h2 h3 h4 h5 h6] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,r0,r1,r2,r6,hk⟩

/- HOL4: ∀w stack s i pa ib pb curr m dm new stack1 a1 i1 pa1 ib1 pb1 m1 old.
    word_gen_gc_move_bitmap conf (w,stack,i,pa,ib,pb,curr,m,dm) = SOME (new,stack1,i1,pa1,ib1,pb1,m1,T) ∧
    shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    good_dimindex (:α) ∧ (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧
    FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧ s.memory = m ∧ s.mdomain = dm ∧ s.use_stack ∧
    0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧
    5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ get_var 7 s = SOME (Word w) ∧
    get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM s.store ∧
    FLOOKUP s.store (Temp 2w) = SOME (Word pb) ∧ FLOOKUP s.store (Temp 3w) = SOME (Word ib) ∧
    s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧ dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧
    arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 t0 t1.
      evaluate (word_gen_gc_move_bitmap_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1;
         store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1)];
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new))))]|>) -/
theorem word_gen_gc_move_bitmap_code_thm {α β γ δ : Type} (conf : config) (init : List (word_loc α)) (aw : arch_width) (w : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : δ) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_move_bitmap conf (w, stack, i, pa, ib, pb, curr, m, dm) =
          some (new, stack1, i1, pa1, ib1, pb1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                good_dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                      state.use_store s = true ∧
                        state.memory s = m ∧
                          state.mdomain s = dm ∧
                            state.use_stack s = true ∧
                              IN 0 (FDOM (state.regs s)) ∧
                                IN 1 (FDOM (state.regs s)) ∧
                                  IN 2 (FDOM (state.regs s)) ∧
                                    get_var 3 s = some (Word pa) ∧
                                      get_var 4 s = some (Word i) ∧
                                        IN 5 (FDOM (state.regs s)) ∧
                                          IN 6 (FDOM (state.regs s)) ∧
                                            get_var 7 s = some (Word w) ∧
                                              get_var 8 s = some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                                                  IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                                    FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb) ∧
                                                      FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib) ∧
                                                        state.stack s = APPEND (APPEND init old) stack ∧
                                                          state.stack_space s = LENGTH init ∧
                                                            dimindex α / 8 * LENGTH (state.stack s) < dimword α ∧
                                                              arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7 t0 t1,
        evaluate (word_gen_gc_move_bitmap_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7),
                    (8, Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new)))))],
              store :=
                FUPDATE_LIST (state.store s)
                  [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb1), (Temp (n2w 3), Word ib1)],
              stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,ht0,ht1,ht2,ht3,hst,hsp,hroom,ha⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨t0,ht0⟩ := Aux.M20PartE.domVal ht0
  obtain ⟨t1,ht1⟩ := Aux.M20PartE.domVal ht1
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,t0,t1⟩
  have fit : Aux.M20PartE.Fit s true (Aux.M20PartE.heap i pa m ib pb) x (Word w) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,Aux.M20PartE.patchSame ht0 ht1 ht2 ht3⟩
  obtain ⟨y,r,he⟩ := Aux.M20PartE.bitExec (used := old) fit hst hu hsp hroom
    (Aux.M20PartE.word_gen_gc_moveBits b (word_gen_gc_move_bitmap conf) (word_gen_gc_move_bitmap_unroll conf) h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,y.t0,y.t1,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: ∀w stack s i pa curr m dm new stack1 a1 i1 pa1 m1 old.
    word_gen_gc_partial_move_bitmap conf (w,stack,i,pa,curr,m,dm,gs,rs) = SOME (new,stack1,i1,pa1,m1,T) ∧
    shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    good_dimindex (:α) ∧ (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧
    FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧ s.memory = m ∧ s.mdomain = dm ∧ s.use_stack ∧
    0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧
    5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ get_var 7 s = SOME (Word w) ∧
    get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ FLOOKUP s.store (Temp 0w) = SOME (Word gs) ∧
    FLOOKUP s.store (Temp 1w) = SOME (Word rs) ∧ s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧
    dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7.
      evaluate (word_gen_gc_partial_move_bitmap_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1;
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new))))]|>) -/
theorem word_gen_gc_partial_move_bitmap_code_thm {α β γ δ : Type} (conf : config) (gs : word α) (rs : word α) (init : List (word_loc α)) (aw : arch_width) (w : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : δ) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_partial_move_bitmap conf (w, stack, i, pa, curr, m, dm, gs, rs) = some (new, stack1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                good_dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                      state.use_store s = true ∧
                        state.memory s = m ∧
                          state.mdomain s = dm ∧
                            state.use_stack s = true ∧
                              IN 0 (FDOM (state.regs s)) ∧
                                IN 1 (FDOM (state.regs s)) ∧
                                  IN 2 (FDOM (state.regs s)) ∧
                                    get_var 3 s = some (Word pa) ∧
                                      get_var 4 s = some (Word i) ∧
                                        IN 5 (FDOM (state.regs s)) ∧
                                          IN 6 (FDOM (state.regs s)) ∧
                                            get_var 7 s = some (Word w) ∧
                                              get_var 8 s = some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                FLOOKUP (state.store s) (Temp (n2w 0)) = some (Word gs) ∧
                                                  FLOOKUP (state.store s) (Temp (n2w 1)) = some (Word rs) ∧
                                                    state.stack s = APPEND (APPEND init old) stack ∧
                                                      state.stack_space s = LENGTH init ∧
                                                        dimindex α / 8 * LENGTH (state.stack s) < dimword α ∧
                                                          arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7,
        evaluate (word_gen_gc_partial_move_bitmap_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7),
                    (8, Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new)))))],
              stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,hg,hr,hst,hsp,hroom,ha⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (Word w) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,he⟩ := Aux.M20PartE.bitExec (used := old) fit hst hu hsp hroom
    (Aux.M20PartE.word_gen_gc_partial_moveBits b hg hr (word_gen_gc_partial_move_bitmap conf) (word_gen_gc_partial_move_bitmap_unroll conf) h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: word_gen_gc_move_bitmaps conf (w,stack,bitmaps,i,pa,ib,pb,curr,m,dm) = SOME (xs,stack1,i1,pa1,ib1,pb1,m1,T) ⇒
  LENGTH stack = LENGTH xs + LENGTH stack1 -/
theorem word_gen_gc_move_bitmaps_LENGTH {α β γ : Type} (conf : config) (w : word_loc β) (stack : List (word_loc α)) (bitmaps : List (word γ)) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) :
    word_gen_gc_move_bitmaps conf (w, stack, bitmaps, i, pa, ib, pb, curr, m, dm) =
        some (xs, stack1, i1, pa1, ib1, pb1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1 := by
  intro h
  rw [word_gen_gc_move_bitmaps] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hf =>
    dsimp only at h
    split at h <;> try contradiction
    next hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,_⟩ := h
      have h₁ := Aux.M20PartE.filterLen hf
      have h₂ := (Aux.M20PartE.mapLen hm).1
      unfold LENGTH
      omega

/- HOL4: word_gen_gc_partial_move_bitmaps conf (w,stack,bitmaps,i,pa,curr,m,dm,gs,rs) = SOME (xs,stack1,i1,pa1,m1,T) ⇒
  LENGTH stack = LENGTH xs + LENGTH stack1 -/
theorem word_gen_gc_partial_move_bitmaps_LENGTH {α β γ : Type} (conf : config) (w : word_loc β) (stack : List (word_loc α)) (bitmaps : List (word γ)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) :
    word_gen_gc_partial_move_bitmaps conf (w, stack, bitmaps, i, pa, curr, m, dm, gs, rs) =
        some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1 := by
  intro h
  rw [word_gen_gc_partial_move_bitmaps] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hf =>
    dsimp only at h
    split at h <;> try contradiction
    next hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,_⟩ := h
      have h₁ := Aux.M20PartE.filterLen hf
      have h₂ := (Aux.M20PartE.mapLen hm).1
      unfold LENGTH
      omega

/- HOL4: ∀w bitmaps z stack s i pa ib pb curr m dm new stack1 a1 i1 pa1 ib1 pb1 m1 old.
    word_gen_gc_move_bitmaps conf (Word w,stack,bitmaps,i,pa,ib,pb,curr,m,dm) = SOME (new,stack1,i1,pa1,ib1,pb1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ get_var 0 s = SOME (Word z) ∧ z ≠ 0w ∧
    1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧
    6 ∈ FDOM s.regs ∧ 7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧
    get_var 9 s = SOME (Word (w − 1w)) ∧ Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM s.store ∧
    FLOOKUP s.store (Temp 2w) = SOME (Word pb) ∧ FLOOKUP s.store (Temp 3w) = SOME (Word ib) ∧
    s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧ dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧
    arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r9 t0 t1.
      evaluate (word_gen_gc_move_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1; clock := s.clock;
         store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1)];
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new)))); (9,r9)]|>) -/
theorem word_gen_gc_move_bitmaps_code_thm {α β γ δ : Type} (conf : config) (init : List (word_loc α)) (aw : arch_width) (w : word α) (bitmaps : List (word α)) (z : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : δ) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_move_bitmaps conf (Word w, stack, bitmaps, i, pa, ib, pb, curr, m, dm) =
          some (new, stack1, i1, pa1, ib1, pb1, m1, True) ∧
        LENGTH bitmaps < dimword α - 1 ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                2 < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    get_var 0 s = some (Word z) ∧
                                      ¬z = n2w 0 ∧
                                        IN 1 (FDOM (state.regs s)) ∧
                                          IN 2 (FDOM (state.regs s)) ∧
                                            get_var 3 s = some (Word pa) ∧
                                              get_var 4 s = some (Word i) ∧
                                                IN 5 (FDOM (state.regs s)) ∧
                                                  IN 6 (FDOM (state.regs s)) ∧
                                                    IN 7 (FDOM (state.regs s)) ∧
                                                      get_var 8 s =
                                                          some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                        get_var 9 s = some (Word (word_sub w (n2w 1))) ∧
                                                          IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                                                            IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                                              FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb) ∧
                                                                FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib) ∧
                                                                  state.stack s = APPEND (APPEND init old) stack ∧
                                                                    state.stack_space s = LENGTH init ∧
                                                                      dimindex α / 8 * LENGTH (state.stack s) <
                                                                          dimword α ∧
                                                                        arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7 r9 t0 t1,
        evaluate (word_gen_gc_move_bitmaps_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7),
                    (8, Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new))))), (9, r9)],
              store :=
                FUPDATE_LIST (state.store s)
                  [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb1), (Temp (n2w 3), Word ib1)],
              stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1, clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,hz,h1,h2,h3,h4,h5,h6,h7,h8,h9,ht0,ht1,ht2,ht3,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  obtain ⟨t0,ht0⟩ := Aux.M20PartE.domVal ht0
  obtain ⟨t1,ht1⟩ := Aux.M20PartE.domVal ht1
  let x : Aux.M20PartE.Scratch α := ⟨Word z,x1,x2,x5,x6,t0,t1⟩
  have fit : Aux.M20PartE.Fit s true (Aux.M20PartE.heap i pa m ib pb) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,Aux.M20PartE.patchSame ht0 ht1 ht2 ht3⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.mapsExec (used := old) (w := w) fit h9 hst hu hsp hroom rfl hz
    (Aux.M20PartE.word_gen_gc_moveMaps b (word_gen_gc_move_bitmap conf) (word_gen_gc_move_bitmap_unroll conf)
      (word_gen_gc_move_bitmaps conf) (word_gen_gc_move_bitmaps_unroll conf)
      (word_gen_gc_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,y.t0,y.t1,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: ∀w bitmaps z stack s i pa ib pb curr m dm new stack1 a1 i1 pa1 ib1 pb1 m1 old.
    word_gen_gc_partial_move_bitmaps conf (Word w,stack,bitmaps,i,pa,curr,m,dm,gs,rs) = SOME (new,stack1,i1,pa1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ get_var 0 s = SOME (Word z) ∧ z ≠ 0w ∧
    1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧
    6 ∈ FDOM s.regs ∧ 7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧
    get_var 9 s = SOME (Word (w − 1w)) ∧ FLOOKUP s.store (Temp 0w) = SOME (Word gs) ∧
    FLOOKUP s.store (Temp 1w) = SOME (Word rs) ∧ s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧
    dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r9 t0 t1.
      evaluate (word_gen_gc_partial_move_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ new ++ stack1; clock := s.clock;
         regs :=
           s.regs |++
           [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7);
            (8,Word (bytes_in_word * n2w (LENGTH (old ++ new)))); (9,r9)]|>) -/
theorem word_gen_gc_partial_move_bitmaps_code_thm {α β γ δ ε φ ζ η iT j : Type} [Nonempty iT] [Nonempty j] (conf : config) (gs : word α) (rs : word α) (init : List (word_loc α)) (aw : arch_width) (w : word α) (bitmaps : List (word α)) (z : word α) (stack : List (word_loc α)) (s : state α γ β) (i : word α) (pa : word α) (ib : δ) (pb : ε) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : List (word_loc α)) (stack1 : List (word_loc α)) (a1 : φ) (i1 : word α) (pa1 : word α) (ib1 : ζ) (pb1 : η) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_partial_move_bitmaps conf (Word w, stack, bitmaps, i, pa, curr, m, dm, gs, rs) =
          some (new, stack1, i1, pa1, m1, True) ∧
        LENGTH bitmaps < dimword α - ((1 : Nat) : Nat) ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                (2 : Nat) < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = (0 : Nat) ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    get_var (0 : Nat) s = some (Word z) ∧
                                      ¬z = n2w (0 : Nat) ∧
                                        IN (1 : Nat) (FDOM (state.regs s)) ∧
                                          IN (2 : Nat) (FDOM (state.regs s)) ∧
                                            get_var (3 : Nat) s = some (Word pa) ∧
                                              get_var (4 : Nat) s = some (Word i) ∧
                                                IN (5 : Nat) (FDOM (state.regs s)) ∧
                                                  IN (6 : Nat) (FDOM (state.regs s)) ∧
                                                    IN (7 : Nat) (FDOM (state.regs s)) ∧
                                                      get_var (8 : Nat) s =
                                                          some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                        get_var (9 : Nat) s = some (Word (word_sub w (n2w (1 : Nat)))) ∧
                                                          FLOOKUP (state.store s) (Temp (n2w (0 : Nat))) =
                                                              some (Word gs) ∧
                                                            FLOOKUP (state.store s) (Temp (n2w (1 : Nat))) =
                                                                some (Word rs) ∧
                                                              state.stack s = APPEND (APPEND init old) stack ∧
                                                                state.stack_space s = LENGTH init ∧
                                                                  dimindex α / ((8 : Nat) : Nat) *
                                                                        LENGTH (state.stack s) <
                                                                      dimword α ∧
                                                                    arch_width_bits aw = dimindex α →
      ∃ (ck : Nat),
        ∃ (r0 : word_loc α),
          ∃ (r1 : word_loc α),
            ∃ (r2 : word_loc α),
              ∃ (r5 : word_loc α),
                ∃ (r6 : word_loc α),
                  ∃ (r7 : word_loc α),
                    ∃ (r9 : word_loc α),
                      ∃ (t0 : iT),
                        ∃ (t1 : j),
                          evaluate
                              (word_gen_gc_partial_move_bitmaps_code aw conf, { s with clock := state.clock s + ck }) =
                            (none,
                              { s with
                                regs :=
                                  FUPDATE_LIST (state.regs s)
                                    [((0 : Nat), r0), ((1 : Nat), r1), ((2 : Nat), r2), ((3 : Nat), Word pa1),
                                      ((4 : Nat), Word i1), ((5 : Nat), r5), ((6 : Nat), r6), ((7 : Nat), r7),
                                      ((8 : Nat), Word (word_mul bytes_in_word (n2w (LENGTH (APPEND old new))))),
                                      ((9 : Nat), r9)],
                                stack := APPEND (APPEND (APPEND init old) new) stack1, memory := m1,
                                clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,hz,h1,h2,h3,h4,h5,h6,h7,h8,h9,hg,hr,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨Word z,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.mapsExec (used := old) (w := w) fit h9 hst hu hsp hroom rfl hz
    (Aux.M20PartE.word_gen_gc_partial_moveMaps b hg hr (word_gen_gc_partial_move_bitmap conf) (word_gen_gc_partial_move_bitmap_unroll conf)
      (word_gen_gc_partial_move_bitmaps conf) (word_gen_gc_partial_move_bitmaps_unroll conf)
      (word_gen_gc_partial_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound h)
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,ARB,ARB,?_⟩
  rw [show APPEND (APPEND init old) new = APPEND init (APPEND old new) from List.append_assoc ..]
  exact hk

/- HOL4: ∀bitmaps s i pa ib pb curr m dm new stack1 a1 i1 pa1 ib1 pb1 m1 old.
    word_gen_gc_move_roots_bitmaps conf (stack,bitmaps,i,pa,ib,pb,curr,m,dm) = (stack1,i1,pa1,ib1,pb1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧
    2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧
    7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ get_var 9 s = SOME (HD stack) ∧
    Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM s.store ∧ FLOOKUP s.store (Temp 2w) = SOME (Word pb) ∧
    FLOOKUP s.store (Temp 3w) = SOME (Word ib) ∧ s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧
    dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r8 r9 t0 t1.
      evaluate (word_gen_gc_move_roots_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ stack1; clock := s.clock;
         store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1)];
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7); (8,r8); (9,Word 0w)]|>) -/
theorem word_gen_gc_move_roots_bitmaps_code_thm {α β γ δ ε φ : Type} [Nonempty φ] (conf : config) (stack : List (word_loc α)) (init : List (word_loc α)) (aw : arch_width) (bitmaps : List (word α)) (s : state α γ β) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : δ) (stack1 : List (word_loc α)) (a1 : ε) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_move_roots_bitmaps conf (stack, bitmaps, i, pa, ib, pb, curr, m, dm) =
          (stack1, i1, pa1, ib1, pb1, m1, True) ∧
        LENGTH bitmaps < dimword α - ((1 : Nat) : Nat) ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                (2 : Nat) < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = (0 : Nat) ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    IN (0 : Nat) (FDOM (state.regs s)) ∧
                                      IN (1 : Nat) (FDOM (state.regs s)) ∧
                                        IN (2 : Nat) (FDOM (state.regs s)) ∧
                                          get_var (3 : Nat) s = some (Word pa) ∧
                                            get_var (4 : Nat) s = some (Word i) ∧
                                              IN (5 : Nat) (FDOM (state.regs s)) ∧
                                                IN (6 : Nat) (FDOM (state.regs s)) ∧
                                                  IN (7 : Nat) (FDOM (state.regs s)) ∧
                                                    get_var (8 : Nat) s =
                                                        some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                      get_var (9 : Nat) s = some (HD stack) ∧
                                                        IN (Temp (n2w (0 : Nat))) (FDOM (state.store s)) ∧
                                                          IN (Temp (n2w (1 : Nat))) (FDOM (state.store s)) ∧
                                                            FLOOKUP (state.store s) (Temp (n2w (2 : Nat))) =
                                                                some (Word pb) ∧
                                                              FLOOKUP (state.store s) (Temp (n2w (3 : Nat))) =
                                                                  some (Word ib) ∧
                                                                state.stack s = APPEND (APPEND init old) stack ∧
                                                                  state.stack_space s = LENGTH init ∧
                                                                    dimindex α / ((8 : Nat) : Nat) *
                                                                          LENGTH (state.stack s) <
                                                                        dimword α ∧
                                                                      arch_width_bits aw = dimindex α →
      ∃ (ck : Nat),
        ∃ (r0 : word_loc α),
          ∃ (r1 : word_loc α),
            ∃ (r2 : word_loc α),
              ∃ (r5 : word_loc α),
                ∃ (r6 : word_loc α),
                  ∃ (r7 : word_loc α),
                    ∃ (r8 : word_loc α),
                      ∃ (r9 : φ),
                        ∃ (t0 : word_loc α),
                          ∃ (t1 : word_loc α),
                            evaluate
                                (word_gen_gc_move_roots_bitmaps_code aw conf, { s with clock := state.clock s + ck }) =
                              (none,
                                { s with
                                  regs :=
                                    FUPDATE_LIST (state.regs s)
                                      [((0 : Nat), r0), ((1 : Nat), r1), ((2 : Nat), r2), ((3 : Nat), Word pa1),
                                        ((4 : Nat), Word i1), ((5 : Nat), r5), ((6 : Nat), r6), ((7 : Nat), r7),
                                        ((8 : Nat), r8), ((9 : Nat), Word (n2w (0 : Nat)))],
                                  store :=
                                    FUPDATE_LIST (state.store s)
                                      [(Temp (n2w (0 : Nat)), t0), (Temp (n2w (1 : Nat)), t1),
                                        (Temp (n2w (2 : Nat)), Word pb1), (Temp (n2w (3 : Nat)), Word ib1)],
                                  stack := APPEND (APPEND init old) stack1, memory := m1, clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ht0,ht1,ht2,ht3,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  obtain ⟨t0,ht0⟩ := Aux.M20PartE.domVal ht0
  obtain ⟨t1,ht1⟩ := Aux.M20PartE.domVal ht1
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,t0,t1⟩
  have fit : Aux.M20PartE.Fit s true (Aux.M20PartE.heap i pa m ib pb) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,Aux.M20PartE.patchSame ht0 ht1 ht2 ht3⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.rootExec (used := old) fit h9 hst hu hsp hroom
    (Aux.M20PartE.word_gen_gc_moveRoots b (word_gen_gc_move_bitmap conf) (word_gen_gc_move_bitmap_unroll conf)
      (word_gen_gc_move_bitmaps conf) (word_gen_gc_move_bitmaps_unroll conf)
      (word_gen_gc_move_roots_bitmaps conf) (word_gen_gc_move_roots_bitmaps_thm conf)
      (word_gen_gc_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound (by intros; rfl) h)
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,ARB,y.t0,y.t1,hk⟩

/- HOL4: ∀bitmaps s i pa curr m dm new stack1 a1 i1 pa1 m1 old.
    word_gen_gc_partial_move_roots_bitmaps conf (stack,bitmaps,i,pa,curr,m,dm,gs,rs) = (stack1,i1,pa1,m1,T) ∧
    LENGTH bitmaps < dimword (:α) − 1 ∧ good_dimindex (:α) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ s.bitmaps = bitmaps ∧ s.use_stack ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧
    2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧
    7 ∈ FDOM s.regs ∧ get_var 8 s = SOME (Word (bytes_in_word * n2w (LENGTH old))) ∧ get_var 9 s = SOME (HD stack) ∧
    FLOOKUP s.store (Temp 0w) = SOME (Word gs) ∧ FLOOKUP s.store (Temp 1w) = SOME (Word rs) ∧
    s.stack = init ++ old ++ stack ∧ s.stack_space = LENGTH init ∧ dimindex (:α) DIV 8 * LENGTH s.stack < dimword (:α) ∧
    arch_width_bits aw = dimindex (:α) ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r8 r9.
      evaluate (word_gen_gc_partial_move_roots_bitmaps_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; stack := init ++ old ++ stack1; clock := s.clock;
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,r7); (8,r8); (9,Word 0w)]|>) -/
theorem word_gen_gc_partial_move_roots_bitmaps_code_thm {α β γ δ ε φ : Type} [Nonempty φ] (conf : config) (stack : List (word_loc α)) (gs : word α) (rs : word α) (init : List (word_loc α)) (aw : arch_width) (bitmaps : List (word α)) (s : state α γ β) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (new : δ) (stack1 : List (word_loc α)) (a1 : ε) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α) (old : List (word_loc α)) :
    word_gen_gc_partial_move_roots_bitmaps conf (stack, bitmaps, i, pa, curr, m, dm, gs, rs) =
          (stack1, i1, pa1, m1, True) ∧
        LENGTH bitmaps < dimword α - ((1 : Nat) : Nat) ∧
          good_dimindex α ∧
            shift_length conf < dimindex α ∧
              word_shift (dimindex α) < dimindex α ∧
                (2 : Nat) < dimindex α ∧
                  ¬data_to_word.recordtype.config.seldef.len_size conf = (0 : Nat) ∧
                    good_dimindex α ∧
                      (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                        FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
                          state.use_store s = true ∧
                            state.memory s = m ∧
                              state.mdomain s = dm ∧
                                state.bitmaps s = bitmaps ∧
                                  state.use_stack s = true ∧
                                    IN (0 : Nat) (FDOM (state.regs s)) ∧
                                      IN (1 : Nat) (FDOM (state.regs s)) ∧
                                        IN (2 : Nat) (FDOM (state.regs s)) ∧
                                          get_var (3 : Nat) s = some (Word pa) ∧
                                            get_var (4 : Nat) s = some (Word i) ∧
                                              IN (5 : Nat) (FDOM (state.regs s)) ∧
                                                IN (6 : Nat) (FDOM (state.regs s)) ∧
                                                  IN (7 : Nat) (FDOM (state.regs s)) ∧
                                                    get_var (8 : Nat) s =
                                                        some (Word (word_mul bytes_in_word (n2w (LENGTH old)))) ∧
                                                      get_var (9 : Nat) s = some (HD stack) ∧
                                                        FLOOKUP (state.store s) (Temp (n2w (0 : Nat))) = some (Word gs) ∧
                                                          FLOOKUP (state.store s) (Temp (n2w (1 : Nat))) =
                                                              some (Word rs) ∧
                                                            state.stack s = APPEND (APPEND init old) stack ∧
                                                              state.stack_space s = LENGTH init ∧
                                                                dimindex α / ((8 : Nat) : Nat) * LENGTH (state.stack s) <
                                                                    dimword α ∧
                                                                  arch_width_bits aw = dimindex α →
      ∃ (ck : Nat),
        ∃ (r0 : word_loc α),
          ∃ (r1 : word_loc α),
            ∃ (r2 : word_loc α),
              ∃ (r5 : word_loc α),
                ∃ (r6 : word_loc α),
                  ∃ (r7 : word_loc α),
                    ∃ (r8 : word_loc α),
                      ∃ (r9 : φ),
                        evaluate
                            (word_gen_gc_partial_move_roots_bitmaps_code aw conf,
                              { s with clock := state.clock s + ck }) =
                          (none,
                            { s with
                              regs :=
                                FUPDATE_LIST (state.regs s)
                                  [((0 : Nat), r0), ((1 : Nat), r1), ((2 : Nat), r2), ((3 : Nat), Word pa1),
                                    ((4 : Nat), Word i1), ((5 : Nat), r5), ((6 : Nat), r6), ((7 : Nat), r7),
                                    ((8 : Nat), r8), ((9 : Nat), Word (n2w (0 : Nat)))],
                              stack := APPEND (APPEND init old) stack1, memory := m1, clock := state.clock s }) := by
  rintro ⟨h,hbound,_,hl,hsh,ht,hn,_,hmul,ho,hs,hm,hd,hb,hu,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hg,hr,hst,hsp,hroom,ha⟩
  subst bitmaps
  subst dm
  have b : Aux.M20PartE.Base s aw conf curr :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (x7) (Word (word_mul bytes_in_word (n2w (LENGTH old)))) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r,d,he⟩ := Aux.M20PartE.rootExec (used := old) fit h9 hst hu hsp hroom
    (Aux.M20PartE.word_gen_gc_partial_moveRoots b hg hr (word_gen_gc_partial_move_bitmap conf) (word_gen_gc_partial_move_bitmap_unroll conf)
      (word_gen_gc_partial_move_bitmaps conf) (word_gen_gc_partial_move_bitmaps_unroll conf)
      (word_gen_gc_partial_move_roots_bitmaps conf) (word_gen_gc_partial_move_roots_bitmaps_thm conf)
      (word_gen_gc_partial_move_bitmaps_LENGTH conf) word_msb_IFF_lsr_EQ_0 hbound (by intros; rfl) h)
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r,d,ARB,hk⟩

/- HOL4: ∀l a s pa1 pa old m1 m i1 i dm conf a1 ib ib1 pb pb1.
    word_gen_gc_move_list conf (a,l,i,pa,ib,pb,old,m,dm) = (a1,i1,pa1,ib1,pb1,m1,T) ∧
    shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM s.store ∧
    FLOOKUP s.store (Temp 2w) = SOME (Word pb) ∧ FLOOKUP s.store (Temp 3w) = SOME (Word ib) ∧ 0 ∈ FDOM s.regs ∧
    1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧
    arch_width_bits aw = dimindex (:α) ⇒
    6 ∈ FDOM s.regs ⇒
    get_var 7 s = SOME (Word l) ∧ get_var 8 s = SOME (Word a) ⇒
    ∃ck r0 r1 r2 r5 r6 t0 t1.
      evaluate (word_gen_gc_move_list_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1)];
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,Word 0w); (8,Word a1)]|>) -/
theorem word_gen_gc_move_list_code_thm {α β γ : Type} (aw : arch_width) (l : word α) (a : word α) (s : state α γ β) (pa1 : word α) (pa : word α) (old : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (i : word α) (dm : word α → Prop) (conf : config) (a1 : word α) (ib : word α) (ib1 : word α) (pb : word α) (pb1 : word α) :
    word_gen_gc_move_list conf (a, l, i, pa, ib, pb, old, m, dm) = (a1, i1, pa1, ib1, pb1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                            IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                              FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb) ∧
                                FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib) ∧
                                  IN 0 (FDOM (state.regs s)) ∧
                                    IN 1 (FDOM (state.regs s)) ∧
                                      IN 2 (FDOM (state.regs s)) ∧
                                        get_var 3 s = some (Word pa) ∧
                                          get_var 4 s = some (Word i) ∧
                                            IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        get_var 7 s = some (Word l) ∧ get_var 8 s = some (Word a) →
          ∃ ck r0 r1 r2 r5 r6 t0 t1,
            evaluate (word_gen_gc_move_list_code aw conf, { s with clock := state.clock s + ck }) =
              (none,
                { s with
                  regs :=
                    FUPDATE_LIST (state.regs s)
                      [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, Word (n2w 0)),
                        (8, Word a1)],
                  store :=
                    FUPDATE_LIST (state.store s)
                      [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb1), (Temp (n2w 3), Word ib1)],
                  memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,ht0,ht1,ht2,ht3,h0,h1,h2,h3,h4,h5,ha⟩ h6 ⟨h7,h8⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf old :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨t0,ht0⟩ := Aux.M20PartE.domVal ht0
  obtain ⟨t1,ht1⟩ := Aux.M20PartE.domVal ht1
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,t0,t1⟩
  have fit : Aux.M20PartE.Fit s true (Aux.M20PartE.heap i pa m ib pb) x (Word l) (Word a) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,Aux.M20PartE.patchSame ht0 ht1 ht2 ht3⟩
  obtain ⟨y,he⟩ := Aux.M20PartE.word_gen_gc_moveCopies b h s rfl rfl rfl x
  rw [Aux.M20PartE.fitFrame fit] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,y.t0,y.t1,hk⟩

/- HOL4: ∀l a s pa1 pa old m1 m i1 i dm conf a1 gs rs.
    word_gen_gc_partial_move_list conf (a,l,i,pa,old,m,dm,gs,rs) = (a1,i1,pa1,m1,T) ∧
    shift_length conf < dimindex (:α) ∧ shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧
    s.memory = m ∧ s.mdomain = dm ∧ good_dimindex (:α) ∧ FLOOKUP s.store (Temp 0w) = SOME (Word gs) ∧
    FLOOKUP s.store (Temp 1w) = SOME (Word rs) ∧ 0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧
    get_var 3 s = SOME (Word pa) ∧ get_var 4 s = SOME (Word i) ∧ 5 ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ⇒
    6 ∈ FDOM s.regs ⇒
    get_var 7 s = SOME (Word l) ∧ get_var 8 s = SOME (Word a) ⇒
    ∃ck r0 r1 r2 r5 r6.
      evaluate (word_gen_gc_partial_move_list_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1;
         regs :=
           s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (6,r6); (7,Word 0w); (8,Word a1)]|>) -/
theorem word_gen_gc_partial_move_list_code_thm {α β γ : Type} (aw : arch_width) (l : word α) (a : word α) (s : state α γ β) (pa1 : word α) (pa : word α) (old : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (i1 : word α) (i : word α) (dm : word α → Prop) (conf : config) (a1 : word α) (gs : word α) (rs : word α) :
    word_gen_gc_partial_move_list conf (a, l, i, pa, old, m, dm, gs, rs) = (a1, i1, pa1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                  FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                    state.use_store s = true ∧
                      state.memory s = m ∧
                        state.mdomain s = dm ∧
                          good_dimindex α ∧
                            FLOOKUP (state.store s) (Temp (n2w 0)) = some (Word gs) ∧
                              FLOOKUP (state.store s) (Temp (n2w 1)) = some (Word rs) ∧
                                IN 0 (FDOM (state.regs s)) ∧
                                  IN 1 (FDOM (state.regs s)) ∧
                                    IN 2 (FDOM (state.regs s)) ∧
                                      get_var 3 s = some (Word pa) ∧
                                        get_var 4 s = some (Word i) ∧
                                          IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        get_var 7 s = some (Word l) ∧ get_var 8 s = some (Word a) →
          ∃ ck r0 r1 r2 r5 r6,
            evaluate (word_gen_gc_partial_move_list_code aw conf, { s with clock := state.clock s + ck }) =
              (none,
                { s with
                  regs :=
                    FUPDATE_LIST (state.regs s)
                      [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, Word (n2w 0)),
                        (8, Word a1)],
                  memory := m1 }) := by
  rintro ⟨h,hl,hsh,ht,hn,hmul,ho,hs,hm,hd,_,hg,hr,h0,h1,h2,h3,h4,h5,ha⟩ h6 ⟨h7,h8⟩
  subst dm
  have b : Aux.M20PartE.Base s aw conf old :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i pa m) x (Word l) (Word a) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,he⟩ := Aux.M20PartE.word_gen_gc_partial_moveCopies b hg hr h s rfl rfl rfl x
  rw [Aux.M20PartE.fitFrame fit] at he
  obtain ⟨k,hk⟩ := he.2
  exact ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,hk⟩

/- HOL4: ∀k r2a1 r1a1 r2a2 i1 pa1 ib1 pb1 old1 m1 dm1 c1 i2 pa2 ib2 pb2 m2 s.
    word_gen_gc_partial_move_ref_list k conf (r1a1,i1,pa1,old1,m1,dm1,T,gs,rs,r2a1) = (i2,pa2,m2,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧ good_dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old1) ∧ s.use_store ∧ s.memory = m1 ∧ s.mdomain = dm1 ∧
    ... ... (... 0w) = SOME (... ... ) ∧ ... ... = ... ... ∧ ... ∈ ... ∧ ... ∧ ... ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r8 r9.
      evaluate (word_gen_gc_partial_move_ref_list_code aw conf,s with clock := s.clock + ck) =
      (NONE,s with <|memory := m2; regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa2); (4,Word i2); (5,r5); (6,r6); (... ,... ); ... ; ... ]|>) -/
theorem word_gen_gc_partial_move_ref_list_code_thm {β γ i η ζ φ ε δ α : Type} (conf : config) (gs : word α) (rs : word α) (aw : arch_width) (k : Nat) (r2a1 : word α) (r1a1 : word α) (r2a2 : δ) (i1 : word α) (pa1 : word α) (ib1 : ε) (pb1 : φ) (old1 : word α) (m1 : word α → word_loc α) (dm1 : word α → Prop) (c1 : ζ) (i2 : word α) (pa2 : word α) (ib2 : η) (pb2 : i) (m2 : word α → word_loc α) (s : state α γ β) :
    word_gen_gc_partial_move_ref_list k conf (r1a1, i1, pa1, old1, m1, dm1, True, gs, rs, r2a1) = (i2, pa2, m2, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  good_dimindex α ∧
                    (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                      FLOOKUP (state.store s) CurrHeap = some (Word old1) ∧
                        state.use_store s = true ∧
                          state.memory s = m1 ∧
                            state.mdomain s = dm1 ∧
                              FLOOKUP (state.store s) (Temp (n2w 0)) = some (Word gs) ∧
                                FLOOKUP (state.store s) (Temp (n2w 1)) = some (Word rs) ∧
                                  IN 0 (FDOM (state.regs s)) ∧
                                    IN 1 (FDOM (state.regs s)) ∧
                                      IN 2 (FDOM (state.regs s)) ∧
                                        get_var 3 s = some (Word pa1) ∧
                                          get_var 4 s = some (Word i1) ∧
                                            IN 5 (FDOM (state.regs s)) ∧
                                              IN 6 (FDOM (state.regs s)) ∧
                                                IN 7 (FDOM (state.regs s)) ∧
                                                  get_var 8 s = some (Word r1a1) ∧
                                                    get_var 9 s = some (Word r2a1) ∧ arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7 r8 r9,
        evaluate (word_gen_gc_partial_move_ref_list_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa2), (4, Word i2), (5, r5), (6, r6), (7, r7), (8, r8), (9, r9)],
              memory := m2 }) := by
  rintro ⟨h,hl,hsh,ht,hn,_,_,hmul,ho,hs,hm,hd,hg,hr,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ha⟩
  subst dm1
  have b : Aux.M20PartE.Base s aw conf old1 :=
    ⟨⟨hl,hsh,ht,hn,hmul,ha,select_lower_lemma⟩,memcpy_code_thm_2 aw,hs,ho⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartE.domVal h0
  obtain ⟨x1,h1⟩ := Aux.M20PartE.domVal h1
  obtain ⟨x2,h2⟩ := Aux.M20PartE.domVal h2
  obtain ⟨x5,h5⟩ := Aux.M20PartE.domVal h5
  obtain ⟨x6,h6⟩ := Aux.M20PartE.domVal h6
  obtain ⟨x7,h7⟩ := Aux.M20PartE.domVal h7
  let x : Aux.M20PartE.Scratch α := ⟨x0,x1,x2,x5,x6,x1,x2⟩
  have fit : Aux.M20PartE.Fit s false (Aux.M20PartE.heap i1 pa1 m1) x (x7) (Word r1a1) :=
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hm,rfl⟩
  obtain ⟨y,r7,he⟩ := (Aux.M20PartE.word_gen_gc_partial_move_ref_listRun b hg hr h).2 x x7
  have hi : Aux.M20PartE.extra s (Word r2a1) = s := by
    simp only [Aux.M20PartE.extra, stackSem.set_var, Aux.M20PartE.putSame (Aux.M20PartE.regVal h9)]
  rw [hi, Aux.M20PartE.fitFrame fit] at he
  obtain ⟨k,hk⟩ := he.2
  refine ⟨k,y.r0,y.r1,y.r2,y.r5,y.r6,r7,Word r2a1,Word r2a1,?_⟩
  rw [hk]
  simp (disch := decide) only [Aux.M20PartE.frame, Aux.M20PartE.heap, Aux.M20PartE.patchStore,
    Bool.false_eq_true, if_false, FUPDATE_LIST, List.foldl_cons, List.foldl_nil]
  congr 2
  apply Aux.M20PartE.fmapExt
  intro j
  simp only [Aux.M20PartE.lookUpd]
  by_cases hj : j = 9
  · subst j
    simp [Aux.M20PartE.regVal h9]
  · rw [if_neg hj]

/- HOL4: ∀k ha1 i1 pa1 ib1 pb1 old1 m1 dm1 c1 i2 pa2 ib2 pb2 m2 s.
    word_gen_gc_move_data conf k (ha1,i1,pa1,ib1,pb1,old1,m1,dm1) = (i2,pa2,ib2,pb2,m2,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old1) ∧ s.use_store ∧ s.memory = m1 ∧ s.mdomain = dm1 ∧
    Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM ... .store ∧ ... ... = ... ... ∧ ... = ... ∧ ... ∧ ... ⇒
    6 ∈ FDOM s.regs ⇒
    7 ∈ FDOM s.regs ⇒
    get_var 8 s = SOME (Word ha1) ∧ c1 ⇒
    ∃ck r0 r1 r2 r5 r6 r7 t0 t1.
      evaluate (word_gen_gc_move_data_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m2; store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb2); (... 3w,... ... )];
         regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (... ,... ); ... ; ... ]|>) -/
theorem word_gen_gc_move_data_code_thm {β γ α : Type} (conf : config) (aw : arch_width) (k : Nat) (ha1 : word α) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (old1 : word α) (m1 : word α → word_loc α) (dm1 : word α → Prop) (c1 : Prop) (i2 : word α) (pa2 : word α) (ib2 : word α) (pb2 : word α) (m2 : word α → word_loc α) (s : state α γ β) :
    word_gen_gc_move_data conf k (ha1, i1, pa1, ib1, pb1, old1, m1, dm1) = (i2, pa2, ib2, pb2, m2, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word old1) ∧
                      state.use_store s = true ∧
                        state.memory s = m1 ∧
                          state.mdomain s = dm1 ∧
                            IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                              IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb1) ∧
                                  FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib1) ∧
                                    IN 0 (FDOM (state.regs s)) ∧
                                      IN 1 (FDOM (state.regs s)) ∧
                                        IN 2 (FDOM (state.regs s)) ∧
                                          get_var 3 s = some (Word pa1) ∧
                                            get_var 4 s = some (Word i1) ∧
                                              IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        IN 7 (FDOM (state.regs s)) →
          get_var 8 s = some (Word ha1) ∧ c1 →
            ∃ ck r0 r1 r2 r5 r6 r7 t0 t1,
              evaluate (word_gen_gc_move_data_code aw conf, { s with clock := state.clock s + ck }) =
                (none,
                  { s with
                    regs :=
                      FUPDATE_LIST (state.regs s)
                        [(0, r0), (1, r1), (2, r2), (3, Word pa2), (4, Word i2), (5, r5), (6, r6), (7, r7),
                          (8, Word pa2)],
                    store :=
                      FUPDATE_LIST (state.store s)
                        [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb2), (Temp (n2w 3), Word ib2)],
                    memory := m2 }) := by
  rintro ⟨h,hsh,hwsh,h2,hn,_,hm,hc,hu,hmem,hd,t0,t1,t2,t3,r0,r1,r2,r3,r4,r5,haw⟩ r6 r7 ⟨r8,_⟩
  have lists : Aux.M20PartF.FullLists α γ β aw conf old1 dm1 := by
    intro u a l i pa ib pb a' i' pa' ib' pb' m m' hl hh hr h7'
    obtain ⟨d,x0,x1,x2,x5,x6,y0,y1,he⟩ :=
      word_gen_gc_move_list_code_thm aw l a u pa' pa old1 m' m i' i dm1 conf a' ib ib' pb pb'
        ⟨hl,hsh,hwsh,h2,hn,hm,hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3,
          hr.h0,hr.h1,hr.h2,hr.h3,hr.h4,hr.h5,haw⟩ hr.h6 ⟨h7',hr.h8⟩
    exact ⟨x0,x1,x2,x5,x6,y0,y1,rfl,d,he⟩
  obtain ⟨x0,x1,x2,x5,x6,x7,y0,y1,_,d,he⟩ :=
    Aux.M20PartF.FullScan conf k ha1 i1 pa1 ib1 pb1 old1 m1 dm1 aw s i2 pa2 ib2 pb2 m2 haw hn hm
      lists ⟨hc,hu,hmem,hd,t0,t1,t2,t3⟩ ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ h
  exact ⟨d,x0,x1,x2,x5,x6,x7,y0,y1,he⟩

/- HOL4: ∀k ha1 i1 pa1 old1 m1 dm1 c1 i2 pa2 m2 s.
    word_gen_gc_partial_move_data conf k (ha1,i1,pa1,old1,m1,dm1,gs,rs) = (i2,pa2,m2,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old1) ∧ s.use_store ∧ s.memory = m1 ∧ s.mdomain = dm1 ∧
    good_dimindex (:α) ∧ ... ... (... 0w) = SOME (... ... ) ∧ ... ... = ... ... ∧ ... ∈ ... ∧ ... ∧ ... ⇒
    6 ∈ FDOM s.regs ⇒
    7 ∈ FDOM s.regs ⇒
    get_var 8 s = SOME (Word ha1) ∧ c1 ⇒
    ∃ck r0 r1 r2 r5 r6 r7 t0 t1.
      evaluate (word_gen_gc_partial_move_data_code aw conf,s with clock := s.clock + ck) =
      (NONE,s with <|memory := m2; regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,... ... ); (... ,... ); ... ; ... ]|>) -/
theorem word_gen_gc_partial_move_data_code_thm {ε δ β γ α : Type} [Nonempty ε] [Nonempty δ] (conf : config) (gs : word α) (rs : word α) (aw : arch_width) (k : Nat) (ha1 : word α) (i1 : word α) (pa1 : word α) (old1 : word α) (m1 : word α → word_loc α) (dm1 : word α → Prop) (c1 : Prop) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α) (s : state α γ β) :
    word_gen_gc_partial_move_data conf k (ha1, i1, pa1, old1, m1, dm1, gs, rs) = (i2, pa2, m2, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            (2 : Nat) < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = (0 : Nat) ∧
                data_to_word.recordtype.config.seldef.len_size conf + ((2 : Nat) : Nat) < dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word old1) ∧
                      state.use_store s = true ∧
                        state.memory s = m1 ∧
                          state.mdomain s = dm1 ∧
                            good_dimindex α ∧
                              FLOOKUP (state.store s) (Temp (n2w (0 : Nat))) = some (Word gs) ∧
                                FLOOKUP (state.store s) (Temp (n2w (1 : Nat))) = some (Word rs) ∧
                                  IN (0 : Nat) (FDOM (state.regs s)) ∧
                                    IN (1 : Nat) (FDOM (state.regs s)) ∧
                                      IN (2 : Nat) (FDOM (state.regs s)) ∧
                                        get_var (3 : Nat) s = some (Word pa1) ∧
                                          get_var (4 : Nat) s = some (Word i1) ∧
                                            IN (5 : Nat) (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN (6 : Nat) (FDOM (state.regs s)) →
        IN (7 : Nat) (FDOM (state.regs s)) →
          get_var (8 : Nat) s = some (Word ha1) ∧ c1 →
            ∃ (ck : Nat),
              ∃ (r0 : word_loc α),
                ∃ (r1 : word_loc α),
                  ∃ (r2 : word_loc α),
                    ∃ (r5 : word_loc α),
                      ∃ (r6 : word_loc α),
                        ∃ (r7 : word_loc α),
                          ∃ (t0 : δ),
                            ∃ (t1 : ε),
                              evaluate
                                  (word_gen_gc_partial_move_data_code aw conf, { s with clock := state.clock s + ck }) =
                                (none,
                                  { s with
                                    regs :=
                                      FUPDATE_LIST (state.regs s)
                                        [((0 : Nat), r0), ((1 : Nat), r1), ((2 : Nat), r2), ((3 : Nat), Word pa2),
                                          ((4 : Nat), Word i2), ((5 : Nat), r5), ((6 : Nat), r6), ((7 : Nat), r7),
                                          ((8 : Nat), Word pa2)],
                                    memory := m2 }) := by
  rintro ⟨h,hsh,hwsh,h2,hn,_,hm,hc,hu,hmem,hd,hg,t0,t1,r0,r1,r2,r3,r4,r5,haw⟩ r6 r7 ⟨r8,_⟩
  have lists : Aux.M20PartF.YoungLists α γ β aw conf old1 gs rs dm1 := by
    intro u a l i pa a' i' pa' m m' hl hh hr h7'
    obtain ⟨d,x0,x1,x2,x5,x6,he⟩ :=
      word_gen_gc_partial_move_list_code_thm aw l a u pa' pa old1 m' m i' i dm1 conf a' gs rs
        ⟨hl,hsh,hwsh,h2,hn,hm,hh.curr,hh.use,hh.mem,hh.dom,hg,hh.h0,hh.h1,
          hr.h0,hr.h1,hr.h2,hr.h3,hr.h4,hr.h5,haw⟩ hr.h6 ⟨h7',hr.h8⟩
    exact ⟨x0,x1,x2,x5,x6,rfl,d,he⟩
  obtain ⟨x0,x1,x2,x5,x6,x7,_,d,he⟩ :=
    Aux.M20PartF.YoungScan conf k ha1 i1 pa1 old1 m1 dm1 aw s gs rs i2 pa2 m2 haw hn hm
      lists ⟨hc,hu,hmem,hd,t0,t1⟩ ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ h
  exact ⟨d,x0,x1,x2,x5,x6,x7,ARB,ARB,he⟩

/- HOL4: ∀k r2a1 r1a1 r2a2 i1 pa1 ib1 pb1 old1 m1 dm1 c1 i2 pa2 ib2 pb2 m2 s.
    word_gen_gc_move_refs conf k (r2a1,r1a1,i1,pa1,ib1,pb1,old1,m1,dm1) = (r2a2,i2,pa2,ib2,pb2,m2,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old1) ∧ s.use_store ∧ s.memory = m1 ∧ s.mdomain = dm1 ∧
    Temp 0w ∈ FDOM s.store ∧ Temp 1w ∈ FDOM ... .store ∧ ... ... = ... ... ∧ ... = ... ∧ ... ∧ ... ⇒
    6 ∈ FDOM s.regs ⇒
    7 ∈ FDOM s.regs ⇒
    get_var 8 s = SOME (Word r2a1) ∧ c1 ⇒
    ∃ck r1 r2 r5 r6 r7 t0 t1.
      evaluate (word_gen_gc_move_refs_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m2; store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb2); (... 3w,... ... )];
         regs := s.regs |++ [(0,Word r1a1); (1,r1); (2,r2); (... ,... ); ... ; ... ]|>) -/
theorem word_gen_gc_move_refs_code_thm {β γ α : Type} (conf : config) (aw : arch_width) (k : Nat) (r2a1 : word α) (r1a1 : word α) (r2a2 : word α) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (old1 : word α) (m1 : word α → word_loc α) (dm1 : word α → Prop) (c1 : Prop) (i2 : word α) (pa2 : word α) (ib2 : word α) (pb2 : word α) (m2 : word α → word_loc α) (s : state α γ β) :
    word_gen_gc_move_refs conf k (r2a1, r1a1, i1, pa1, ib1, pb1, old1, m1, dm1) = (r2a2, i2, pa2, ib2, pb2, m2, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word old1) ∧
                      state.use_store s = true ∧
                        state.memory s = m1 ∧
                          state.mdomain s = dm1 ∧
                            IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                              IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb1) ∧
                                  FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib1) ∧
                                    FLOOKUP (state.store s) (Temp (n2w 4)) = some (Word r1a1) ∧
                                      get_var 0 s = some (Word r1a1) ∧
                                        IN 1 (FDOM (state.regs s)) ∧
                                          IN 2 (FDOM (state.regs s)) ∧
                                            get_var 3 s = some (Word pa1) ∧
                                              get_var 4 s = some (Word i1) ∧
                                                IN 5 (FDOM (state.regs s)) ∧ arch_width_bits aw = dimindex α →
      IN 6 (FDOM (state.regs s)) →
        IN 7 (FDOM (state.regs s)) →
          get_var 8 s = some (Word r2a1) ∧ c1 →
            ∃ ck r1 r2 r5 r6 r7 t0 t1,
              evaluate (word_gen_gc_move_refs_code aw conf, { s with clock := state.clock s + ck }) =
                (none,
                  { s with
                    regs :=
                      FUPDATE_LIST (state.regs s)
                        [(0, Word r1a1), (1, r1), (2, r2), (3, Word pa2), (4, Word i2), (5, r5), (6, r6), (7, r7),
                          (8, Word r2a2)],
                    store :=
                      FUPDATE_LIST (state.store s)
                        [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb2), (Temp (n2w 3), Word ib2)],
                    memory := m2 }) := by
  rintro ⟨h,hsh,hwsh,h2,hn,_,hm,hc,hu,hmem,hd,t0,t1,t2,t3,t4,r0,r1,r2,r3,r4,r5,haw⟩ r6 r7 ⟨r8,_⟩
  have lists : Aux.M20PartF.FullLists α γ β aw conf old1 dm1 := by
    intro u a l i pa ib pb a' i' pa' ib' pb' m m' hl hh hr h7'
    obtain ⟨d,x0,x1,x2,x5,x6,y0,y1,he⟩ :=
      word_gen_gc_move_list_code_thm aw l a u pa' pa old1 m' m i' i dm1 conf a' ib ib' pb pb'
        ⟨hl,hsh,hwsh,h2,hn,hm,hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3,
          hr.h0,hr.h1,hr.h2,hr.h3,hr.h4,hr.h5,haw⟩ hr.h6 ⟨h7',hr.h8⟩
    exact ⟨x0,x1,x2,x5,x6,y0,y1,rfl,d,he⟩
  obtain ⟨x1,x2,x5,x6,x7,y0,y1,_,d,he⟩ :=
    Aux.M20PartF.refsScan conf k r2a1 i1 pa1 ib1 pb1 old1 m1 dm1 aw s r1a1 r2a2 i2 pa2 ib2 pb2 m2 haw hn
      lists ⟨hc,hu,hmem,hd,t0,t1,t2,t3⟩ ⟨Aux.M20PartF.dom_of r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ r0 t4 h
  exact ⟨d,x1,x2,x5,x6,x7,y0,y1,he⟩

/- HOL4: ∀k pax i pa ib pb pbx old m dm i1 pa1 ib1 pb1 m1 tt s.
    word_gen_gc_move_loop conf k (pax,i,pa,ib,pb,pbx,old,m,dm) = (i1,pa1,ib1,pb1,m1,T) ∧ shift_length conf < dimindex (:α) ∧
    shift (dimindex (:α)) < dimindex (:α) ∧ 2 < dimindex (:α) ∧ conf.len_size ≠ 0 ∧ conf.len_size + 2 < dimindex (:α) ∧
    (∀w. w ≪ shift (dimindex (:α)) = w * bytes_in_word) ∧ FLOOKUP s.store CurrHeap = SOME (Word old) ∧ s.use_store ∧ s.memory = m ∧ s.mdomain = dm ∧
    (tt = 0w ⇔ pbx = pb ∧ pax = pa) ∧ Temp 0w ∈ FDOM ... .store ∧ ... 1w ∈ ... ... ∧ ... ∈ ... ∧ ... ∧ ... ⇒
    ∃ck r0 r1 r2 r5 r6 r7 r8 t0 t1 t4 t5 t6.
      evaluate (word_gen_gc_move_loop_code aw conf,s with clock := s.clock + ck) =
      (NONE,
       s with
       <|memory := m1; store := s.store |++ [(Temp 0w,t0); (Temp 1w,t1); (Temp 2w,Word pb1); (Temp 3w,Word ib1); (Temp 4w,t4); (Temp 5w,t5); (... 6w,t6)];
         regs := s.regs |++ [(0,r0); (1,r1); (2,r2); (3,Word pa1); (4,Word i1); (5,r5); (... ,... ); ... ; ... ]|>) -/
theorem word_gen_gc_move_loop_code_thm {β γ α : Type} (conf : config) (c1 : Prop) (aw : arch_width) (k : Nat) (pax : word α) (i : word α) (pa : word α) (ib : word α) (pb : word α) (pbx : word α) (old : word α) (m : word α → word_loc α) (dm : word α → Prop) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α) (tt : word α) (s : state α γ β) :
    word_gen_gc_move_loop conf k (pax, i, pa, ib, pb, pbx, old, m, dm) = (i1, pa1, ib1, pb1, m1, True) ∧
        shift_length conf < dimindex α ∧
          word_shift (dimindex α) < dimindex α ∧
            2 < dimindex α ∧
              ¬data_to_word.recordtype.config.seldef.len_size conf = 0 ∧
                data_to_word.recordtype.config.seldef.len_size conf + 2 < dimindex α ∧
                  (∀ (w : word α), word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) ∧
                    FLOOKUP (state.store s) CurrHeap = some (Word old) ∧
                      state.use_store s = true ∧
                        state.memory s = m ∧
                          state.mdomain s = dm ∧
                            (tt = n2w 0) = (pbx = pb ∧ pax = pa) ∧
                              IN (Temp (n2w 0)) (FDOM (state.store s)) ∧
                                IN (Temp (n2w 1)) (FDOM (state.store s)) ∧
                                  IN (Temp (n2w 5)) (FDOM (state.store s)) ∧
                                    IN (Temp (n2w 6)) (FDOM (state.store s)) ∧
                                      FLOOKUP (state.store s) (Temp (n2w 2)) = some (Word pb) ∧
                                        FLOOKUP (state.store s) (Temp (n2w 3)) = some (Word ib) ∧
                                          FLOOKUP (state.store s) (Temp (n2w 4)) = some (Word pbx) ∧
                                            IN 0 (FDOM (state.regs s)) ∧
                                              get_var 1 s = some (Word pbx) ∧
                                                get_var 2 s = some (Word pb) ∧
                                                  get_var 3 s = some (Word pa) ∧
                                                    get_var 4 s = some (Word i) ∧
                                                      get_var 7 s = some (Word tt) ∧
                                                        get_var 8 s = some (Word pax) ∧
                                                          IN 5 (FDOM (state.regs s)) ∧
                                                            IN 6 (FDOM (state.regs s)) ∧
                                                              c1 ∧ arch_width_bits aw = dimindex α →
      ∃ ck r0 r1 r2 r5 r6 r7 r8 t0 t1 t4 t5 t6,
        evaluate (word_gen_gc_move_loop_code aw conf, { s with clock := state.clock s + ck }) =
          (none,
            { s with
              regs :=
                FUPDATE_LIST (state.regs s)
                  [(0, r0), (1, r1), (2, r2), (3, Word pa1), (4, Word i1), (5, r5), (6, r6), (7, r7), (8, r8)],
              store :=
                FUPDATE_LIST (state.store s)
                  [(Temp (n2w 0), t0), (Temp (n2w 1), t1), (Temp (n2w 2), Word pb1), (Temp (n2w 3), Word ib1),
                    (Temp (n2w 4), t4), (Temp (n2w 5), t5), (Temp (n2w 6), t6)],
              memory := m1 }) := by
  rintro ⟨h,hsh,hwsh,h2,hn,hl,hm,hc,hu,hmem,hd,hflag,t0,t1,t5,t6,t2,t3,t4,
    r0,r1,r2,r3,r4,r7,r8,r5,r6,_,haw⟩
  have data : Aux.M20PartF.DataCall α γ β aw conf old dm := by
    intro v a j p b d j' p' b' d' mem mem' he hh hr
    obtain ⟨k',x0,x1,x2,x5,x6,x7,y0,y1,hev⟩ :=
      word_gen_gc_move_data_code_thm conf aw (dimword α) a j p b d old mem dm True j' p' b' d' mem' v
        ⟨he,hsh,hwsh,h2,hn,hl,hm,hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3,
          hr.h0,hr.h1,hr.h2,hr.h3,hr.h4,hr.h5,haw⟩ hr.h6 hr.h7 ⟨hr.h8,trivial⟩
    exact ⟨x0,x1,x2,x5,x6,x7,y0,y1,rfl,k',hev⟩
  have refs : Aux.M20PartF.RefsCall α γ β aw conf old dm := by
    intro v a z j p b d a' j' p' b' d' mem mem' he hh hr h0 h4
    obtain ⟨k',x1,x2,x5,x6,x7,y0,y1,hev⟩ :=
      word_gen_gc_move_refs_code_thm conf aw (dimword α) a z a' j p b d old mem dm True j' p' b' d' mem' v
        ⟨he,hsh,hwsh,h2,hn,hl,hm,hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3,h4,
          h0,hr.h1,hr.h2,hr.h3,hr.h4,hr.h5,haw⟩ hr.h6 hr.h7 ⟨hr.h8,trivial⟩
    exact ⟨x1,x2,x5,x6,x7,y0,y1,rfl,k',hev⟩
  obtain ⟨x0,h0⟩ := Aux.M20PartF.in_dom r0
  obtain ⟨x5,h5⟩ := Aux.M20PartF.in_dom r5
  obtain ⟨x6,h6⟩ := Aux.M20PartF.in_dom r6
  obtain ⟨y0,g0⟩ := Aux.M20PartF.in_dom t0
  obtain ⟨y1,g1⟩ := Aux.M20PartF.in_dom t1
  obtain ⟨y5,g5⟩ := Aux.M20PartF.in_dom t5
  obtain ⟨y6,g6⟩ := Aux.M20PartF.in_dom t6
  let u : Aux.M20PartF.Scratch α := ⟨x0,x5,x6,y0,y1,y5,y6⟩
  have init : Aux.M20PartF.box s pax i pa ib pb pbx tt m u = s := by
    simp only [Aux.M20PartF.box,u,Aux.M20PartF.regs9_id h0 r1 r2 r3 r4 h5 h6 r7 r8,
      Aux.M20PartF.temps7_id g0 g1 t2 t3 t4 g5 g6,← hmem]
  obtain ⟨z,f,w,_,d,hev⟩ :=
    Aux.M20PartF.loop_run conf k pax i pa ib pb old m dm s pbx tt u i1 pa1 ib1 pb1 m1 aw hc hu hd data refs hflag h
  rw [init] at hev
  exact ⟨d,w.r0,Word z,Word pb1,w.r5,w.r6,Word f,Word pa1,w.t0,w.t1,Word z,w.t5,w.t6,hev⟩

/- HOL4: (-1w * w + v = 0w ⇔ w = v) ∧ (v + -1w * w = 0w ⇔ w = v) -/
theorem word_sub_0_eq {α : Type} (w : word α) (v : word α) :
    (word_add (word_mul (word_2comp (n2w 1)) w) v = n2w 0) = (w = v) ∧
      (word_add v (word_mul (word_2comp (n2w 1)) w) = n2w 0) = (w = v) := by
  change (-1 * w + v = 0) = _ ∧ (v + -1 * w = 0) = _
  rw [BitVec.neg_mul, show (1 : word α) * w = w from BitVec.one_mul w, BitVec.add_comm (-w), ← BitVec.sub_eq_add_neg]
  suffices (v - w = 0) = (w = v) from ⟨this,this⟩
  apply propext
  constructor
  · intro h
    have he := BitVec.sub_add_cancel v w
    simpa [h] using he
  · rintro rfl
    simp

/- HOL4: good_dimindex (:α) ⇒ (byte_aligned w ⇔ w && (if dimindex (:α) = 32 then 3w else 7w) = 0w) -/
theorem good_dimindex_byte_aligned_eq {α : Type} (w : word α) :
    good_dimindex α → byte_aligned w = (word_and w (if dimindex α = 32 then n2w 3 else n2w 7) = n2w 0) := by
  rintro (h | h)
  · rw [byte_aligned, h, if_pos rfl, show 32 / 8 = 2^2 by decide, Aux.M20PartF.log_two]
    exact Aux.M20PartF.mask w 2 (by omega)
  · rw [byte_aligned, h, if_neg (by decide), show 64 / 8 = 2^3 by decide, Aux.M20PartF.log_two]
    exact Aux.M20PartF.mask w 3 (by omega)

/- HOL4: arch_width_bits aw = dimindex (:α) ⇒ i2w (get_gen_size aw gs) = word_gen_size gs -/
theorem get_gen_size_word {α : Type} (aw : arch_width) (gs : List Nat) :
    arch_width_bits aw = dimindex α → (i2w (get_gen_size aw gs) : word α) = word_gen_size gs := by
  intro ha
  have hb : arch_bytes aw = dimindex α / 8 := by rw [← ha]; cases aw <;> rfl
  have neg : (i2w (-Int.ofNat (arch_bytes aw)) : word α) = -bytes_in_word := by
    have hp : 0 < Int.ofNat (arch_bytes aw) := by cases aw <;> decide
    rw [i2w, if_pos (by omega), Int.neg_neg, Aux.M20PartF.num_nat, hb]
    rfl
  cases gs with
  | nil => exact neg
  | cons x xs =>
    rw [get_gen_size, word_gen_size, dimword, ha, ← hb]
    split
    · rw [i2w, if_neg (show ¬Int.ofNat (arch_bytes aw * x) < 0 from Int.not_lt.mpr (Int.natCast_nonneg _)), Aux.M20PartF.num_nat, hb]
      exact BitVec.ofNat_mul _ _
    · exact neg

/- HOL4: evaluate (SetNewTrigger aw endh_reg ib_reg gen_sizes,s5) = (res,new_s) ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∀ib endh w.
    good_dimindex (:α) ∧ s5.use_store ∧ ALL_DISTINCT [1; 4; 7; ib_reg; endh_reg] ∧ FLOOKUP s5.regs ib_reg = SOME (Word ib) ∧
    FLOOKUP s5.regs endh_reg = SOME (Word endh) ∧ FLOOKUP s5.store AllocSize = SOME (Word w) ⇒
    ∃r7 r1 r4.
      res = NONE ∧ new_s = s5 with <|regs := s5.regs⟨4 ↦ r4; 7 ↦ r7; 1 ↦ r1⟩; store := s5.store⟨TriggerGC ↦ Word (ib + new_trig (endh − ib) w gen_sizes)⟩|> -/
theorem evaluate_SetNewTrigger {γ β α : Type} (aw : arch_width) (endh_reg : Nat) (ib_reg : Nat) (gen_sizes : List Nat) (s5 : state α β γ) (res : Option (result α)) (new_s : state α β γ) :
    evaluate (SetNewTrigger aw endh_reg ib_reg gen_sizes, s5) = (res, new_s) ∧ arch_width_bits aw = dimindex α →
      ∀ (ib endh w : word α),
        good_dimindex α ∧
            state.use_store s5 = true ∧
              ALL_DISTINCT [1, 4, 7, ib_reg, endh_reg] ∧
                FLOOKUP (state.regs s5) ib_reg = some (Word ib) ∧
                  FLOOKUP (state.regs s5) endh_reg = some (Word endh) ∧
                    FLOOKUP (state.store s5) AllocSize = some (Word w) →
          ∃ r7 r1 r4,
            res = none ∧
              new_s =
                { s5 with
                  regs := FUPDATE (FUPDATE (FUPDATE (state.regs s5) (1, r1)) (7, r7)) (4, r4),
                  store :=
                    FUPDATE (state.store s5) (TriggerGC, Word (word_add ib (new_trig (word_sub endh ib) w gen_sizes))) } := by
  rintro ⟨he,hw⟩ ib endh w ⟨hd,hu,ha,hb,hend,hal⟩
  have hm : byte_aligned w = (w &&& n2w (arch_bytes aw - 1) = n2w 0) := by
    have hi : (if dimindex α = 32 then n2w 3 else n2w 7 : word α) = n2w (arch_bytes aw - 1) := by
      cases aw <;> simp only [arch_width_bits] at hw <;> split <;> first | rfl | omega
    rw [good_dimindex_byte_aligned_eq w hd, hi]
  obtain ⟨x,y,z,hev⟩ := Aux.M20PartF.trigger aw endh_reg ib_reg gen_sizes s5 ib endh w hu ha hb hend hal
    (get_gen_size_word aw gen_sizes hw) hm
  rw [he] at hev
  exact ⟨x,y,z,Prod.mk.inj hev⟩

/- HOL4: alloc w s = (r,t) ∧ r ≠ SOME Error ∧ s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = Generational gen_sizes ∧
  LENGTH s.bitmaps < dimword (:α) − 1 ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP l 0 = SOME ret ∧
  FLOOKUP l 1 = SOME (Word w) ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck l2.
    evaluate
      (word_gc_code aw conf,
       s with
       <|use_store := T; use_stack := T; use_alloc := F; clock := s.clock + ck; regs := l; gc_fun := anything;
         [HOL4 proof text removed]
    (r,
     t with
     <|use_store := T; use_stack := T; use_alloc := F; code := fromAList (compile aw c (toAList s.code)); regs := l2;
       gc_fun := anything|>) ∧ (r ≠ NONE ⇒ r = SOME (Halt (Word 1w))) ∧ t.regs ⊑ l2 ∧
    (r = NONE ⇒ FLOOKUP l2 0 = SOME ret) -/
theorem alloc_correct_lemma_Generational {α β γ : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (conf : config) (gen_sizes : List Nat) (l : fmap Nat (word_loc α)) (ret : word_loc α) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (c : config) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun conf ∧
            data_to_word.recordtype.config.seldef.gc_kind conf = Generational gen_sizes ∧
              LENGTH (state.bitmaps s) < dimword α - 1 ∧
                LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                  FLOOKUP l 0 = some ret ∧ FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (word_gc_code aw conf,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          (¬r = none → r = some (result.Halt (Word (n2w 1)))) ∧
            SUBMAP (state.regs t) l2 ∧ (r = none → FLOOKUP l2 0 = some ret) := by
  set_option maxHeartbeats 2200000 in
  set_option maxRecDepth 4000 in
  open Aux.M20PartF in
  exact by
    have rules (b : Base α γ β) : Rules b := by
      have h2 := bits_gt b
      have hm := shift_mul b
      have hw := shift_lt b
      have trigger (j : Nat) (hd : ALL_DISTINCT [1,4,7,3,j]) : Trigger b j := by
        intro v p endh hu h3 hj ha
        cases he : evaluate (SetNewTrigger b.aw j 3 b.gens,v) with
        | mk res z =>
          obtain ⟨r7,r1,r4,rfl,rfl⟩ := evaluate_SetNewTrigger b.aw j 3 b.gens v res z
            ⟨he,b.ha⟩ p endh b.w ⟨b.hd,hu,hd,h3,hj,ha⟩
          exact ⟨r7,r1,r4,rfl,0,he⟩
      refine ⟨?_,?_,?_,?_,?_,?_,trigger 2 (by simp [ALL_DISTINCT]),trigger 8 (by simp [ALL_DISTINCT])⟩
      · intro g i p ib pb m he v h a
        obtain ⟨d,x0,x1,x2,x6,t0,t1,ev⟩ := word_gen_gc_move_code_thm b.c (Word b.glob) (n2w 0)
          b.other (lenW b) (b.other+b.len) b.cur b.s.memory b.s.mdomain (Word g) i p ib pb m v b.aw
          ⟨he,b.hsh,hw,h2,b.hn,hm,h.curr,h.use,h.mem,h.dom,a.r0,a.r1,a.r2,a.r3,a.r4,a.r5,
            h.h0,h.h1,h.h2,h.h3,a.r1,a.r2,a.r6,b.ha⟩
        exact ⟨x0,x1,x2,x6,t0,t1,rfl,d,ev⟩
      · intro g i p m he v h a
        obtain ⟨d,x0,x1,x2,x6,ev⟩ := word_gen_gc_partial_move_code_thm b.c (Word b.glob)
          (gsW b) b.other b.cur b.s.memory b.s.mdomain b.gs (b.endh-b.cur) (Word g) i p m v b.aw
          ⟨he,b.hsh,hw,h2,b.hn,hm,h.curr,h.use,h.mem,h.dom,b.hd,a.r0,a.r1,a.r2,a.r3,a.r4,a.r5,
            h.h0,h.h1,a.r1,a.r2,a.r6,b.ha⟩
        exact ⟨x0,x1,x2,x6,rfl,d,ev⟩
      · intro i p ib pb j q jb qb m n he v tt h a hf t4 t5 t6 r1 r2 r7
        obtain ⟨d,x0,x1,x2,x5,x6,x7,x8,u0,u1,u4,u5,u6,ev⟩ :=
          word_gen_gc_move_loop_code_thm b.c True b.aw (w2n (lenW b))
            b.other i p ib pb (b.other+b.len) b.cur m b.s.mdomain j q jb qb n tt v
            ⟨he,b.hsh,hw,h2,b.hn,b.hn',hm,h.curr,h.use,h.mem,h.dom,hf,h.h0,h.h1,t5,t6,h.h2,h.h3,t4,
              a.h0,r1,r2,a.h3,a.h4,r7,a.h8,a.h5,a.h6,trivial,b.ha⟩
        exact ⟨x0,x1,x2,x5,x6,x7,x8,u0,u1,u4,u5,u6,rfl,d,ev⟩
      · intro i p j q m n he v h a h9
        obtain ⟨d,x0,x1,x2,x5,x6,x7,x8,x9,ev⟩ := word_gen_gc_partial_move_ref_list_code_thm
          b.c b.gs (b.endh-b.cur) b.aw (dimword α) (b.cur+b.len) b.endh () i p () () b.cur m
          b.s.mdomain () j q () () n v
          ⟨he,b.hsh,hw,h2,b.hn,b.hn',b.hd,hm,h.curr,h.use,h.mem,h.dom,h.h0,h.h1,
            a.h0,a.h1,a.h2,a.h3,a.h4,a.h5,a.h6,a.h7,a.h8,h9,b.ha⟩
        exact ⟨x0,x1,x2,x5,x6,x7,x8,x9,rfl,d,ev⟩
      · intro i p j q m n he v h a
        obtain ⟨d,x0,x1,x2,x5,x6,x7,_,_,ev⟩ :=
          word_gen_gc_partial_move_data_code_thm (ε := Unit) (δ := Unit) b.c b.gs (b.endh-b.cur)
            b.aw (dimword α) b.other i p b.cur m b.s.mdomain True j q n v
            ⟨he,b.hsh,hw,h2,b.hn,b.hn',hm,h.curr,h.use,h.mem,h.dom,b.hd,h.h0,h.h1,
              a.h0,a.h1,a.h2,a.h3,a.h4,a.h5,b.ha⟩ a.h6 a.h7 ⟨a.h8,trivial⟩
        exact ⟨x0,x1,x2,x5,x6,x7,rfl,d,ev⟩
      · intro p q m n w' he v hmem hd h0 h1 h2' h3
        obtain ⟨x1,ev⟩ := memcpy_code_thm_2 b.aw w' b.other (b.cur+b.gs) m b.s.mdomain q n v
          ⟨he,hmem,hd,h0,h1,h2',h3,b.ha⟩
        exact ⟨x1,rfl,w2n w',ev⟩
    have rootsF (b : Base α γ β) (i p ib pb j q jb qb : word α)
        (m n : word α → word_loc α) (ws : List (word_loc α))
        (he : word_gen_gc_move_roots_bitmaps b.c
          (b.stack,b.s.bitmaps,i,p,ib,pb,b.cur,m,b.s.mdomain) =
            (ws,j,q,jb,qb,n,True)) : RootsFull b i p ib pb j q jb qb m n ws := by
      intro v h hr
      have a := hr.ready
      obtain ⟨d,x0,x1,x2,x5,x6,x7,x8,_,t0,t1,ev⟩ :=
        word_gen_gc_move_roots_bitmaps_code_thm (φ := Unit) b.c b.stack
          b.init b.aw b.s.bitmaps v i p ib pb b.cur m b.s.mdomain () ws () j q jb qb n []
          ⟨he,b.hb,b.hd,b.hsh,shift_lt b,bits_gt b,b.hn,b.hd,shift_mul b,h.curr,h.use,h.mem,h.dom,
            hr.bitmaps,hr.use,a.h0,a.h1,a.h2,a.h3,a.h4,a.h5,a.h6,a.h7,
            by simpa [LENGTH,word_mul,n2w] using a.h8,hr.r9,h.h0,h.h1,h.h2,h.h3,
            by simp only [hr.stack,b.hstack,APPEND,List.append_nil],
            hr.space.trans b.hspace,by rw [hr.stack]; exact b.hlen,b.ha⟩
      simp only [APPEND,List.append_nil] at ev
      exact ⟨x0,x1,x2,x5,x6,x7,x8,t0,t1,rfl,d,ev⟩
    have rootsY (b : Base α γ β) (i p j q : word α)
        (m n : word α → word_loc α) (ws : List (word_loc α))
        (he : word_gen_gc_partial_move_roots_bitmaps b.c
          (b.stack,b.s.bitmaps,i,p,b.cur,m,b.s.mdomain,b.gs,b.endh-b.cur) =
            (ws,j,q,n,True)) : RootsYoung b i p j q m n ws := by
      intro v h hr
      have a := hr.ready
      obtain ⟨d,x0,x1,x2,x5,x6,x7,x8,_,ev⟩ :=
        word_gen_gc_partial_move_roots_bitmaps_code_thm (φ := Unit) b.c b.stack b.gs (b.endh-b.cur)
          b.init b.aw b.s.bitmaps v i p b.cur m b.s.mdomain () ws () j q n []
          ⟨he,b.hb,b.hd,b.hsh,shift_lt b,bits_gt b,b.hn,b.hd,shift_mul b,h.curr,h.use,h.mem,h.dom,
            hr.bitmaps,hr.use,a.h0,a.h1,a.h2,a.h3,a.h4,a.h5,a.h6,a.h7,
            by simpa [LENGTH,word_mul,n2w] using a.h8,hr.r9,h.h0,h.h1,
            by simp only [hr.stack,b.hstack,APPEND,List.append_nil],
            hr.space.trans b.hspace,by rw [hr.stack]; exact b.hlen,b.ha⟩
      simp only [APPEND,List.append_nil] at ev
      exact ⟨x0,x1,x2,x5,x6,x7,x8,rfl,d,ev⟩
    rintro ⟨ha,hn,hf,hk,hbm,hstack,h0,h1,haw⟩
    obtain ⟨v,hv,ha',hne⟩ := split_alloc w s t r ha hn
    let u := {s with
      regs := l, gc_fun := anything, use_store := true, use_stack := true,
      use_alloc := false, code := fromAList (compile aw c (toAList s.code))}
    have hpost := after_overlay u v t r ha'
    suffices goal : Goal (word_gc_code aw conf) u ret (overlay u v) by
      simpa only [K,decide_true,decide_false,overlay,u] using goal r (overlay u t) hpost hn
    rw [gc_thm_2 (stackSem.set_store AllocSize (Word w) s) conf gen_sizes ⟨hf,hk⟩] at hv
    split at hv
    · contradiction
    split at hv
    · contradiction
    rename_i hnot
    have hgood : word_gc_fun_assum conf (FUPDATE s.store (AllocSize,Word w)) := not_not.mp hnot
    let b := setup u w ret aw conf gen_sizes h0 h1 rfl rfl haw hk hbm hstack hne hgood
    apply select_gc b
    simp only [stackSem.set_store,globalVal s w conf hgood,word_gen_gc_can_do_partial,allocVal] at hv
    split at hv
    · rename_i hsel
      rw [if_pos (show b.gens ≠ [] ∧ word_ls b.w (b.endh-b.trig) from hsel)]
      generalize hm : word_gen_gc_partial_move conf _ = first at hv
      obtain ⟨g,i,p,m,c1⟩ := first
      simp only at hv
      generalize hr : word_gen_gc_partial_move_roots_bitmaps conf _ = roots at hv
      obtain ⟨ws,j,q,n,c2⟩ := roots
      simp only at hv
      generalize hrf : word_gen_gc_partial_move_ref_list _ conf _ = refs at hv
      obtain ⟨k,z,o,c3⟩ := refs
      simp only at hv
      generalize hd : word_gen_gc_partial_move_data conf _ _ = data at hv
      obtain ⟨a,y,d,c4⟩ := data
      simp only at hv
      generalize hcp : memcpy _ _ _ _ _ = copied at hv
      obtain ⟨x,e,c5⟩ := copied
      simp only at hv
      split at hv
      · rename_i hc
        obtain ⟨_,hc3,hc4,hc5,_,hc6⟩ := hc
        rw [eq_true hc3] at hrf
        rw [eq_true hc4] at hd
        rw [eq_true hc5] at hcp
        have hc12 := word_gen_gc_partial_move_ref_list_ok _ _ _ _ _ _ _ _ _ _ conf (c1 ∧ c2) k z o hrf
        rw [eq_true hc12.1] at hm
        rw [eq_true hc12.2] at hr
        rw [eq_true hc12] at hrf
        obtain ⟨g',rfl⟩ := word_move_young hm
        cases hv
        exact collectY b (rules b) g' i p j q k z a y x m n o d e ws hm
          (rootsY b i p j q m n ws hr) hrf hd hcp hc6
      · contradiction
    · rename_i hsel
      rw [if_neg (show ¬(b.gens ≠ [] ∧ word_ls b.w (b.endh-b.trig)) from hsel)]
      generalize hm : word_gen_gc_move conf _ = first at hv
      obtain ⟨g,i,p,ib,pb,m,c1⟩ := first
      simp only at hv
      generalize hr : word_gen_gc_move_roots_bitmaps conf _ = roots at hv
      obtain ⟨ws,j,q,jb,qb,n,c2⟩ := roots
      simp only at hv
      generalize hl : word_gen_gc_move_loop conf _ _ = last at hv
      obtain ⟨k,z,kb,zb,o,c3⟩ := last
      simp only at hv
      split at hv
      · rename_i hc
        obtain ⟨_,hc1,hc2,hc3⟩ := hc
        rw [eq_true hc1] at hm
        rw [eq_true hc2] at hr
        rw [eq_true hc3] at hl
        obtain ⟨g',rfl⟩ := word_move hm
        cases hv
        exact collectF b (rules b) g' i p ib pb j q jb qb k z kb zb m n o ws hm
          (rootsF b i p ib pb j q jb qb m n ws hr) hl
      · contradiction

/- HOL4: ∀x ws q r x' q' q'' r''. filter_bitmap x ws = SOME (q,r) ∧ map_bitmap x (q ++ x') ws = SOME (q',q'',r'') ⇒ q'' = x' ∧ r = r'' ∧ ws = q' ++ r -/
theorem filter_bitmap_map_bitmap_IMP {α : Type} (x : List Prop) (ws : List α) (q : List α) (r : List α) (x' : List α) (q' : List α) (q'' : List α) (r'' : List α) :
    filter_bitmap (List.map (fun x => decide x) x) ws = some (q, r) ∧
        map_bitmap (List.map (fun x => decide x) x) (APPEND q x') ws = some (q', q'', r'') →
      q'' = x' ∧ r = r'' ∧ ws = APPEND q' r := by
  exact fun ⟨h₁,h₂⟩ => Aux.M20PartF.bitmap _ ws q r x' q' q'' r'' h₁ h₂

/- HOL4: ∀bs ys2 x1 x2. enc_stack bs ys2 = SOME x1 ∧ dec_stack bs x1 ys2 = SOME x2 ⇒ ys2 = x2 -/
theorem enc_dec_stack {β α : Type} (bs : List (word α)) (ys2 : List (word_loc β)) (x1 : List (word_loc β)) (x2 : List (word_loc β)) :
    enc_stack bs ys2 = some x1 ∧ dec_stack bs x1 ys2 = some x2 → ys2 = x2 := by
  exact fun ⟨he,hd⟩ => Aux.M20PartF.roundtrip bs _ _ _ _ he hd

/- HOL4: alloc w s = (r,t) ∧ r ≠ SOME Error ∧ s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = None ∧
  LENGTH s.bitmaps < dimword (:α) − 1 ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP l 0 = SOME ret ∧
  FLOOKUP l 1 = SOME (Word w) ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck l2.
    evaluate
      (word_gc_code aw conf,
       s with
       <|use_store := T; use_stack := T; use_alloc := F; clock := s.clock + ck; regs := l; gc_fun := anything;
         [HOL4 proof text removed]
    (r,
     t with
     <|use_store := T; use_stack := T; use_alloc := F; code := fromAList (compile aw c (toAList s.code)); regs := l2;
       gc_fun := anything|>) ∧ (r ≠ NONE ⇒ r = SOME (Halt (Word 1w))) ∧ t.regs ⊑ l2 ∧
    (r = NONE ⇒ FLOOKUP l2 0 = SOME ret) -/
theorem alloc_correct_lemma_None {α β γ : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (conf : config) (l : fmap Nat (word_loc α)) (ret : word_loc α) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (c : config) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun conf ∧
            data_to_word.recordtype.config.seldef.gc_kind conf = None ∧
              LENGTH (state.bitmaps s) < dimword α - 1 ∧
                LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                  FLOOKUP l 0 = some ret ∧ FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (word_gc_code aw conf,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          (¬r = none → r = some (result.Halt (Word (n2w 1)))) ∧
            SUBMAP (state.regs t) l2 ∧ (r = none → FLOOKUP l2 0 = some ret) := by
  rintro ⟨ha,he,hf,hk,_,_,h0,h1,_⟩
  obtain ⟨old,hc,heq⟩ := Aux.M20PartF.no_collection s t w r conf ha he hf hk
  let u := {s with
    regs := l, gc_fun := anything, use_stack := true, use_store := true, use_alloc := false,
    code := fromAList (compile aw c (toAList s.code))}
  have hev := Aux.M20PartF.no_gc_code aw conf u w old hk rfl h1 hc
  simp only [K,decide_true,decide_false]
  by_cases hw : w = n2w 0
  · simp only [if_pos hw] at heq hev
    cases heq
    exact ⟨0,FUPDATE l (2,Word old),hev,fun h => (h rfl).elim,
      Aux.M20PartF.empty_sub _, fun _ => by simp [Aux.M20PartF.lookup_update,h0]⟩
  · simp only [if_neg hw] at heq hev
    cases heq
    exact ⟨0,FEMPTY,hev,fun _ => rfl,Aux.M20PartF.empty_sub _,fun h => by contradiction⟩

/- HOL4: alloc w s = (r,t) ∧ r ≠ SOME Error ∧ s.gc_fun = word_gc_fun conf ∧ LENGTH s.bitmaps < dimword (:α) − 1 ∧
  LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP l 0 = SOME ret ∧ FLOOKUP l 1 = SOME (Word w) ∧
  arch_width_bits aw = dimindex (:α) ⇒
  ∃ck l2.
    evaluate
      (word_gc_code aw conf,
       s with
       <|use_store := T; use_stack := T; use_alloc := F; clock := s.clock + ck; regs := l; gc_fun := anything;
         [HOL4 proof text removed]
    (r,
     t with
     <|use_store := T; use_stack := T; use_alloc := F; code := fromAList (compile aw c (toAList s.code)); regs := l2;
       gc_fun := anything|>) ∧ (r ≠ NONE ⇒ r = SOME (Halt (Word 1w))) ∧ t.regs ⊑ l2 ∧
    (r = NONE ⇒ FLOOKUP l2 0 = SOME ret) -/
theorem alloc_correct_lemma {α β γ : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (conf : config) (l : fmap Nat (word_loc α)) (ret : word_loc α) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (c : config) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun conf ∧
            LENGTH (state.bitmaps s) < dimword α - 1 ∧
              LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                FLOOKUP l 0 = some ret ∧ FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (word_gc_code aw conf,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          (¬r = none → r = some (result.Halt (Word (n2w 1)))) ∧
            SUBMAP (state.regs t) l2 ∧ (r = none → FLOOKUP l2 0 = some ret) := by
  rintro ⟨ha,he,hg,hr⟩
  cases hk : data_to_word.recordtype.config.seldef.gc_kind conf with
  | None => exact alloc_correct_lemma_None w s r t conf l ret aw anything c ⟨ha,he,hg,hk,hr⟩
  | Simple => exact alloc_correct_lemma_Simple w s r t conf l ret aw anything c ⟨ha,he,hg,hk,hr⟩
  | Generational gs => exact alloc_correct_lemma_Generational w s r t conf gs l ret aw anything c ⟨ha,he,hg,hk,hr⟩

/- HOL4: alloc w s = (r,t) ∧ r ≠ SOME Error ∧ s.gc_fun = word_gc_fun c ∧ LENGTH s.bitmaps < dimword (:α) − 1 ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧
  FLOOKUP l 1 = SOME (Word w) ∧ arch_width_bits aw = dimindex (:α) ⇒
  ∃ck l2.
    evaluate
      (Call (SOME (Skip,0,n',m)) (INL gc_stub_location) NONE,
       s with
       <|use_store := T; use_stack := T; use_alloc := F; use_alloc := F; clock := s.clock + ck; regs := l; gc_fun := anything;
         code := fromAList (... ... (... ... ))|>) =
    (r,
     t with
     <|use_store := T; use_stack := T; use_alloc := F; use_alloc := F; code := fromAList (compile aw c (toAList s.code)); regs := l2; gc_fun := anything|>) ∧
    t.regs ⊑ l2 -/
theorem alloc_correct {β γ α : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (c : config) (l : fmap Nat (word_loc α)) (aw : arch_width) (n' : Nat) (m : Nat) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun c ∧
            LENGTH (state.bitmaps s) < dimword α - 1 ∧
              LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (Call (some (Skip, 0, n', m)) (Sum.inl gc_stub_location) none,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (decide (K False (state.use_alloc s = true)) = true)),
                  clock := state.clock s + ck, code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (decide (K False (state.use_alloc t = true)) = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          SUBMAP (state.regs t) l2 := by
  rintro ⟨ha,he,hg,hb,hl,h1,hw⟩
  let l' := FUPDATE l (0,wordSem.Loc n' m)
  have h0' : FLOOKUP l' 0 = some (wordSem.Loc n' m) := by simp [l',FUPDATE,FLOOKUP]
  have h1' : FLOOKUP l' 1 = some (Word w) := by simpa [l',FUPDATE,FLOOKUP] using h1
  obtain ⟨k,l2,hev,hr,hsub,hret⟩ :=
    alloc_correct_lemma w s r t c l' (wordSem.Loc n' m) aw anything c ⟨ha,he,hg,hb,hl,h0',h1',hw⟩
  refine ⟨k+1,l2,?_,hsub⟩
  simp only [K, decide_true, decide_false] at hev ⊢
  refine Aux.M20PartF.stub_call {s with
    regs := l, gc_fun := anything, use_stack := true,
    use_store := true, use_alloc := false, code := fromAList (compile aw c (toAList s.code))}
    {t with
      regs := l2, gc_fun := anything, use_stack := true, use_store := true, use_alloc := false,
      code := fromAList (compile aw c (toAList s.code))} (word_gc_code aw c) n' m k r ?_ ?_ hev hr hret
  · simp [find_code, compile, stack_alloc.stubs, Aux.lookup_fromAList, ALOOKUP]
  · change t.clock ≤ s.clock + k
    rw [Aux.M20PartF.alloc_clock ha]
    omega

/- HOL4: find_code dest regs s = SOME x ⇒ ∃k md. lookup k s = SOME (x,md) ∧ ∀c. find_code dest regs c = OPTION_MAP FST (lookup k c) -/
theorem find_code_IMP_lookup {γ δ α β : Type} (dest : Nat ⊕ α) (regs : fmap α (word_loc δ)) (s : spt (β × γ)) (x : β) :
    find_code dest regs s = some x →
      ∃ k md, lookup k s = some (x, md) ∧ ∀ (c : spt (β × γ)), find_code dest regs c = OPTION_MAP Prod.fst (lookup k c) := by
  have direct (k : Nat) (h : (lookup k s).map Prod.fst = some x) :
      ∃ md, lookup k s = some (x, md) := by
    obtain ⟨⟨a,b⟩, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨b, h₁⟩
  cases dest with
  | inl k =>
    intro h
    obtain ⟨md, hm⟩ := direct k h
    exact ⟨k, md, hm, fun c => by simp only [find_code]; cases lookup k c <;> rfl⟩
  | inr r =>
    simp only [find_code]
    split
    · rename_i k hk
      intro h
      obtain ⟨md, hm⟩ := direct k h
      exact ⟨k, md, hm, fun c => by cases lookup k c <;> rfl⟩
    · simp

/- HOL4: alloc c s = (r,t) ∧ s.gc_fun = word_gc_fun conf ∧ (∀w. r ≠ SOME (Halt w)) ⇒ LENGTH t.stack = LENGTH s.stack -/
theorem alloc_length_stack {α β γ : Type} (c : word α) (s : state α β γ) (r : Option (result α)) (t : state α β γ) (conf : config) :
    (alloc c s = (r, t) ∧ state.gc_fun s = word_gc_fun conf ∧ ∀ (w : word_loc α), ¬r = some (result.Halt w)) →
      LENGTH (state.stack t) = LENGTH (state.stack s) := by
  rintro ⟨ha,_,hn⟩
  unfold alloc at ha
  split at ha
  · cases ha; rfl
  · rename_i s₁ hg
    have hl := Aux.M20PartF.gc_len _ _ hg
    change s₁.stack.length = s.stack.length at hl
    split at ha
    · cases ha; exact hl
    split at ha <;> cases ha <;> first | exact hl | exact False.elim (hn _ rfl)

/- HOL4: r1 ⊑ r2 ∧ find_code dest r1 c = SOME x ⇒ find_code dest r2 c = SOME x -/
theorem find_code_regs_SUBMAP {α β γ δ : Type} (r1 : fmap α (word_loc β)) (r2 : fmap α (word_loc β)) (dest : Nat ⊕ α) (c : spt (γ × δ)) (x : γ) :
    SUBMAP r1 r2 ∧ find_code dest r1 c = some x → find_code dest r2 c = some x := by
  rintro ⟨h, hx⟩
  cases dest with
  | inl => exact hx
  | inr r =>
    simp only [find_code] at hx ⊢
    split at hx
    · rename_i k hk
      unfold FLOOKUP at hk
      have hr := h r (by simp [FDOM, hk])
      cases he : r2.look r <;> simp [FDOM, FAPPLY, he, hk] at hr
      simp [FLOOKUP, he, ← hr, hx]
    · contradiction

/- HOL4: ∀n p e. get_labels e ⊆ get_labels (FST (comp n p e)) -/
theorem get_labels_comp (n : Nat) (p : Nat) (e : prog) :
    SUBSET (get_labels e) (get_labels (Prod.fst (comp n p e))) := by
  exact Aux.M20PartF.labels n p e

/- HOL4: loc_check s.code (l1,l2) ∧ (∀k prog. lookup k s.code = SOME prog ⇒ k ≠ gc_stub_location) ⇒
  loc_check (fromAList (compile aw c (toAList s.code))) (l1,l2) -/
theorem loc_check_compile {α β γ : Type} (s : state α β γ) (l1 : Nat) (l2 : Nat) (aw : arch_width) (c : config) :
    (loc_check (state.code s) (l1, l2) ∧
        ∀ (k : Nat) (prog : prog × metadata), lookup k (state.code s) = some prog → ¬k = gc_stub_location) →
      loc_check (fromAList (compile aw c (toAList (state.code s)))) (l1, l2) := by
  rintro ⟨h,hn⟩
  have keep (k : Nat) (p : prog × metadata) (hk : lookup k s.code = some p) :
      lookup k (fromAList (compile aw c (toAList s.code))) =
        some ((comp k (next_lab p.1 2) p.1).1,p.2) := by
    rw [compile, stack_alloc.stubs, List.singleton_append, Aux.lookup_fromAList, ALOOKUP,
      if_neg (Ne.symm (hn k p hk))]
    apply Aux.M20PartF.compiled_lookup
    rwa [Aux.M12PartE.ALOOKUP_toAList]
  rcases h with ⟨hz,hd⟩ | ⟨k,e,he,hl⟩
  · obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hd
    exact Or.inl ⟨hz, (Aux.domain_iff _ _).mpr ⟨_, keep _ v hv⟩⟩
  · obtain ⟨⟨q,md⟩,hq,rfl⟩ := Option.map_eq_some_iff.mp he
    exact Or.inr ⟨_,_, Option.map_eq_some_iff.mpr ⟨_,keep k _ hq,rfl⟩, get_labels_comp _ _ q _ hl⟩

/- HOL4: A ⊑ B ⇒ A \\ c ⊑ B \\ c -/
theorem SUBMAP_DOMSUB_both {β α : Type} [Nonempty β] (A : fmap α β) (B : fmap α β) (c : α) :
    SUBMAP A B → SUBMAP (fdomsub A c) (fdomsub B c) := by
  intro h x
  specialize h x
  simp only [FDOM, FAPPLY, fdomsub, DRESTRICT] at *
  split <;> simp_all

/- HOL4: A ⊑ B ⇒ A⟨n ↦ v⟩ ⊑ B⟨n ↦ v⟩ -/
theorem SUBMAP_FUPDATE_both {β α : Type} [Nonempty β] (A : fmap α β) (B : fmap α β) (n : α) (v : β) :
    SUBMAP A B → SUBMAP (FUPDATE A (n, v)) (FUPDATE B (n, v)) := by
  intro h x
  specialize h x
  simp only [FDOM, FAPPLY, FUPDATE] at *
  split <;> simp_all

/- HOL4: inst i s = SOME t ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧
  LENGTH s.data_buffer.buffer + (LENGTH s.bitmaps + s.data_buffer.space_left) < dimword (:α) − 1 ∧ s.regs ⊑ regs ⇒
  ∃regs1.
    inst i
      (s with
       <|regs := regs; compile := compile_rest; compile_oracle := (I ## MAP prog_comp ## I) ∘ s.compile_oracle; gc_fun := anything; use_stack := T;
         use_store := T; use_alloc := F; code := fromAList (... ... c (toAList ... .code))|>) =
    SOME
      (t with
       <|regs := regs1; compile := compile_rest; compile_oracle := (I ## MAP prog_comp ## I) ∘ t.compile_oracle; gc_fun := anything; use_stack := T;
         use_store := T; use_alloc := F; code := fromAList (... ... c (toAList ... .code))|>) ∧ t.regs ⊑ regs1 ∧
    LENGTH t.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ LENGTH t.data_buffer.buffer + (LENGTH t.bitmaps + t.data_buffer.space_left) < dimword (:α) − 1 -/
theorem inst_correct {β γ α : Type} (i : asm.inst) (s : state α γ β) (t : state α γ β) (regs : fmap Nat (word_loc α)) (compile_rest : γ → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × γ)) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (aw : arch_width) (c : config) :
    stackSem.inst i s = some t ∧
        LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
          LENGTH (buffer.buffer (state.data_buffer s)) +
                (LENGTH (state.bitmaps s) + buffer.space_left (state.data_buffer s)) <
              dimword α - 1 ∧
            SUBMAP (state.regs s) regs →
      ∃ regs1,
        stackSem.inst i
              { s with
                regs := regs, compile := compile_rest,
                compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ state.compile_oracle s, gc_fun := anything,
                use_stack := decide (K True (state.use_stack s = true)),
                use_store := decide (K True (state.use_store s = true)),
                use_alloc := decide (K False (state.use_alloc s = true)),
                code := fromAList (compile aw c (toAList (state.code s))) } =
            some
              { t with
                regs := regs1, compile := compile_rest,
                compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ state.compile_oracle t, gc_fun := anything,
                use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code t))) } ∧
          SUBMAP (state.regs t) regs1 ∧
            LENGTH (state.stack t) * (dimindex α / 8) < dimword α ∧
              LENGTH (buffer.buffer (state.data_buffer t)) +
                  (LENGTH (state.bitmaps t) + buffer.space_left (state.data_buffer t)) <
                dimword α - 1 := by
  rintro ⟨hi,hs,hb,hr⟩
  obtain ⟨r',hi',hr'⟩ := Aux.M20PartF.grow_inst hr i hi
  refine ⟨r',?_,hr',?_⟩
  · let g := fun u : state α γ β => {u with
      compile := compile_rest,
      compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ u.compile_oracle,
      gc_fun := anything, use_stack := true, use_store := true, use_alloc := false,
      code := fromAList (compile aw c (toAList u.code))}
    simp only [K,decide_true,decide_false]
    change stackSem.inst i (g {s with regs := regs}) = some (g {t with regs := r'})
    rw [Aux.M13PartO.inst_upd g i _ rfl (fun _ => rfl), hi']
    rfl
  · obtain ⟨_,_,_,rfl⟩ := Aux.M13PartO.inst_frame hi
    exact ⟨hs,hb⟩

/- HOL4: ∀xs a y. ALOOKUP xs a = SOME y ⇒ ALOOKUP (MAP prog_comp xs) a = SOME (FST (comp a (next_lab (FST y) 2) (FST y)),SND y) -/
theorem ALOOKUP_prog_comp {α : Type} (xs : List (Nat × prog × α)) (a : Nat) (y : prog × α) :
    ALOOKUP xs a = some y →
      ALOOKUP (MAP prog_comp xs) a = some (Prod.fst (comp a (next_lab (Prod.fst y) 2) (Prod.fst y)), Prod.snd y) := by
  exact Aux.M20PartF.compiled_lookup xs a y

/- HOL4: lookup x s.code = SOME p ⇒
  lookup x (fromAList (MAP prog_comp (toAList s.code))) = SOME (FST (comp x (next_lab (FST p) 2) (FST p)),SND p) -/
theorem lookup_fromAList_prog_comp {α β γ : Type} (x : Nat) (s : state α β γ) (p : prog × metadata) :
    lookup x (state.code s) = some p →
      lookup x (fromAList (MAP prog_comp (toAList (state.code s)))) =
        some (Prod.fst (comp x (next_lab (Prod.fst p) 2) (Prod.fst p)), Prod.snd p) := by
  intro h
  rw [Aux.lookup_fromAList]
  apply ALOOKUP_prog_comp
  rwa [Aux.M12PartE.ALOOKUP_toAList]

/- HOL4: ∀p s r t m n c regs.
    evaluate (p,s) = (r,t) ∧ r ≠ SOME Error ∧ alloc_arg p ∧
    (∀k prog. lookup k s.code = SOME prog ⇒ k ≠ gc_stub_location ∧ alloc_arg (FST prog)) ∧
    (∀n k p md. MEM (k,p,md) (FST (SND (s.compile_oracle n))) ⇒ k ≠ gc_stub_location ∧ alloc_arg p) ∧
    s.gc_fun = word_gc_fun c ∧ s.use_alloc ∧ LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ s.regs ⊑ regs ∧
    s.use_stack ∧ LENGTH s.bitmaps + LENGTH s.data_buffer.buffer + s.data_buffer.space_left < dimword (:α) − 1 ∧
    s.compile = (λc. compile_rest c ∘ MAP prog_comp) ∧ arch_width_bits aw = dimindex (:α) ⇒
    ∃ck regs1.
      evaluate
        (FST (comp n m p),
         s with
         <|use_store := T; use_stack := T; use_alloc := F; clock := s.clock + ck; regs := regs; gc_fun := anything;
           compile_oracle := (I ## MAP prog_comp ## I) ∘ s.compile_oracle; compile := compile_rest;
           [HOL4 proof text removed]
      (r,
       t with
       <|use_store := T; use_stack := T; use_alloc := F; regs := regs1; gc_fun := anything;
         compile_oracle := (I ## MAP prog_comp ## I) ∘ t.compile_oracle; compile := compile_rest;
         code := fromAList (compile aw c (toAList t.code))|>) ∧ t.regs ⊑ regs1 ∧
      LENGTH t.bitmaps + LENGTH t.data_buffer.buffer + t.data_buffer.space_left < dimword (:α) − 1 ∧
      ((∀w. r ≠ SOME (Halt w)) ⇒ LENGTH t.stack * (dimindex (:α) DIV 8) < dimword (:α)) -/
theorem comp_correct {α β γ : Type} (compile_rest : γ → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × γ)) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (p : prog) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (m : Nat) (n : Nat) (c : config) (regs : fmap Nat (word_loc α)) :
    evaluate (p, s) = (r, t) ∧
        ¬r = some result.Error ∧
          alloc_arg p ∧
            (∀ (k : Nat) (prog : prog × metadata),
                lookup k (state.code s) = some prog → ¬k = gc_stub_location ∧ alloc_arg (Prod.fst prog)) ∧
              (∀ (n k : Nat) (p : prog) (md : metadata),
                  MEM (k, p, md) (Prod.fst (Prod.snd (state.compile_oracle s n))) →
                    ¬k = gc_stub_location ∧ alloc_arg p) ∧
                state.gc_fun s = word_gc_fun c ∧
                  state.use_alloc s = true ∧
                    LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                      SUBMAP (state.regs s) regs ∧
                        state.use_stack s = true ∧
                          LENGTH (state.bitmaps s) + LENGTH (buffer.buffer (state.data_buffer s)) +
                                buffer.space_left (state.data_buffer s) <
                              dimword α - 1 ∧
                            (state.compile s = fun c => compile_rest c ∘ MAP prog_comp) ∧
                              arch_width_bits aw = dimindex α →
      ∃ ck regs1,
        evaluate
              (Prod.fst (comp n m p),
                { s with
                  regs := regs, compile := compile_rest,
                  compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ state.compile_oracle s, gc_fun := anything,
                  use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := regs1, compile := compile_rest,
                compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ state.compile_oracle t, gc_fun := anything,
                use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code t))) }) ∧
          SUBMAP (state.regs t) regs1 ∧
            LENGTH (state.bitmaps t) + LENGTH (buffer.buffer (state.data_buffer t)) +
                  buffer.space_left (state.data_buffer t) <
                dimword α - 1 ∧
              ((∀ (w : word_loc α), ¬r = some (result.Halt w)) → LENGTH (state.stack t) * (dimindex α / 8) < dimword α) := by
  rintro ⟨he,hn,hp,hcode,hor,hgc,ha,hs,hsub,hu,hb,hcc,hw⟩
  let e : Aux.M20PartF.Params α γ := ⟨c,aw,compile_rest,anything⟩
  have halloc : Aux.M20PartF.AllocSim e β := by
    intro u v R w z j k ho h1 halloc hne
    have ht := Aux.M20PartF.ok_alloc ho halloc
    obtain ⟨_,_,hg,_,_,_,haw,hbm,hsl⟩ := ho
    have hlen : LENGTH u.bitmaps < dimword α - 1 := by
      change u.bitmaps.length < dimword α - 1
      omega
    obtain ⟨d,T,hev,hT⟩ := alloc_correct w (Aux.M20PartF.resetCC e u) z
      (Aux.M20PartF.resetCC e v) c R aw j k anything
      ⟨Aux.M20PartF.alloc_reset e halloc,hne,hg,hlen,hsl,h1,haw⟩
    obtain ⟨_,_,_,_,_,hc,_⟩ := stackProps.alloc_const _ _ _ _ halloc
    refine ⟨ht,T,d,hT,?_⟩
    simpa only [Aux.M20PartF.resetCC,Aux.M20PartF.transState,Aux.M20PartF.extra,e,
      K,decide_false,decide_true,hc] using hev
  have ho : Aux.M20PartF.OK e s := ⟨hcode,hor,hgc,ha,hu,hcc,hw,hb,hs⟩
  obtain ⟨ht,T,d,hT,hev⟩ := Aux.M20PartF.sim_comp halloc p s n m hp ho hsub he hn
  obtain ⟨_,_,_,_,_,_,_,hb',hs'⟩ := ht
  refine ⟨d,T,?_,hT,hb',fun _ => hs'⟩
  simp only [K,decide_true,decide_false]
  exact hev

/- HOL4: s with <|regs := s.regs; compile := cc; compile_oracle := oracle; gc_fun := anything; use_stack := T; use_store := T; use_alloc := F; clock := k; code := c|> =
  s with <|compile := cc; compile_oracle := oracle; gc_fun := anything; use_stack := T; use_store := T; use_alloc := F; clock := k; code := c|> -/
theorem with_same_regs_lemma {γ β α : Type} (s : state α β γ) (cc : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (oracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (k : Nat) (c : spt (prog × metadata)) :
    { s with
        regs := state.regs s, compile := cc, compile_oracle := oracle, gc_fun := anything,
        use_stack := decide (K True (state.use_stack s = true)), use_store := decide (K True (state.use_store s = true)),
        use_alloc := decide (K False (state.use_alloc s = true)), clock := k, code := c } =
      { s with
        compile := cc, compile_oracle := oracle, gc_fun := anything,
        use_stack := decide (K True (state.use_stack s = true)), use_store := decide (K True (state.use_store s = true)),
        use_alloc := decide (K False (state.use_alloc s = true)), clock := k, code := c } := by
  rfl

/- HOL4: (∀k prog. lookup k s.code = SOME prog ⇒ k ≠ gc_stub_location ∧ alloc_arg (FST prog)) ∧
  (∀n k p md. MEM (k,p,md) (FST (SND (s.compile_oracle n))) ⇒ k ≠ gc_stub_location ∧ alloc_arg p) ∧
  s.gc_fun = word_gc_fun c ∧
  LENGTH s.bitmaps + LENGTH s.data_buffer.buffer + s.data_buffer.space_left < dimword (:α) − 1 ∧
  LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ s.use_stack ∧ s.use_alloc ∧
  s.compile = (λc. compile_rest c ∘ MAP prog_comp) ∧ arch_width_bits aw = dimindex (:α) ∧ semantics start s ≠ Fail ⇒
  semantics start
    (s with
     <|code := fromAList (compile aw c (toAList s.code)); gc_fun := anything; compile := compile_rest;
       compile_oracle := (I ## MAP prog_comp ## I) ∘ s.compile_oracle; use_store := T; use_stack := T; use_alloc := F|>) =
  semantics start s -/
theorem compile_semantics {α β γ : Type} (s : state α γ β) (c : config) (compile_rest : γ → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × γ)) (aw : arch_width) (start : Nat) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) :
    (∀ (k : Nat) (prog : prog × metadata),
          lookup k (state.code s) = some prog → ¬k = gc_stub_location ∧ alloc_arg (Prod.fst prog)) ∧
        (∀ (n k : Nat) (p : prog) (md : metadata),
            MEM (k, p, md) (Prod.fst (Prod.snd (state.compile_oracle s n))) →
              ¬k = gc_stub_location ∧ alloc_arg p) ∧
          state.gc_fun s = word_gc_fun c ∧
            LENGTH (state.bitmaps s) + LENGTH (buffer.buffer (state.data_buffer s)) +
                  buffer.space_left (state.data_buffer s) <
                dimword α - 1 ∧
              LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                state.use_stack s = true ∧
                  state.use_alloc s = true ∧
                    (state.compile s = fun c => compile_rest c ∘ MAP prog_comp) ∧
                      arch_width_bits aw = dimindex α ∧ ¬semantics start s = Fail →
      semantics start
          { s with
            compile := compile_rest,
            compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ state.compile_oracle s, gc_fun := anything,
            use_stack := decide (K True (state.use_stack s = true)),
            use_store := decide (K True (state.use_store s = true)),
            use_alloc := decide (K False (state.use_alloc s = true)),
            code := fromAList (compile aw c (toAList (state.code s))) } =
        semantics start s := by
  rintro ⟨hc,ho,hg,hb,hl,hs,ha,hcomp,hw,hf⟩
  apply Aux.M20PartF.sim_semantics start s _ hf
  intro k hn
  let p := Call none (Sum.inl start) none
  let u := {s with clock := k}
  obtain ⟨r,t,he⟩ : ∃ r t, evaluate (p,u) = (r,t) := ⟨_,_,rfl⟩
  have hr : r ≠ some result.Error := by
    change (evaluate (p,u)).1 ≠ _ at hn
    rwa [he] at hn
  obtain ⟨d,regs,hev,_⟩ := comp_correct compile_rest aw anything p u r t 0 0 c s.regs
    ⟨he,hr,by simp [p,alloc_arg],hc,ho,hg,ha,hl,fun _ h => ⟨h,rfl⟩,hs,hb,hcomp,hw⟩
  refine ⟨d,?_⟩
  simp only [u,p,comp] at he hev
  simp only [Aux.M20PartF.obs,he,hev]

/- HOL4: prog_comp = (λ(n,p,md). (n,FST (comp n (next_lab p 2) p),md)) -/
theorem prog_comp_lambda {α : Type} :
    (prog_comp : Nat × prog × α → Nat × prog × α) = fun (n, (p, md)) => (n, Prod.fst (comp n (next_lab p 2) p), md) := by
  rfl

/- HOL4: (∀k prog. ALOOKUP code k = SOME prog ⇒ k ≠ gc_stub_location ∧ alloc_arg (FST prog)) ∧
  (∀n k p md. MEM (k,p,md) (FST (SND (oracle n))) ⇒ k ≠ gc_stub_location ∧ alloc_arg p) ∧ s.use_stack ∧ s.use_store ∧
  ¬s.use_alloc ∧ s.code = fromAList (compile aw c code) ∧ s.compile_oracle = (I ## MAP prog_comp ## I) ∘ oracle ∧
  LENGTH s.bitmaps + LENGTH s.data_buffer.buffer + s.data_buffer.space_left < dimword (:α) − 1 ∧
  LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ ALL_DISTINCT (MAP FST code) ∧
  arch_width_bits aw = dimindex (:α) ∧ semantics start (make_init c (fromAList code) oracle s) ≠ Fail ⇒
  semantics start s = semantics start (make_init c (fromAList code) oracle s) -/
theorem make_init_semantics {α γ ffi : Type} (code : List (Nat × prog × metadata)) (oracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) (aw : arch_width) (c : config) (start : Nat) :
    (∀ (k : Nat) (prog : prog × metadata),
          ALOOKUP code k = some prog → ¬k = gc_stub_location ∧ alloc_arg (Prod.fst prog)) ∧
        (∀ (n k : Nat) (p : prog) (md : metadata),
            MEM (k, p, md) (Prod.fst (Prod.snd (oracle n))) → ¬k = gc_stub_location ∧ alloc_arg p) ∧
          state.use_stack s = true ∧
            state.use_store s = true ∧
              ¬state.use_alloc s = true ∧
                state.code s = fromAList (compile aw c code) ∧
                  state.compile_oracle s = PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ oracle ∧
                    LENGTH (state.bitmaps s) + LENGTH (buffer.buffer (state.data_buffer s)) +
                          buffer.space_left (state.data_buffer s) <
                        dimword α - 1 ∧
                      LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                        ALL_DISTINCT (MAP Prod.fst code) ∧
                          arch_width_bits aw = dimindex α ∧
                            ¬semantics start (make_init c (fromAList code) oracle s) = Fail →
      semantics start s = semantics start (make_init c (fromAList code) oracle s) := by
  rintro ⟨hc,ho,hst,hs,ha,hcode,hor,hb,hl,_,hw,hf⟩
  have h := compile_semantics (make_init c (fromAList code) oracle s) c s.compile aw start s.gc_fun
    ⟨fun k p hk => hc k p (by rw [← Aux.lookup_fromAList]; exact hk),
     ho, rfl, hb, hl, by simp [make_init,K], by simp [make_init,K], rfl, hw, hf⟩
  have ha' : s.use_alloc = false := Bool.eq_false_iff.mpr ha
  simp only [make_init, Aux.M20PartF.compile_code, ← hcode, ← hor, K, decide_true, decide_false] at h ⊢
  refine Eq.trans ?_ h
  apply congrArg (semantics start)
  change {s with use_stack := s.use_stack, use_store := s.use_store, use_alloc := s.use_alloc} =
    {s with use_stack := true, use_store := true, use_alloc := false}
  cases s
  simp only at hst hs ha'
  rw [hst, hs, ha']

/- HOL4: ∀q aux. next_lab q aux = MAX aux (next_lab q 0) -/
theorem next_lab_EQ_MAX (q : prog) (aux : Nat) : next_lab q aux = MAX aux (next_lab q 0) := by
  rw [Aux.M20PartF.max_eq]
  exact Aux.M20PartF.lab_max q aux aux

/- HOL4: MAX n (MAX n m) = MAX n m -/
theorem MAX_SIMP (n : Nat) (m : Nat) : MAX n (MAX n m) = MAX n m := by
  simp only [Aux.M20PartF.max_eq]
  omega

/- HOL4: ∀p. next_lab p 2 =
      case p of
        Skip => 2
      | Inst v66 => 2
      | Get v67 v68 => 2
      | Set v69 v70 => 2
      | OpCurrHeap v71 v72 v73 => 2
      | Call NONE v75 NONE => 2
      | Call NONE v75 (SOME (v138,v142,l2)) => MAX (l2 + 2) 2
      | Call (SOME (p',v150,v154,l2')) v75 NONE => MAX (next_lab p' 2) (l2' + 2)
      | Call (SOME (p',v150,v154,l2')) v75 (SOME (p'',v164,l3)) =>
        MAX (MAX (next_lab p' 2) (next_lab p'' 2)) (MAX l2' l3 + 2)
      | Seq p1 p2 => MAX (next_lab p1 2) (next_lab p2 2)
      | If v79 v80 v81 p1' p2' => MAX (next_lab p1' 2) (next_lab p2' 2)
      | Loop p => next_lab p 2
      | JumpLower v85 v86 v87 => 2
      | Alloc v88 => 2
      | StoreConsts v89 v90 v91 => 2
      | Raise v92 => 2
      | Return v93 => 2
      | Break v94 => 2
      | Continue v95 => 2
      | FFI v96 v97 v98 v99 v100 v101 => 2
      | Tick => 2
      | LocValue v102 v103 v104 => 2
      | Install v105 v106 v107 v108 v109 v110 => 2
      | ShMemOp v111 v112 v113 => 2
      | DataBufferWrite v114 v115 => 2
      | RawCall v116 => 2
      | StackAlloc v117 => 2
      | StackFree v118 => 2
      | StackStore v119 v120 => 2
      | StackStoreAny v121 v122 => 2
      | StackLoad v123 v124 => 2
      | StackLoadAny v125 v126 => 2
      | StackGetSize v127 => 2
      | StackSetSize v128 => 2
      | BitmapLoad v129 v130 => 2
      | Halt v131 => 2 -/
theorem next_lab_thm (p : prog) :
    next_lab p 2 =
      match p with
      | .Call v74 _ v76 =>
        (match v74 with
        | none =>
          (match v76 with
          | none => 2
          | some v135 =>
            match v135 with
            | (_, v139) =>
              match v139 with
              | (_, l2) => MAX (l2 + 2) 2)
        | some v133 =>
          match v133 with
          | (p', v147) =>
            match v147 with
            | (_, v151) =>
              match v151 with
              | (_, l2') =>
                match v76 with
                | none => MAX (next_lab p' 2) (l2' + 2)
                | some v157 =>
                  match v157 with
                  | (p'', v161) =>
                    match v161 with
                    | (_, l3) => MAX (MAX (next_lab p' 2) (next_lab p'' 2)) (MAX l2' l3 + 2))
      | .Seq p1 p2 => MAX (next_lab p1 2) (next_lab p2 2)
      | .If _ _ _ p1' p2' => MAX (next_lab p1' 2) (next_lab p2' 2)
      | .Loop p => next_lab p 2
      | _ => 2 := by
  cases p <;> try rfl
  case Call ret dest exc =>
    rcases ret with _ | ⟨q,r,l1,l2⟩ <;> rcases exc with _ | ⟨q',k1,k2⟩ <;> simp only [next_lab]
    · simp only [Aux.M20PartF.max_eq]; omega
    · rw [next_lab_EQ_MAX q, next_lab_EQ_MAX q 2]
      simp only [Aux.M20PartF.max_eq]; omega
    · rw [next_lab_EQ_MAX q, next_lab_EQ_MAX q 2, next_lab_EQ_MAX q', next_lab_EQ_MAX q' 2]
      simp only [Aux.M20PartF.max_eq]; omega
  all_goals
    simp only [next_lab]
    rw [next_lab_EQ_MAX _ (next_lab _ _), next_lab_EQ_MAX _ 2, next_lab_EQ_MAX _ 2]
    simp only [Aux.M20PartF.max_eq]
    omega

/- HOL4: ∀p aux e. MEM e (extract_labels p) ⇒ SND e < next_lab p 2 -/
theorem extract_labels_next_lab (p : prog) (aux : Nat) (e : Nat × Nat) :
    MEM e (extract_labels p) → Prod.snd e < next_lab p 2 := by
  exact Aux.M20PartF.extract_bound p aux e

/- HOL4: ∀n nl p aux.
    EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p) ∧ next_lab p 2 ≤ nl ⇒
    (let
       (cp,nl') = comp n nl p
     in
       EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels cp) ∧ ALL_DISTINCT (extract_labels cp) ∧
       (∀lab. MEM lab (extract_labels cp) ⇒ MEM lab (extract_labels p) ∨ nl ≤ SND lab ∧ SND lab < nl') ∧ nl ≤ nl') -/
theorem stack_alloc_lab_pres {α : Type} (n : Nat) (nl : Nat) (p : prog) (aux : α) :
    EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (extract_labels p) ∧
        ALL_DISTINCT (extract_labels p) ∧ next_lab p 2 ≤ nl →
      let (cp, nl') := comp n nl p;
      EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (extract_labels cp) ∧
        ALL_DISTINCT (extract_labels cp) ∧
          (∀ (lab : Nat × Nat),
              MEM lab (extract_labels cp) →
                MEM lab (extract_labels p) ∨ nl ≤ Prod.snd lab ∧ Prod.snd lab < nl') ∧
            nl ≤ nl' := by
  rintro ⟨hv,hd,hl⟩
  rw [Aux.EVERY_iff] at hv
  rw [Aux.ALL_DISTINCT_iff] at hd
  have h2 : 2 ≤ nl := by rw [next_lab_EQ_MAX, Aux.M20PartF.max_eq] at hl; omega
  have h : Aux.M20PartF.valid n nl (extract_labels p) := by
    refine ⟨hd, fun x hx => ?_⟩
    have := hv x hx
    have := extract_labels_next_lab p 0 x hx
    exact ⟨(hv x hx).1, by omega, by omega⟩
  obtain ⟨⟨hd',hv'⟩,hf,hn⟩ := Aux.M20PartF.labels_preserved n nl p h2 h
  cases he : comp n nl p with
  | mk q m =>
    rw [he] at hd' hv' hf hn
    refine ⟨(Aux.EVERY_iff _ _).mpr ?_, (Aux.ALL_DISTINCT_iff _).mpr hd', ?_, hn⟩
    · rintro ⟨a,b⟩ hx
      have := hv' (a,b) hx
      simp only at this
      exact ⟨this.1,by omega,by omega⟩
    · intro x hx
      exact (hf x hx).imp_right (fun lo => ⟨lo,(hv' x hx).2.2⟩)

/- HOL4: ∀n m p.
    stack_asm_name c p ∧ stack_asm_remove c p ⇒
    (let (p',m') = comp n m p in stack_asm_name c p' ∧ stack_asm_remove c p') -/
theorem stack_alloc_comp_stack_asm_name (c : asm_config) (n : Nat) (m : Nat) (p : prog) :
    stack_asm_name c p ∧ stack_asm_remove c p →
      let (p', _) := comp n m p;
      stack_asm_name c p' ∧ stack_asm_remove c p' := by
  fun_induction comp n m p <;>
    simp_all only [stack_asm_name, stack_asm_remove] <;> grind

/- HOL4: EVERY (λ(n,p,md). stack_asm_name c p) prog ∧ EVERY (λ(n,p,md). stack_asm_remove c p) prog ∧
  conf_ok (arch_width_bits aw) conf ∧ addr_offset_ok c 0 ∧ reg_name 10 c ∧ good_dimindex (:α) ∧
  arch_width_bits aw = dimindex (:α) ∧ isa_bits c = dimindex (:α) ∧ c.valid_imm (INL Add) 8 ∧ c.valid_imm (INL Add) 4 ∧
  c.valid_imm (INL Add) 1 ∧ c.valid_imm (INL Sub) 1 ⇒
  EVERY (λ(n,p,md). stack_asm_name c p) (compile aw conf prog) ∧
  EVERY (λ(n,p,md). stack_asm_remove c p) (compile aw conf prog) -/
theorem stack_alloc_stack_asm_convs {α : Type} (c : asm_config) (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (conf : config) :
    EVERY (fun (_, (p, _)) => stack_asm_name c p) prog ∧
        EVERY (fun (_, (p, _)) => stack_asm_remove c p) prog ∧
          conf_ok (arch_width_bits aw) conf ∧
            int_offset_ok (asm_config.addr_offset c) (int_of_num 0) ∧
              reg_name 10 c ∧
                good_dimindex α ∧
                  arch_width_bits aw = dimindex α ∧
                    arch_width_bits (arch_wordsize (asm_config.ISA c)) = dimindex α ∧
                      asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 8) ∧
                        asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 4) ∧
                          asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 1) ∧
                            asm_config.valid_imm c (Sum.inl asm.Sub) (int_of_num 1) →
      EVERY (fun (_, (p, _)) => stack_asm_name c p) (compile aw conf prog) ∧
        EVERY (fun (_, (p, _)) => stack_asm_remove c p) (compile aw conf prog) := by
  rintro ⟨hn,hr,hc,ha,h10,_,hw,hi,h8,h4,h1,hs⟩
  have hg := Aux.M20PartF.gc_asm aw conf c hc ha h10 (hi.trans hw.symm) h8 h4 h1 hs
  simp only [compile, stack_alloc.stubs, List.singleton_append, EVERY, stack_asm_name, stack_asm_remove]
  have h0 : reg_name 0 c := by unfold reg_name at *; omega
  rw [Aux.EVERY_iff] at hn hr
  have hm (x : Nat × stackLang.prog × metadata) (hx : x ∈ MAP prog_comp prog) :
      stack_asm_name c x.2.1 ∧ stack_asm_remove c x.2.1 := by
    obtain ⟨⟨n,p,md⟩,hp,rfl⟩ := List.mem_map.mp hx
    exact stack_alloc_comp_stack_asm_name c n (next_lab p 2) p ⟨hn _ hp,hr _ hp⟩
  exact ⟨⟨⟨hg.1,h0⟩,(Aux.EVERY_iff _ _).mpr fun x hx => (hm x hx).1⟩,
    ⟨⟨hg.2,trivial⟩,(Aux.EVERY_iff _ _).mpr fun x hx => (hm x hx).2⟩⟩

/- HOL4: 10 ≤ sp ∧ EVERY (λp. reg_bound p sp) (MAP (FST ∘ SND) prog1) ⇒
  EVERY (λp. reg_bound p sp) (MAP (FST ∘ SND) (compile aw dc prog1)) -/
theorem stack_alloc_reg_bound (sp : Nat) (prog1 : List (Nat × prog × metadata)) (aw : arch_width) (dc : config) :
    10 ≤ sp ∧ EVERY (fun p => reg_bound p sp) (MAP (Prod.fst ∘ Prod.snd) prog1) →
      EVERY (fun p => reg_bound p sp) (MAP (Prod.fst ∘ Prod.snd) (compile aw dc prog1)) := by
  rintro ⟨hs,hp⟩
  simp only [compile, stack_alloc.stubs, List.singleton_append, MAP, List.map_cons, Function.comp_apply,
    EVERY, reg_bound]
  refine ⟨⟨(Aux.M20PartF.gc_checks sp aw dc hs).1, by omega⟩,?_⟩
  induction prog1 with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨n,p,md⟩
    simp only [MAP,List.map_cons,EVERY,Function.comp_apply,prog_comp] at hp ⊢
    exact ⟨Aux.M20PartF.comp_bound _ _ _ _ hs hp.1, ih hp.2⟩

/- HOL4: EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) prog1) ⇒
  EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) (compile aw dc prog1)) -/
theorem stack_alloc_call_args (prog1 : List (Nat × prog × metadata)) (aw : arch_width) (dc : config) :
    EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) prog1) →
      EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) (compile aw dc prog1)) := by
  intro hp
  simp only [compile, stack_alloc.stubs, List.singleton_append, MAP, List.map_cons, Function.comp_apply,
    EVERY, call_args]
  refine ⟨⟨(Aux.M20PartF.gc_checks 10 aw dc (by decide)).2, trivial⟩,?_⟩
  induction prog1 with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨n,p,md⟩
    simp only [MAP,List.map_cons,EVERY,Function.comp_apply,prog_comp] at hp ⊢
    exact ⟨Aux.M20PartF.comp_args _ _ _ hp.1, ih hp.2⟩

/- HOL4: compile aw (dconf with <|has_fp_ops := b1; has_fp_tern := b2|>) code = compile aw dconf code -/
theorem compile_has_fp_ops (aw : arch_width) (b1 : Prop) (b2 : Prop) (dconf : config) (code : List (Nat × prog × metadata)) :
    compile aw
        (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b1)
          (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K b2) dconf))
        code =
      compile aw dconf code := by
  rfl

end stack_allocProof
