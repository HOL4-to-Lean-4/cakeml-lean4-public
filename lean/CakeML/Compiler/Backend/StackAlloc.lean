import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.StackLang
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M16PartZD.Pattern

noncomputable section
namespace stack_alloc
open stackLang
open asm (arch_width arch_width_bits arch_shift arch_bytes Imm Reg Test NotTest
  NotEqual Equal Lower NotLower)
open data_to_word (config shift_length small_shift_length get_gen_size)
open backend_common (metadata Metadata Stub)

/- HOL4:
  memcpy_code aw =
    While NotEqual 0 (Imm 0)
      (list_Seq [load_inst 1 2;
                 add_bytes_in_word_inst aw 2;
                 sub_1_inst 0;
                 store_inst 1 3;
                 add_bytes_in_word_inst aw 3])
-/
def memcpy_code (aw : arch_width) : prog :=
  While NotEqual 0 (Imm 0)
    (list_Seq [load_inst 1 2, add_bytes_in_word_inst aw 2, sub_1_inst 0,
               store_inst 1 3, add_bytes_in_word_inst aw 3])

/- HOL4:
  clear_top_inst aw i n =
    Seq (left_shift_inst i (arch_width_bits aw - n - 1))
        (right_shift_inst i (arch_width_bits aw - n - 1))
-/
def clear_top_inst (aw : arch_width) (i n : Nat) : prog :=
  Seq (left_shift_inst i (arch_width_bits aw - n - 1))
      (right_shift_inst i (arch_width_bits aw - n - 1))

/- HOL4:
  word_gc_move_code aw conf =
    If Test 5 (Imm 1) Skip
      (list_Seq
        [move 0 5;
         Get 1 CurrHeap;
         right_shift_inst 0 (shift_length conf);
         left_shift_inst 0 (arch_shift aw);
         add_inst 0 1; (* here 0 is ptr_to_addr conf old w *)
         load_inst 1 0; (* here 1 is m (ptr_to_addr conf old w) *)
         If Test 1 (Imm 3)
           (list_Seq [right_shift_inst 1 2;
                      left_shift_inst 1 (shift_length conf);
                      clear_top_inst aw 5 (small_shift_length conf - 1);
                      or_inst 5 1])
           (list_Seq [(* get len+1w *)
                      right_shift_inst 1 (arch_width_bits aw - conf.len_size);
                      add_1_inst 1;
                      (* store len+1w for later *)
                      move 6 1;
                      (* memcpy *)
                      move 2 0;
                      move 0 1;
                      memcpy_code aw;
                      (* compute original header_addr *)
                      move 0 6;
                      left_shift_inst 0 (arch_shift aw);
                      sub_inst 2 0;
                      (* store i << 2 into header_addr *)
                      move 0 4;
                      left_shift_inst 0 2;
                      store_inst 0 2;
                      (* compute update_addr conf i w, where i in 4 and w in 5 *)
                      move 1 4;
                      clear_top_inst aw 5 (small_shift_length conf - 1);
                      left_shift_inst 1 (shift_length conf);
                      or_inst 5 1;
                      (* add to i in 4 *)
                      add_inst 4 6])])
-/
def word_gc_move_code (aw : arch_width) (conf : config) : prog :=
  If Test 5 (Imm 1) Skip
    (list_Seq [
      move 0 5, Get 1 CurrHeap,
      right_shift_inst 0 (shift_length conf), left_shift_inst 0 (arch_shift aw),
      add_inst 0 1, load_inst 1 0,
      If Test 1 (Imm 3)
        (list_Seq [right_shift_inst 1 2, left_shift_inst 1 (shift_length conf),
                   clear_top_inst aw 5 (small_shift_length conf - 1), or_inst 5 1])
        (list_Seq [
          right_shift_inst 1 (arch_width_bits aw - conf.len_size), add_1_inst 1,
          move 6 1, move 2 0, move 0 1, memcpy_code aw,
          move 0 6, left_shift_inst 0 (arch_shift aw), sub_inst 2 0,
          move 0 4, left_shift_inst 0 2, store_inst 0 2,
          move 1 4, clear_top_inst aw 5 (small_shift_length conf - 1),
          left_shift_inst 1 (shift_length conf), or_inst 5 1, add_inst 4 6])])

/- HOL4:
  word_gc_move_list_code aw conf =
    While NotEqual 7 (Imm 0)
      (list_Seq [load_inst 5 8;
                 sub_1_inst 7;
                 word_gc_move_code aw conf;
                 store_inst 5 8;
                 add_bytes_in_word_inst aw 8])
-/
def word_gc_move_list_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 7 (Imm 0)
    (list_Seq [load_inst 5 8, sub_1_inst 7, word_gc_move_code aw conf,
               store_inst 5 8, add_bytes_in_word_inst aw 8])

/- HOL4:
  word_gc_move_loop_code aw conf =
    While NotEqual 3 (Reg 8)
     (list_Seq [load_inst 7 8;
                If Test 7 (Imm 4)
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_bytes_in_word_inst aw 8;
                             word_gc_move_list_code aw conf])
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_1_inst 7;
                             left_shift_inst 7 (arch_shift aw);
                             add_inst 8 7])])
-/
def word_gc_move_loop_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 3 (Reg 8)
    (list_Seq [
      load_inst 7 8,
      If Test 7 (Imm 4)
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_bytes_in_word_inst aw 8, word_gc_move_list_code aw conf])
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_1_inst 7, left_shift_inst 7 (arch_shift aw), add_inst 8 7])])

/- HOL4:
  word_gc_move_bitmap_code aw conf =
    While NotLower 7 (Imm 2)
     (If Test 7 (Imm 1)
        (list_Seq [right_shift_inst 7 1;
                   add_bytes_in_word_inst aw 8])
        (list_Seq [StackLoadAny 5 8;
                   right_shift_inst 7 1;
                   word_gc_move_code aw conf;
                   StackStoreAny 5 8;
                   add_bytes_in_word_inst aw 8]))
-/
def word_gc_move_bitmap_code (aw : arch_width) (conf : config) : prog :=
  While NotLower 7 (Imm 2)
    (If Test 7 (Imm 1)
       (list_Seq [right_shift_inst 7 1, add_bytes_in_word_inst aw 8])
       (list_Seq [StackLoadAny 5 8, right_shift_inst 7 1, word_gc_move_code aw conf,
                  StackStoreAny 5 8, add_bytes_in_word_inst aw 8]))

/- HOL4:
  (word_gc_move_bitmaps_code aw conf) =
    While NotTest 0 (Reg 0)
      (list_Seq [BitmapLoad 7 9;
                 word_gc_move_bitmap_code aw conf;
                 BitmapLoad 0 9;
                 add_1_inst 9;
                 right_shift_inst 0 (arch_width_bits aw - 1)])
-/
def word_gc_move_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 0 (Reg 0)
    (list_Seq [BitmapLoad 7 9, word_gc_move_bitmap_code aw conf, BitmapLoad 0 9,
               add_1_inst 9, right_shift_inst 0 (arch_width_bits aw - 1)])

/- HOL4:
  (word_gc_move_roots_bitmaps_code aw conf) =
    While NotTest 9 (Reg 9)
      (list_Seq [move 0 9;
                 sub_1_inst 9;
                 add_bytes_in_word_inst aw 8;
                 word_gc_move_bitmaps_code aw conf;
                 StackLoadAny 9 8])
-/
def word_gc_move_roots_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 9 (Reg 9)
    (list_Seq [move 0 9, sub_1_inst 9, add_bytes_in_word_inst aw 8,
               word_gc_move_bitmaps_code aw conf, StackLoadAny 9 8])

/- HOL4:
  word_gen_gc_move_code aw conf =
    If Test 5 (Imm 1) Skip
      (list_Seq
        [move 0 5;
         Get 1 CurrHeap;
         right_shift_inst 0 (shift_length conf);
         left_shift_inst 0 (arch_shift aw);
         add_inst 0 1; (* here 0 is ptr_to_addr conf old w *)
         load_inst 1 0; (* here 1 is m (ptr_to_addr conf old w) *)
         If Test 1 (Imm 3)
           (list_Seq [right_shift_inst 1 2;
                      left_shift_inst 1 (shift_length conf);
                      clear_top_inst aw 5 (small_shift_length conf - 1);
                      or_inst 5 1])
           (list_Seq [(* put header in 6 *)
                      move 6 1;
                      (* get len+1w *)
                      right_shift_inst 1 (arch_width_bits aw - conf.len_size);
                      add_1_inst 1;
                      const_inst 2 12;
                      and_inst 6 2;
                      If Equal 6 (Imm 8) (* is_ref_header *)
                        (list_Seq [
                          Set (Temp 0w) 3;
                          Set (Temp 1w) 4;
                          Get 3 (Temp 2w); (* ib *)
                          Get 4 (Temp 3w); (* pb *)
                          (* store len+1w for later *)
                          move 6 1;
                          left_shift_inst 1 (arch_shift aw);
                          sub_inst 4 6;
                          sub_inst 3 1;
                          Set (Temp 2w) 3; (* new ib *)
                          Set (Temp 3w) 4; (* new pb *)
                          (* memcpy *)
                          move 2 0;
                          move 4 0;
                          move 0 6;
                          memcpy_code aw;
                          (* compute original header_addr *)
                          Get 0 (Temp 3w); (* fixed? *)
                          left_shift_inst 0 2;
                          store_inst 0 4;
                          (* compute update_addr conf i w, where w in 5 *)
                          Get 1 (Temp 3w);
                          clear_top_inst aw 5 (small_shift_length conf - 1);
                          left_shift_inst 1 (shift_length conf);
                          or_inst 5 1;
                          Get 3 (Temp 0w);
                          Get 4 (Temp 1w)])
                        (list_Seq [
                          (* store len+1w for later *)
                          move 6 1;
                          (* memcpy *)
                          move 2 0;
                          move 0 1;
                          memcpy_code aw;
                          (* compute original header_addr *)
                          move 0 6;
                          left_shift_inst 0 (arch_shift aw);
                          sub_inst 2 0;
                          (* store i << 2 into header_addr *)
                          move 0 4;
                          left_shift_inst 0 2;
                          store_inst 0 2;
                          (* compute update_addr conf i w, where i in 4 and w in 5 *)
                          move 1 4;
                          clear_top_inst aw 5 (small_shift_length conf - 1);
                          left_shift_inst 1 (shift_length conf);
                          or_inst 5 1;
                          (* add to i in 4 *)
                          add_inst 4 6])])])
-/
def word_gen_gc_move_code (aw : arch_width) (conf : config) : prog :=
  If Test 5 (Imm 1) Skip
    (list_Seq [
      move 0 5, Get 1 CurrHeap,
      right_shift_inst 0 (shift_length conf), left_shift_inst 0 (arch_shift aw),
      add_inst 0 1, load_inst 1 0,
      If Test 1 (Imm 3)
        (list_Seq [right_shift_inst 1 2, left_shift_inst 1 (shift_length conf),
                   clear_top_inst aw 5 (small_shift_length conf - 1), or_inst 5 1])
        (list_Seq [
          move 6 1, right_shift_inst 1 (arch_width_bits aw - conf.len_size),
          add_1_inst 1, const_inst 2 12, and_inst 6 2,
          If Equal 6 (Imm 8)
            (list_Seq [
              Set (Temp 0) 3, Set (Temp 1) 4, Get 3 (Temp 2), Get 4 (Temp 3),
              move 6 1, left_shift_inst 1 (arch_shift aw), sub_inst 4 6, sub_inst 3 1,
              Set (Temp 2) 3, Set (Temp 3) 4,
              move 2 0, move 4 0, move 0 6, memcpy_code aw,
              Get 0 (Temp 3), left_shift_inst 0 2, store_inst 0 4,
              Get 1 (Temp 3), clear_top_inst aw 5 (small_shift_length conf - 1),
              left_shift_inst 1 (shift_length conf), or_inst 5 1,
              Get 3 (Temp 0), Get 4 (Temp 1)])
            (list_Seq [
              move 6 1, move 2 0, move 0 1, memcpy_code aw,
              move 0 6, left_shift_inst 0 (arch_shift aw), sub_inst 2 0,
              move 0 4, left_shift_inst 0 2, store_inst 0 2,
              move 1 4, clear_top_inst aw 5 (small_shift_length conf - 1),
              left_shift_inst 1 (shift_length conf), or_inst 5 1, add_inst 4 6])])])

/- HOL4:
  word_gen_gc_partial_move_code aw conf =
    (* uses 0,1,2,6 as temps *)
    If Test 5 (Imm 1) Skip
      (list_Seq
        [move 0 5;
         Get 6 (Temp 0w);
         right_shift_inst 0 (shift_length conf);
         left_shift_inst 0 (arch_shift aw);
         Get 1 (Temp 1w);
         If Lower 0 (Reg 6) Skip
          (Seq (Get 6 (Temp 1w))
          (If NotLower 0 (Reg 1) Skip (list_Seq [
             Get 1 CurrHeap;
             add_inst 0 1; (* here 0 is ptr_to_addr conf old w *)
             load_inst 1 0; (* here 1 is m (ptr_to_addr conf old w) *)
             If Test 1 (Imm 3)
               (list_Seq [right_shift_inst 1 2;
                          left_shift_inst 1 (shift_length conf);
                          clear_top_inst aw 5 (small_shift_length conf - 1);
                          or_inst 5 1])
               (list_Seq [(* put header in 6 *)
                          move 6 1;
                          (* get len+1w *)
                          right_shift_inst 1 (arch_width_bits aw - conf.len_size);
                          add_1_inst 1;
                          (* store len+1w for later *)
                          move 6 1;
                          (* memcpy *)
                          move 2 0;
                          move 0 1;
                          memcpy_code aw;
                          (* compute original header_addr *)
                          move 0 6;
                          left_shift_inst 0 (arch_shift aw);
                          sub_inst 2 0;
                          (* store i << 2 into header_addr *)
                          move 0 4;
                          left_shift_inst 0 2;
                          store_inst 0 2;
                          (* compute update_addr conf i w, where i in 4 and w in 5 *)
                          move 1 4;
                          clear_top_inst aw 5 (small_shift_length conf - 1);
                          left_shift_inst 1 (shift_length conf);
                          or_inst 5 1;
                          (* add to i in 4 *)
                          add_inst 4 6])])))])
-/
def word_gen_gc_partial_move_code (aw : arch_width) (conf : config) : prog :=
  If Test 5 (Imm 1) Skip
    (list_Seq [
      move 0 5, Get 6 (Temp 0),
      right_shift_inst 0 (shift_length conf), left_shift_inst 0 (arch_shift aw),
      Get 1 (Temp 1),
      If Lower 0 (Reg 6) Skip
        (Seq (Get 6 (Temp 1))
          (If NotLower 0 (Reg 1) Skip
            (list_Seq [
              Get 1 CurrHeap, add_inst 0 1, load_inst 1 0,
              If Test 1 (Imm 3)
                (list_Seq [right_shift_inst 1 2, left_shift_inst 1 (shift_length conf),
                           clear_top_inst aw 5 (small_shift_length conf - 1), or_inst 5 1])
                (list_Seq [
                  move 6 1, right_shift_inst 1 (arch_width_bits aw - conf.len_size),
                  add_1_inst 1, move 6 1, move 2 0, move 0 1, memcpy_code aw,
                  move 0 6, left_shift_inst 0 (arch_shift aw), sub_inst 2 0,
                  move 0 4, left_shift_inst 0 2, store_inst 0 2,
                  move 1 4, clear_top_inst aw 5 (small_shift_length conf - 1),
                  left_shift_inst 1 (shift_length conf), or_inst 5 1, add_inst 4 6])])))])

/- HOL4:
  word_gen_gc_move_bitmap_code aw conf =
    While NotLower 7 (Imm 2)
     (If Test 7 (Imm 1)
        (list_Seq [right_shift_inst 7 1;
                   add_bytes_in_word_inst aw 8])
        (list_Seq [StackLoadAny 5 8;
                   right_shift_inst 7 1;
                   word_gen_gc_move_code aw conf;
                   StackStoreAny 5 8;
                   add_bytes_in_word_inst aw 8]))
-/
def word_gen_gc_move_bitmap_code (aw : arch_width) (conf : config) : prog :=
  While NotLower 7 (Imm 2)
    (If Test 7 (Imm 1)
       (list_Seq [right_shift_inst 7 1, add_bytes_in_word_inst aw 8])
       (list_Seq [StackLoadAny 5 8, right_shift_inst 7 1, word_gen_gc_move_code aw conf,
                  StackStoreAny 5 8, add_bytes_in_word_inst aw 8]))

/- HOL4:
  word_gen_gc_partial_move_bitmap_code aw conf =
    While NotLower 7 (Imm 2)
     (If Test 7 (Imm 1)
        (list_Seq [right_shift_inst 7 1;
                   add_bytes_in_word_inst aw 8])
        (list_Seq [StackLoadAny 5 8;
                   right_shift_inst 7 1;
                   word_gen_gc_partial_move_code aw conf;
                   StackStoreAny 5 8;
                   add_bytes_in_word_inst aw 8]))
-/
def word_gen_gc_partial_move_bitmap_code (aw : arch_width) (conf : config) : prog :=
  While NotLower 7 (Imm 2)
    (If Test 7 (Imm 1)
       (list_Seq [right_shift_inst 7 1, add_bytes_in_word_inst aw 8])
       (list_Seq [StackLoadAny 5 8, right_shift_inst 7 1,
                  word_gen_gc_partial_move_code aw conf,
                  StackStoreAny 5 8, add_bytes_in_word_inst aw 8]))

/- HOL4:
  (word_gen_gc_move_bitmaps_code aw conf) =
    While NotTest 0 (Reg 0)
      (list_Seq [BitmapLoad 7 9;
                 word_gen_gc_move_bitmap_code aw conf;
                 BitmapLoad 0 9;
                 add_1_inst 9;
                 right_shift_inst 0 (arch_width_bits aw - 1)])
-/
def word_gen_gc_move_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 0 (Reg 0)
    (list_Seq [BitmapLoad 7 9, word_gen_gc_move_bitmap_code aw conf, BitmapLoad 0 9,
               add_1_inst 9, right_shift_inst 0 (arch_width_bits aw - 1)])

/- HOL4:
  (word_gen_gc_partial_move_bitmaps_code aw conf) =
    While NotTest 0 (Reg 0)
      (list_Seq [BitmapLoad 7 9;
                 word_gen_gc_partial_move_bitmap_code aw conf;
                 BitmapLoad 0 9;
                 add_1_inst 9;
                 right_shift_inst 0 (arch_width_bits aw - 1)])
-/
def word_gen_gc_partial_move_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 0 (Reg 0)
    (list_Seq [BitmapLoad 7 9, word_gen_gc_partial_move_bitmap_code aw conf, BitmapLoad 0 9,
               add_1_inst 9, right_shift_inst 0 (arch_width_bits aw - 1)])

/- HOL4:
  (word_gen_gc_move_roots_bitmaps_code aw conf) =
    While NotTest 9 (Reg 9)
      (list_Seq [move 0 9;
                 sub_1_inst 9;
                 add_bytes_in_word_inst aw 8;
                 word_gen_gc_move_bitmaps_code aw conf;
                 StackLoadAny 9 8])
-/
def word_gen_gc_move_roots_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 9 (Reg 9)
    (list_Seq [move 0 9, sub_1_inst 9, add_bytes_in_word_inst aw 8,
               word_gen_gc_move_bitmaps_code aw conf, StackLoadAny 9 8])

/- HOL4:
  (word_gen_gc_partial_move_roots_bitmaps_code aw conf) =
    While NotTest 9 (Reg 9)
      (list_Seq [move 0 9;
                 sub_1_inst 9;
                 add_bytes_in_word_inst aw 8;
                 word_gen_gc_partial_move_bitmaps_code aw conf;
                 StackLoadAny 9 8])
-/
def word_gen_gc_partial_move_roots_bitmaps_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 9 (Reg 9)
    (list_Seq [move 0 9, sub_1_inst 9, add_bytes_in_word_inst aw 8,
               word_gen_gc_partial_move_bitmaps_code aw conf, StackLoadAny 9 8])

/- HOL4:
  word_gen_gc_move_list_code aw conf =
    While NotEqual 7 (Imm 0)
      (list_Seq [load_inst 5 8;
                 sub_1_inst 7;
                 word_gen_gc_move_code aw conf;
                 store_inst 5 8;
                 add_bytes_in_word_inst aw 8])
-/
def word_gen_gc_move_list_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 7 (Imm 0)
    (list_Seq [load_inst 5 8, sub_1_inst 7, word_gen_gc_move_code aw conf,
               store_inst 5 8, add_bytes_in_word_inst aw 8])

/- HOL4:
  word_gen_gc_partial_move_list_code aw conf =
    While NotEqual 7 (Imm 0)
      (list_Seq [load_inst 5 8;
                 sub_1_inst 7;
                 word_gen_gc_partial_move_code aw conf;
                 store_inst 5 8;
                 add_bytes_in_word_inst aw 8])
-/
def word_gen_gc_partial_move_list_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 7 (Imm 0)
    (list_Seq [load_inst 5 8, sub_1_inst 7, word_gen_gc_partial_move_code aw conf,
               store_inst 5 8, add_bytes_in_word_inst aw 8])

/- HOL4:
  word_gen_gc_move_data_code aw conf =
    While NotEqual 3 (Reg 8)
     (list_Seq [load_inst 7 8;
                If Test 7 (Imm 4)
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_bytes_in_word_inst aw 8;
                             word_gen_gc_move_list_code aw conf])
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_1_inst 7;
                             left_shift_inst 7 (arch_shift aw);
                             add_inst 8 7])])
-/
def word_gen_gc_move_data_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 3 (Reg 8)
    (list_Seq [
      load_inst 7 8,
      If Test 7 (Imm 4)
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_bytes_in_word_inst aw 8, word_gen_gc_move_list_code aw conf])
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_1_inst 7, left_shift_inst 7 (arch_shift aw), add_inst 8 7])])

/- HOL4:
  word_gen_gc_partial_move_ref_list_code aw conf =
    While NotEqual 9 (Reg 8)
     (list_Seq [load_inst 7 8;
                right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                add_bytes_in_word_inst aw 8;
                word_gen_gc_partial_move_list_code aw conf])
-/
def word_gen_gc_partial_move_ref_list_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 9 (Reg 8)
    (list_Seq [load_inst 7 8, right_shift_inst 7 (arch_width_bits aw - conf.len_size),
               add_bytes_in_word_inst aw 8, word_gen_gc_partial_move_list_code aw conf])

/- HOL4:
  word_gen_gc_partial_move_data_code aw conf =
    While NotEqual 3 (Reg 8)
     (list_Seq [load_inst 7 8;
                If Test 7 (Imm 4)
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_bytes_in_word_inst aw 8;
                             word_gen_gc_partial_move_list_code aw conf])
                  (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                             add_1_inst 7;
                             left_shift_inst 7 (arch_shift aw);
                             add_inst 8 7])])
-/
def word_gen_gc_partial_move_data_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 3 (Reg 8)
    (list_Seq [
      load_inst 7 8,
      If Test 7 (Imm 4)
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_bytes_in_word_inst aw 8, word_gen_gc_partial_move_list_code aw conf])
        (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                   add_1_inst 7, left_shift_inst 7 (arch_shift aw), add_inst 8 7])])

/- HOL4:
  word_gen_gc_move_refs_code aw conf =
    (* r2a in 8, r1a in 0 and Temp 4w *)
    While NotEqual 0 (Reg 8)
     (list_Seq [load_inst 7 8;
                right_shift_inst 7 (arch_width_bits aw - conf.len_size);
                add_bytes_in_word_inst aw 8;
                word_gen_gc_move_list_code aw conf;
                Get 0 (Temp 4w)])
-/
def word_gen_gc_move_refs_code (aw : arch_width) (conf : config) : prog :=
  While NotEqual 0 (Reg 8)
    (list_Seq [load_inst 7 8, right_shift_inst 7 (arch_width_bits aw - conf.len_size),
               add_bytes_in_word_inst aw 8, word_gen_gc_move_list_code aw conf,
               Get 0 (Temp 4)])

/- HOL4:
  word_gen_gc_move_loop_code aw conf =
    (* 7 is 0w iff pbx = pb and pax = pa, 1 is pbx (Temp 4w), 2 is pb,
       8 is pax, 3 is pa *)
    While NotTest 7 (Reg 7)
      (If Equal 1 (Reg 2)
         (* case: pax <> pa, i.e. move_data *)
         (list_Seq [word_gen_gc_move_data_code aw conf;
                    Get 5 (Temp 2w);
                    Get 7 (Temp 4w);
                    move 1 7;
                    move 2 5;
                    sub_inst 7 5])
         (* case: pbx <> pb i.e. move_refs *)
         (list_Seq [move 0 1;
                    Set (Temp 6w) 8;
                    move 8 2;
                    Set (Temp 5w) 8;
                    word_gen_gc_move_refs_code aw conf;
                    move 7 8; (* pbx' *)
                    Get 1 (Temp 5w); (* pb *)
                    Get 2 (Temp 5w);
                    Set (Temp 4w) 2;
                    Get 2 (Temp 2w); (* pb' *)
                    move 3 3; (* pa' *)
                    move 4 4; (* i' *)
                    move 7 1;
                    sub_inst 7 2; (* pbx' - pa' *)
                    Get 8 (Temp 6w); (* pax *)
                    move 5 8; (* pax - pa' *)
                    sub_inst 5 3;
                    or_inst 7 5]))
-/
def word_gen_gc_move_loop_code (aw : arch_width) (conf : config) : prog :=
  While NotTest 7 (Reg 7)
    (If Equal 1 (Reg 2)
       (list_Seq [word_gen_gc_move_data_code aw conf, Get 5 (Temp 2), Get 7 (Temp 4),
                  move 1 7, move 2 5, sub_inst 7 5])
       (list_Seq [
         move 0 1, Set (Temp 6) 8, move 8 2, Set (Temp 5) 8,
         word_gen_gc_move_refs_code aw conf, move 7 8,
         Get 1 (Temp 5), Get 2 (Temp 5), Set (Temp 4) 2, Get 2 (Temp 2),
         move 3 3, move 4 4, move 7 1, sub_inst 7 2,
         Get 8 (Temp 6), move 5 8, sub_inst 5 3, or_inst 7 5]))

/- HOL4:
  word_gc_partial_or_full gen_sizes partial_code full_code =
    case gen_sizes of
    | [] => list_Seq ([Get 8 TriggerGC; Get 7 EndOfHeap; sub_inst 7 8] ++ full_code)
    | _ => list_Seq
             [Get 8 TriggerGC;
              Get 7 EndOfHeap;
              sub_inst 7 8;
              If NotLower 7 (Reg 1)
                (list_Seq partial_code)
                (list_Seq full_code)]
-/
def word_gc_partial_or_full {α : Type} (gen_sizes : List α)
    (partial_code full_code : List prog) : prog :=
  match gen_sizes with
  | [] => list_Seq ([Get 8 TriggerGC, Get 7 EndOfHeap, sub_inst 7 8] ++ full_code)
  | _ :: _ => list_Seq [
      Get 8 TriggerGC, Get 7 EndOfHeap, sub_inst 7 8,
      If NotLower 7 (Reg 1) (list_Seq partial_code) (list_Seq full_code)]

/- HOL4:
  SetNewTrigger aw (endh:num) (ib:num) gs =
    list_Seq [const_inst 1 (get_gen_size aw gs);
              Get 7 AllocSize;
              move 4 endh;
              sub_inst 4 ib;
              If Lower 1 (Reg 7)
                (If Lower 4 (Reg 7)
                   (Set TriggerGC endh)
                   (If Test 7 (Imm (&(arch_bytes aw - 1)))
                     (Seq (add_inst 7 ib) (Set TriggerGC 7))
                     (Set TriggerGC endh)))
                (If Lower 4 (Reg 1)
                   (Set TriggerGC endh)
                   (Seq (add_inst 1 ib) (Set TriggerGC 1)))]
-/
def SetNewTrigger (aw : arch_width) (endh ib : Nat) (gs : List Nat) : prog :=
  list_Seq [
    const_inst 1 (get_gen_size aw gs), Get 7 AllocSize, move 4 endh, sub_inst 4 ib,
    If Lower 1 (Reg 7)
      (If Lower 4 (Reg 7)
         (Set TriggerGC endh)
         (If Test 7 (Imm (Int.ofNat (arch_bytes aw - 1)))
            (Seq (add_inst 7 ib) (Set TriggerGC 7))
            (Set TriggerGC endh)))
      (If Lower 4 (Reg 1)
         (Set TriggerGC endh)
         (Seq (add_inst 1 ib) (Set TriggerGC 1)))]

/- HOL4:
  word_gc_code aw conf =
    case conf.gc_kind of
    | None =>
        (list_Seq
              [Set AllocSize 1;
               Get 2 CurrHeap;
               Set NextFree 2;
               Set TriggerGC 2;
               Set EndOfHeap 2;
               If Test 1 (Reg 1) Skip (Seq (const_inst 1 1) (Halt 1))])
    | Simple =>
        (list_Seq
              [Set AllocSize 1;
               Set NextFree 0;
               const_inst 1 0;
               move 2 1;
               Get 3 OtherHeap;
               move 4 1;
               Get 5 Globals;
               move 6 1;
               move 8 1;
               word_gc_move_code aw conf;
               Set Globals 5;
               move 7 5;
               right_shift_inst 7 (shift_length conf);
               left_shift_inst 7 (arch_shift aw);
               Get 9 OtherHeap;
               add_inst 7 9;
               Set GlobReal 7;
               const_inst 7 0;
               StackLoadAny 9 8;
               move 8 7;
               word_gc_move_roots_bitmaps_code aw conf;
               Get 8 OtherHeap;
               word_gc_move_loop_code aw conf;
               Get 0 CurrHeap;
               Get 1 OtherHeap;
               Get 2 HeapLength;
               add_inst 2 1;
               Set CurrHeap 1;
               Set OtherHeap 0;
               Get 0 NextFree;
               Set NextFree 8;
               Set EndOfHeap 2;
               Set TriggerGC 2;
               Get 1 AllocSize;
               sub_inst 2 8;
               If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) Skip ])
    | Generational gen_sizes =>
        (word_gc_partial_or_full gen_sizes
              (* gen_gc_partial *)
              [Set AllocSize 1;
               Set NextFree 0;
               Get 4 GenStart;
               Get 5 EndOfHeap;
               Get 2 CurrHeap;
               Set (Temp 0w) 4;
               sub_inst 5 2;
               Set (Temp 1w) 5;
               Get 7 HeapLength;
               Get 5 Globals;
               Get 3 OtherHeap;
               right_shift_inst 4 (arch_shift aw);
               move 6 3;
               word_gen_gc_partial_move_code aw conf;
               Set Globals 5;
               move 8 5;
               right_shift_inst 8 (shift_length conf);
               left_shift_inst 8 (arch_shift aw);
               Get 9 CurrHeap;
               add_inst 8 9;
               Set GlobReal 8;
               const_inst 8 0;
               StackLoadAny 9 8;
               word_gen_gc_partial_move_roots_bitmaps_code aw conf;
               Get 8 CurrHeap;
               Get 9 HeapLength;
               add_inst 9 8;
               Get 8 EndOfHeap;
               word_gen_gc_partial_move_ref_list_code aw conf;
               Get 8 OtherHeap;
               word_gen_gc_partial_move_data_code aw conf;
               Get 2 OtherHeap;
               move 0 3;
               sub_inst 0 2;
               right_shift_inst 0 (arch_shift aw);
               Get 3 GenStart;
               Get 1 CurrHeap;
               add_inst 3 1;
               memcpy_code aw;
               Get 0 NextFree;
               Set NextFree 3;
               Get 8 EndOfHeap;
               Get 2 TriggerGC;
               SetNewTrigger aw 8 3 gen_sizes;
               const_inst 1 0;
               Set (Temp 0w) 1;
               Set (Temp 1w) 1;
               Get 1 AllocSize;
               sub_inst 8 3;
               Get 7 CurrHeap;
               sub_inst 3 7;
               Set GenStart 3 (* There is no need for a memory check here
                                 because the partial collector is guaranteed
                                 to get to a state where there is enough
                                 memory for the allocation. In contrast,
                                 the full collector below can hit a state
                                 where there is not enough memory, and so it
                                 can Halt execution. *)]
              (* gen_gc_full *)
              [Set AllocSize 1;
               Set NextFree 0;
               const_inst 1 0;
               move 2 1;
               Get 3 OtherHeap;
               Get 4 HeapLength;
               add_inst 4 3;
               Set (Temp 0w) 4;
               Set (Temp 1w) 4;
               Set (Temp 2w) 4;
               Set (Temp 4w) 4;
               Set (Temp 5w) 4;
               Set (Temp 6w) 4;
               Get 4 HeapLength;
               right_shift_inst 4 (arch_shift aw);
               Set (Temp 3w) 4;
               move 4 1;
               Get 5 Globals;
               move 6 1;
               move 8 1;
               word_gen_gc_move_code aw conf;
               Set Globals 5;
               move 7 5;
               Get 9 OtherHeap;
               right_shift_inst 7 (shift_length conf);
               left_shift_inst 7 (arch_shift aw);
               add_inst 7 9;
               Set GlobReal 7;
               const_inst 7 0;
               StackLoadAny 9 8;
               move 8 7;
               word_gen_gc_move_roots_bitmaps_code aw conf;
               Get 2 (Temp 2w);
               Get 8 OtherHeap;
               move 7 3;
               sub_inst 7 8;
               Get 1 (Temp 6w);
               move 6 2;
               sub_inst 6 1;
               or_inst 7 6;
               word_gen_gc_move_loop_code aw conf;
               Get 0 CurrHeap;
               Get 1 OtherHeap;
               Get 2 (Temp 2w);
               Set CurrHeap 1;
               Set OtherHeap 0;
               Get 0 NextFree;
               Set NextFree 3;
               Set EndOfHeap 2;
               move 8 3;
               sub_inst 8 1;
               Set GenStart 8;
               SetNewTrigger aw 2 3 gen_sizes;
               const_inst 1 0;
               Set (Temp 0w) 1;
               Set (Temp 1w) 1;
               Set (Temp 2w) 1;
               Set (Temp 3w) 1;
               Set (Temp 4w) 1;
               Set (Temp 5w) 1;
               Set (Temp 6w) 1;
               Get 1 AllocSize;
               Get 2 TriggerGC;
               sub_inst 2 3;
               If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) Skip ])
-/
def word_gc_code (aw : arch_width) (conf : config) : prog :=
  match conf.gc_kind with
  | .None =>
    (list_Seq [
      Set AllocSize 1, Get 2 CurrHeap, Set NextFree 2, Set TriggerGC 2, Set EndOfHeap 2,
      If Test 1 (Reg 1) Skip (Seq (const_inst 1 1) (Halt 1))])
  | .Simple =>
    (list_Seq [
      Set AllocSize 1, Set NextFree 0, const_inst 1 0, move 2 1, Get 3 OtherHeap,
      move 4 1, Get 5 Globals, move 6 1, move 8 1,
      word_gc_move_code aw conf, Set Globals 5, move 7 5,
      right_shift_inst 7 (shift_length conf), left_shift_inst 7 (arch_shift aw),
      Get 9 OtherHeap, add_inst 7 9, Set GlobReal 7, const_inst 7 0,
      StackLoadAny 9 8, move 8 7, word_gc_move_roots_bitmaps_code aw conf,
      Get 8 OtherHeap, word_gc_move_loop_code aw conf,
      Get 0 CurrHeap, Get 1 OtherHeap, Get 2 HeapLength, add_inst 2 1,
      Set CurrHeap 1, Set OtherHeap 0, Get 0 NextFree, Set NextFree 8,
      Set EndOfHeap 2, Set TriggerGC 2, Get 1 AllocSize, sub_inst 2 8,
      If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) Skip])
  | .Generational gen_sizes =>
    (word_gc_partial_or_full gen_sizes
      [Set AllocSize 1, Set NextFree 0, Get 4 GenStart, Get 5 EndOfHeap, Get 2 CurrHeap,
       Set (Temp 0) 4, sub_inst 5 2, Set (Temp 1) 5,
       Get 7 HeapLength, Get 5 Globals, Get 3 OtherHeap,
       right_shift_inst 4 (arch_shift aw), move 6 3,
       word_gen_gc_partial_move_code aw conf, Set Globals 5, move 8 5,
       right_shift_inst 8 (shift_length conf), left_shift_inst 8 (arch_shift aw),
       Get 9 CurrHeap, add_inst 8 9, Set GlobReal 8, const_inst 8 0, StackLoadAny 9 8,
       word_gen_gc_partial_move_roots_bitmaps_code aw conf,
       Get 8 CurrHeap, Get 9 HeapLength, add_inst 9 8, Get 8 EndOfHeap,
       word_gen_gc_partial_move_ref_list_code aw conf,
       Get 8 OtherHeap, word_gen_gc_partial_move_data_code aw conf,
       Get 2 OtherHeap, move 0 3, sub_inst 0 2, right_shift_inst 0 (arch_shift aw),
       Get 3 GenStart, Get 1 CurrHeap, add_inst 3 1, memcpy_code aw,
       Get 0 NextFree, Set NextFree 3, Get 8 EndOfHeap, Get 2 TriggerGC,
       SetNewTrigger aw 8 3 gen_sizes, const_inst 1 0, Set (Temp 0) 1, Set (Temp 1) 1,
       Get 1 AllocSize, sub_inst 8 3, Get 7 CurrHeap, sub_inst 3 7, Set GenStart 3]
      [Set AllocSize 1, Set NextFree 0, const_inst 1 0, move 2 1,
       Get 3 OtherHeap, Get 4 HeapLength, add_inst 4 3,
       Set (Temp 0) 4, Set (Temp 1) 4, Set (Temp 2) 4,
       Set (Temp 4) 4, Set (Temp 5) 4, Set (Temp 6) 4,
       Get 4 HeapLength, right_shift_inst 4 (arch_shift aw), Set (Temp 3) 4,
       move 4 1, Get 5 Globals, move 6 1, move 8 1,
       word_gen_gc_move_code aw conf, Set Globals 5, move 7 5, Get 9 OtherHeap,
       right_shift_inst 7 (shift_length conf), left_shift_inst 7 (arch_shift aw),
       add_inst 7 9, Set GlobReal 7, const_inst 7 0, StackLoadAny 9 8, move 8 7,
       word_gen_gc_move_roots_bitmaps_code aw conf,
       Get 2 (Temp 2), Get 8 OtherHeap, move 7 3, sub_inst 7 8,
       Get 1 (Temp 6), move 6 2, sub_inst 6 1, or_inst 7 6,
       word_gen_gc_move_loop_code aw conf,
       Get 0 CurrHeap, Get 1 OtherHeap, Get 2 (Temp 2), Set CurrHeap 1, Set OtherHeap 0,
       Get 0 NextFree, Set NextFree 3, Set EndOfHeap 2, move 8 3, sub_inst 8 1,
       Set GenStart 8, SetNewTrigger aw 2 3 gen_sizes,
       const_inst 1 0, Set (Temp 0) 1, Set (Temp 1) 1, Set (Temp 2) 1, Set (Temp 3) 1,
       Set (Temp 4) 1, Set (Temp 5) 1, Set (Temp 6) 1,
       Get 1 AllocSize, Get 2 TriggerGC, sub_inst 2 3,
       If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) Skip])

/- HOL4:
  stubs aw conf = [(gc_stub_location, Seq (word_gc_code aw conf) (Return 0),
                 Metadata «_GC» [Stub])]
-/
def stubs (aw : arch_width) (conf : config) : List (Nat × prog × metadata) :=
  [(gc_stub_location, Seq (word_gc_code aw conf) (Return 0),
    Metadata (mlstring.mlit "_GC") [Stub])]

/- HOL4:
  stub_names () = [(gc_stub_location, «_GC»)]
-/
def stub_names (_ : Unit) : List (Nat × mlstring.mlstring) :=
  [(gc_stub_location, mlstring.mlit "_GC")]

/- HOL4:
  next_lab p aux =
    case p of
    | Seq p1 p2 => next_lab p1 (next_lab p2 aux)
    | If _ _ _ p1 p2 => next_lab p1 (next_lab p2 aux)
    | Loop p => next_lab p aux
    | Call NONE _ NONE => aux
    | Call NONE _ (SOME (_,_,l2)) => MAX aux (l2 + 2)
    | Call (SOME (p,_,_,l2)) _ NONE => next_lab p (MAX aux (l2 + 2))
    | Call (SOME (p,_,_,l2)) _ (SOME (p',_,l3)) =>
          next_lab p (next_lab p' ((MAX (MAX l2 l3 + 2) aux)))
    | _ => aux
-/
def next_lab (p : prog) (aux : Nat) : Nat :=
  match p with
  | .Seq p1 p2 => next_lab p1 (next_lab p2 aux)
  | .If _ _ _ p1 p2 => next_lab p1 (next_lab p2 aux)
  | .Loop q => next_lab q aux
  | .Call none _ none => aux
  | .Call none _ (some (_, _, l2)) => HOL.MAX aux (l2 + 2)
  | .Call (some (q, _, _, l2)) _ none => next_lab q (HOL.MAX aux (l2 + 2))
  | .Call (some (q, _, _, l2)) _ (some (q', _, l3)) =>
      next_lab q (next_lab q' (HOL.MAX (HOL.MAX l2 l3 + 2) aux))
  | _ => aux
termination_by structural p

/- HOL4:
  comp n m p =
    case p of
    | Seq p1 p2 =>
        let (q1,m) = comp n m p1 in
        let (q2,m) = comp n m p2 in
          (Seq q1 q2,m)
    | If c r ri p1 p2 =>
        let (q1,m) = comp n m p1 in
        let (q2,m) = comp n m p2 in
          (If c r ri q1 q2,m)
    | Loop p1 =>
        let (q1,m) = comp n m p1 in
          (Loop q1,m)
    | Call NONE dest exc => (Call NONE dest NONE,m)
    | Call (SOME (p1,lr,l1,l2)) dest exc =>
        let (q1,m) = comp n m p1 in
         (case exc of
          | NONE => (Call (SOME (q1,lr,l1,l2)) dest NONE,m)
          | SOME (p2,k1,k2) =>
              let (q2,m) = comp n m p2 in
                (Call (SOME (q1,lr,l1,l2)) dest (SOME (q2,k1,k2)),m))
    | Alloc k => (Call (SOME (Skip,0,n,m)) (INL gc_stub_location) NONE,m+1)
    | StoreConsts k1 k2 (SOME loc) => (Call (SOME (Skip,0,n,m)) (INL loc) NONE,m+1)
    | _ => (p,m)
-/
def comp (n m : Nat) (p : prog) : prog × Nat :=
  match p with
  | .Seq p1 p2 =>
      let (q1, m) := comp n m p1
      let (q2, m) := comp n m p2
      (Seq q1 q2, m)
  | .If c r ri p1 p2 =>
      let (q1, m) := comp n m p1
      let (q2, m) := comp n m p2
      (If c r ri q1 q2, m)
  | .Loop p1 =>
      let (q1, m) := comp n m p1
      (Loop q1, m)
  | .Call none dest _ => (Call none dest none, m)
  | .Call (some (p1, lr, l1, l2)) dest exc =>
      let (q1, m) := comp n m p1
      match exc with
      | none => (Call (some (q1, lr, l1, l2)) dest none, m)
      | some (p2, k1, k2) =>
          let (q2, m) := comp n m p2
          (Call (some (q1, lr, l1, l2)) dest (some (q2, k1, k2)), m)
  | .Alloc _ => (Call (some (Skip, 0, n, m)) (.inl gc_stub_location) none, m + 1)
  | .StoreConsts _ _ (some loc) => (Call (some (Skip, 0, n, m)) (.inl loc) none, m + 1)
  | _ => (p, m)
termination_by structural p

/- HOL4: prog_comp (n,p,md) = (n,FST (comp n (next_lab p 2) p),md) -/
def prog_comp {α : Type} (entry : Nat × prog × α) : Nat × prog × α :=
  let (n, p, md) := entry
  (n, (comp n (next_lab p 2) p).1, md)

/- HOL4: compile aw c prog = stubs aw c ++ MAP prog_comp prog -/
def compile (aw : arch_width) (c : config) (progs : List (Nat × prog × metadata)) :
    List (Nat × prog × metadata) :=
  stubs aw c ++ HOL.MAP prog_comp progs

end stack_alloc

/-! ## More theorems of the script -/

namespace stack_alloc
open Classical
open HOL
open asm (cmp reg_imm)
open stackLang (Alloc Call If Loop Skip StoreConsts gc_stub_location prog)

/- HOL4: ∀p aux.
    next_lab p aux =
    PMATCH p
      [PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). next_lab p1 (next_lab p2 aux));
       PMATCH_ROW (λ(_0,_1,_2,p1,p2). If _0 _1 _2 p1 p2) (λ(_0,_1,_2,p1,p2). T)
         (λ(_0,_1,_2,p1,p2). next_lab p1 (next_lab p2 aux)); PMATCH_ROW (λp. Loop p) (λp. T) (λp. next_lab p aux);
       PMATCH_ROW (λ_0. Call NONE _0 NONE) (λ_0. T) (λ_0. aux);
       PMATCH_ROW (λ(_0,_1,_2,l2). Call NONE _0 (SOME (_1,_2,l2))) (λ(_0,_1,_2,l2). T)
         (λ(_0,_1,_2,l2). MAX aux (l2 + 2));
       PMATCH_ROW (λ(p,_0,_1,l2,_2). Call (SOME (p,_0,_1,l2)) _2 NONE) (λ(p,_0,_1,l2,_2). T)
         (λ(p,_0,_1,l2,_2). next_lab p (MAX aux (l2 + 2)));
       PMATCH_ROW (λ(p,_0,_1,l2,_2,p',_3,l3). Call (SOME (p,_0,_1,l2)) _2 (SOME (p',_3,l3)))
         (λ(p,_0,_1,l2,_2,p',_3,l3). T) (λ(p,_0,_1,l2,_2,p',_3,l3). next_lab p (next_lab p' (MAX (MAX l2 l3 + 2) aux)));
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. aux)] -/
theorem next_lab_pmatch (p : prog) (aux : Nat) :
    next_lab p aux =
      PMATCH p
        [PMATCH_ROW (fun (p1, p2) => stackLang.Seq p1 p2) (fun (_, _) => True) fun (p1, p2) =>
            next_lab p1 (next_lab p2 aux),
          PMATCH_ROW (fun (_0, (_1, (_2, (p1, p2)))) => If _0 _1 _2 p1 p2) (fun (_, (_, (_, (_, _)))) => True)
            fun (_, (_, (_, (p1, p2)))) => next_lab p1 (next_lab p2 aux),
          PMATCH_ROW (fun p => Loop p) (fun p => True) fun p => next_lab p aux,
          PMATCH_ROW (fun _0 => Call none _0 none) (fun _0 => True) fun _0 => aux,
          PMATCH_ROW (fun (_0, (_1, (_2, l2))) => Call none _0 (some (_1, _2, l2))) (fun (_, (_, (_, _))) => True)
            fun (_, (_, (_, l2))) => MAX aux (l2 + 2),
          PMATCH_ROW (fun (p, (_0, (_1, (l2, _2)))) => Call (some (p, _0, _1, l2)) _2 none)
            (fun (_, (_, (_, (_, _)))) => True) fun (p, (_, (_, (l2, _)))) => next_lab p (MAX aux (l2 + 2)),
          PMATCH_ROW
            (fun (p, (_0, (_1, (l2, (_2, (p', (_3, l3))))))) => Call (some (p, _0, _1, l2)) _2 (some (p', _3, l3)))
            (fun (_, (_, (_, (_, (_, (_, (_, _))))))) => True) fun (p, (_, (_, (l2, (_, (p', (_, l3))))))) =>
            next_lab p (next_lab p' (MAX (MAX l2 l3 + 2) aux)),
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => aux] := by
  cases p
  case' Call ret dest exc =>
    rcases ret with _ | ⟨q, lr, l₁, l₂⟩ <;> rcases exc with _ | ⟨r, k₁, k₂⟩
  open Aux.M16PartZD in
    all_goals rw [next_lab] <;> simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, pairEq, and_assoc]

/- HOL4: ∀n m p.
    comp n m p =
    PMATCH p
      [PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T)
         (λ(p1,p2). (let (q1,m) = comp n m p1; (q2,m) = comp n m p2 in (Seq q1 q2,m)));
       PMATCH_ROW (λ(c,r,ri,p1,p2). If c r ri p1 p2) (λ(c,r,ri,p1,p2). T)
         (λ(c,r,ri,p1,p2). (let (q1,m) = comp n m p1; (q2,m) = comp n m p2 in (If c r ri q1 q2,m)));
       PMATCH_ROW (λp1. Loop p1) (λp1. T) (λp1. (let (q1,m) = comp n m p1 in (Loop q1,m)));
       PMATCH_ROW (λ(dest,exc). Call NONE dest exc) (λ(dest,exc). T) (λ(dest,exc). (Call NONE dest NONE,m));
       PMATCH_ROW (λ(p1,lr,l1,l2,dest,exc). Call (SOME (p1,lr,l1,l2)) dest exc) (λ(p1,lr,l1,l2,dest,exc). T)
         (λ(p1,lr,l1,l2,dest,exc).
            (let
               (q1,m) = comp n m p1
             in
               PMATCH exc
                 [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. (Call (SOME (q1,lr,l1,l2)) dest NONE,m));
                  PMATCH_ROW (λ(p2,k1,k2). SOME (p2,k1,k2)) (λ(p2,k1,k2). T)
                    (λ(p2,k1,k2). (let (q2,m) = comp n m p2 in (Call (SOME (q1,lr,l1,l2)) dest (SOME (q2,k1,k2)),m)))]));
       PMATCH_ROW (λk. Alloc k) (λk. T) (λk. (Call (SOME (Skip,0,n,m)) (INL gc_stub_location) NONE,m + 1));
       PMATCH_ROW (λ(k1,k2,loc). StoreConsts k1 k2 (SOME loc)) (λ(k1,k2,loc). T)
         (λ(k1,k2,loc). (Call (SOME (Skip,0,n,m)) (INL loc) NONE,m + 1)); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. (p,m))] -/
theorem comp_pmatch (n : Nat) (m : Nat) (p : prog) :
    comp n m p =
      PMATCH p
        [PMATCH_ROW (fun (p1, p2) => stackLang.Seq p1 p2 : prog × prog → prog) (fun (_, _) => True) fun (p1, p2) =>
            let (q1, m) := comp n m p1;
            let (q2, m) := comp n m p2;
            (stackLang.Seq q1 q2, m),
          PMATCH_ROW (fun (c, (r, (ri, (p1, p2)))) => If c r ri p1 p2 : cmp × Nat × reg_imm × prog × prog → prog)
            (fun (_, (_, (_, (_, _)))) => True) fun (c, (r, (ri, (p1, p2)))) =>
            let (q1, m) := comp n m p1;
            let (q2, m) := comp n m p2;
            (If c r ri q1 q2, m),
          PMATCH_ROW (fun (p1 : prog) => Loop p1) (fun (p1 : prog) => True) fun (p1 : prog) =>
            let (q1, m) := comp n m p1;
            (Loop q1, m),
          PMATCH_ROW (fun (dest, exc) => Call none dest exc : (Nat ⊕ Nat) × Option (prog × Nat × Nat) → prog)
            (fun (_, _) => True) fun (dest, _) => (Call none dest none, m),
          PMATCH_ROW
            (fun (p1, (lr, (l1, (l2, (dest, exc))))) => Call (some (p1, lr, l1, l2)) dest exc :
              prog × Nat × Nat × Nat × (Nat ⊕ Nat) × Option (prog × Nat × Nat) → prog)
            (fun (_, (_, (_, (_, (_, _))))) => True) fun (p1, (lr, (l1, (l2, (dest, exc))))) =>
            let (q1, m) := comp n m p1;
            PMATCH exc
              [PMATCH_ROW (fun (_ : Unit) => (none : Option (prog × Nat × Nat))) (fun (_ : Unit) => True)
                  fun (_ : Unit) => (Call (some (q1, lr, l1, l2)) dest none, m),
                PMATCH_ROW (fun (p2, (k1, k2)) => some (p2, k1, k2) : prog × Nat × Nat → Option (prog × Nat × Nat))
                  (fun (_, (_, _)) => True) fun (p2, (k1, k2)) =>
                  let (q2, m) := comp n m p2;
                  (Call (some (q1, lr, l1, l2)) dest (some (q2, k1, k2)), m)],
          PMATCH_ROW (fun (k : Nat) => Alloc k) (fun (k : Nat) => True) fun (k : Nat) =>
            (Call (some (Skip, (0 : Nat), n, m)) (Sum.inl gc_stub_location) none, m + ((1 : Nat) : Nat)),
          PMATCH_ROW (fun (k1, (k2, loc)) => StoreConsts k1 k2 (some loc) : Nat × Nat × Nat → prog)
            (fun (_, (_, _)) => True) fun (_, (_, loc)) =>
            (Call (some (Skip, (0 : Nat), n, m)) (Sum.inl loc) none, m + ((1 : Nat) : Nat)),
          PMATCH_ROW (fun (_0 : prog) => _0) (fun (_0 : prog) => True) fun (_0 : prog) => (p, m)] := by
  cases p
  case' Call ret dest exc =>
    rcases ret with _ | ⟨q, lr, l₁, l₂⟩ <;> rcases exc with _ | ⟨r, k₁, k₂⟩
  case' StoreConsts a b loc => cases loc
  open Aux.M16PartZD in
    all_goals rw [comp] <;> simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, unitChoice, pairEq, and_assoc]

end stack_alloc
