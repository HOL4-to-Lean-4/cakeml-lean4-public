import CakeML.Compiler.Backend.LabFilter
import CakeML.Semantics.Ffi.Ffi
import CakeML.Prelude.WordLangSizes

noncomputable section
namespace lab_to_target
open Classical HOL labLang lab_filter ffi
open asm (asm_config asm_ok)

/- HOL4: ffi_offset = 16:num -/
def ffi_offset : Nat := 16

/- HOL4:
  (lab_inst w (Jump _) = Jump w) /\
  (lab_inst w (JumpCmp c r ri _) = JumpCmp c r ri w) /\
  (lab_inst w (Call _) = Call w) /\
  (lab_inst w (LocValue r _) = Loc r w) /\
  (lab_inst w (Halt) = Jump w) /\
  (lab_inst w (Install) = Jump w) /\
  (lab_inst w (CallFFI n) = Jump w)
-/
def lab_inst (w : Int) : asm_with_lab → asm.asm
  | .Jump _ => .Jump w
  | .JumpCmp c r ri _ => .JumpCmp c r ri w
  | .Call _ => .Call w
  | .LocValue r _ => .Loc r w
  | .Halt | .Install | .CallFFI _ => .Jump w

/- HOL4:
  compile_shmem a =
  case a of
  | Asmi a => a
  | ShareMem m r ad => Inst (Mem m r ad)
-/
def compile_shmem : asm_or_shmem → asm.asm
  | .Asmi a => a
  | .ShareMem m r ad => .Inst (.Mem m r ad)

/- HOL4:
  (enc_line enc skip_len (Label n1 n2 n3) = Label n1 n2 skip_len) /\
  (enc_line enc skip_len (Asm a _ _) =
     let bs = enc (compile_shmem a) in Asm a bs (LENGTH bs)) /\
  (enc_line enc skip_len (LabAsm l _ _ _) =
     let bs = enc (lab_inst 0 l) in
       LabAsm l 0 bs (LENGTH bs))
-/
def enc_line (enc : asm.asm → List word8) (skip_len : Nat) : line → line
  | .Label n1 n2 _ => .Label n1 n2 skip_len
  | .Asm a _ _ =>
      let bs := enc (compile_shmem a)
      .Asm a bs bs.length
  | .LabAsm l _ _ _ =>
      let bs := enc (lab_inst 0 l)
      .LabAsm l 0 bs bs.length

/- HOL4:
  enc_sec enc skip_len (Section k xs md) =
    Section k (MAP (enc_line enc skip_len) xs) md
-/
def enc_sec (enc : asm.asm → List word8) (skip_len : Nat) : sec → sec
  | .Section k xs md => .Section k (MAP (enc_line enc skip_len) xs) md

/- HOL4:
  enc_sec_list enc xs =
    let skip_len = LENGTH (enc (Inst Skip)) in
      MAP (enc_sec enc skip_len) xs
-/
def enc_sec_list (enc : asm.asm → List word8) (xs : prog) : prog :=
  let skip_len := (enc (.Inst .Skip)).length
  MAP (enc_sec enc skip_len) xs

/- HOL4:
  (section_labels pos [] labs = (pos,labs)) /\
  (section_labels pos (Label _ l2 len :: xs) labs =
     (*Ignore 0 labels*)
     if l2 = 0 then
       section_labels (pos+len) xs labs
     else
       section_labels (pos+len) xs ((l2,pos+len)::labs)) /\
  (section_labels pos (Asm _ _ len :: xs) labs =
     section_labels (pos+len) xs labs) /\
  (section_labels pos (LabAsm _ _ _ len :: xs) labs =
     section_labels (pos+len) xs labs)
-/
def section_labels : Nat → List line → List (Nat × Nat) → Nat × List (Nat × Nat)
  | pos, [], labs => (pos, labs)
  | pos, .Label _ l2 len :: xs, labs =>
      if l2 = 0 then section_labels (pos + len) xs labs
      else section_labels (pos + len) xs ((l2, pos + len) :: labs)
  | pos, .Asm _ _ len :: xs, labs
  | pos, .LabAsm _ _ _ len :: xs, labs => section_labels (pos + len) xs labs

/- HOL4:
  (compute_labels_alt pos [] labs = labs) /\
  (compute_labels_alt pos (Section k lines _::rest) labs =
    let (new_pos,sec_labs) = section_labels pos lines [] in
    compute_labels_alt new_pos rest
      (insert k (fromAList ((0,pos)::sec_labs)) labs))
-/
def compute_labels_alt : Nat → prog → num_map (num_map Nat) → num_map (num_map Nat)
  | _, [], labs => labs
  | pos, .Section k lines _ :: rest, labs =>
      let (new_pos, sec_labs) := section_labels pos lines []
      compute_labels_alt new_pos rest
        (sptree.insert k (sptree.fromAList ((0, pos) :: sec_labs)) labs)

/- HOL4:
  find_pos (Lab k1 k2) labs =
    (lookup_any k2 (lookup_any k1 labs LN) 0):num
-/
def find_pos : lab → num_map (num_map Nat) → Nat
  | .Lab k1 k2, labs => misc.lookup_any k2 (misc.lookup_any k1 labs LN) 0

/- HOL4:
  (get_label (Jump l) = l) /\
  (get_label (JumpCmp c r ri l) = l) /\
  (get_label (Call l) = l) /\
  (get_label (LocValue r l) = l) /\
  (* cannot happen *)
  (get_label _ = Lab 0 0)
-/
def get_label : asm_with_lab → lab
  | .Jump l | .JumpCmp _ _ _ l | .Call l | .LocValue _ l => l
  | _ => .Lab 0 0

/- HOL4:
  get_ffi_index ffis s =
    the 0 (find_index s ffis 0)
-/
def get_ffi_index {α : Type} (ffis : List α) (s : α) : Nat :=
  misc.the 0 (misc.find_index s ffis 0)

/- HOL4:
  (get_jump_offset (CallFFI s) ffis labs pos =
     -&(pos + (3 + get_ffi_index ffis (ExtCall s)) * ffi_offset)) /\
  (get_jump_offset Install ffis labs pos =
     -&(pos + 2 * ffi_offset)) /\
  (get_jump_offset Halt ffis labs pos =
     -&(pos + ffi_offset)) /\
  (get_jump_offset a ffis labs pos =
     &(find_pos (get_label a) labs) - &pos)
-/
def get_jump_offset (a : asm_with_lab) (ffis : List ffiname)
    (labs : num_map (num_map Nat)) (pos : Nat) : Int :=
  match a with
  | .CallFFI s => -Int.ofNat (pos + (3 + get_ffi_index ffis (ExtCall s)) * ffi_offset)
  | .Install => -Int.ofNat (pos + 2 * ffi_offset)
  | .Halt => -Int.ofNat (pos + ffi_offset)
  | _ => Int.ofNat (find_pos (get_label a) labs) - Int.ofNat pos

/- HOL4:
  (enc_lines_again labs ffis pos enc [] (acc,ok) = (REVERSE acc,pos,ok:bool)) /\
  (enc_lines_again labs ffis pos enc ((Label k1 k2 l)::xs) (acc,ok) =
     enc_lines_again labs ffis (pos+l) enc xs ((Label k1 k2 l)::acc,ok)) /\
  (enc_lines_again labs ffis pos enc ((Asm x1 x2 l)::xs) (acc,ok) =
     enc_lines_again labs ffis (pos+l) enc xs ((Asm x1 x2 l) :: acc,ok)) /\
  (enc_lines_again labs ffis pos enc ((LabAsm a w bytes l)::xs) (acc,ok) =
     let w1 = get_jump_offset a ffis labs pos in
       if w = w1 then
         enc_lines_again labs ffis (pos + l) enc xs ((LabAsm a w bytes l)::acc,ok)
       else
         let bs = enc (lab_inst w1 a) in
         let l1 = MAX (LENGTH bs) l in
           enc_lines_again labs ffis (pos + l1) enc xs
             ((LabAsm a w1 bs l1)::acc, ok /\ (l1 = l)))
-/
def enc_lines_again (labs : num_map (num_map Nat)) (ffis : List ffiname) :
    Nat → (asm.asm → List word8) → List line → List line × Prop → List line × Nat × Prop
  | pos, _, [], (acc, ok) => (acc.reverse, pos, ok)
  | pos, enc, .Label k1 k2 l :: xs, (acc, ok) =>
      enc_lines_again labs ffis (pos + l) enc xs (.Label k1 k2 l :: acc, ok)
  | pos, enc, .Asm x1 x2 l :: xs, (acc, ok) =>
      enc_lines_again labs ffis (pos + l) enc xs (.Asm x1 x2 l :: acc, ok)
  | pos, enc, .LabAsm a w bytes l :: xs, (acc, ok) =>
      let w1 := get_jump_offset a ffis labs pos
      if w = w1 then
        enc_lines_again labs ffis (pos + l) enc xs (.LabAsm a w bytes l :: acc, ok)
      else
        let bs := enc (lab_inst w1 a)
        let l1 := MAX bs.length l
        enc_lines_again labs ffis (pos + l1) enc xs (.LabAsm a w1 bs l1 :: acc, ok ∧ l1 = l)

/- HOL4:
  (enc_secs_again pos labs ffis enc [] = ([],T)) /\
  (enc_secs_again pos labs ffis enc ((Section s lines md)::rest) =
     let (lines1,pos1,ok) = enc_lines_again labs ffis pos enc lines ([],T) in
     let (rest1,ok1) = enc_secs_again pos1 labs ffis enc rest in
       ((Section s lines1 md)::rest1,ok /\ ok1))
-/
def enc_secs_again : Nat → num_map (num_map Nat) → List ffiname →
    (asm.asm → List word8) → prog → prog × Prop
  | _, _, _, _, [] => ([], True)
  | pos, labs, ffis, enc, .Section s lines md :: rest =>
      let (lines1, pos1, ok) := enc_lines_again labs ffis pos enc lines ([], True)
      let (rest1, ok1) := enc_secs_again pos1 labs ffis enc rest
      (.Section s lines1 md :: rest1, ok ∧ ok1)

/- HOL4:
  (lines_upd_lab_len pos [] acc = (REVERSE acc,pos)) /\
  (lines_upd_lab_len pos ((Label k1 k2 l)::xs) acc =
     let l1 = if EVEN pos then 0 else 1 in
       lines_upd_lab_len (pos+l1) xs ((Label k1 k2 l1::acc))) /\
  (lines_upd_lab_len pos ((Asm x1 x2 l)::xs) acc =
     lines_upd_lab_len (pos+l) xs ((Asm x1 x2 l) :: acc)) /\
  (lines_upd_lab_len pos ((LabAsm a w bytes l)::xs) acc =
     lines_upd_lab_len (pos+l) xs ((LabAsm a w bytes l) :: acc))
-/
def lines_upd_lab_len : Nat → List line → List line → List line × Nat
  | pos, [], acc => (acc.reverse, pos)
  | pos, .Label k1 k2 _ :: xs, acc =>
      let l1 := if EVEN pos then 0 else 1
      lines_upd_lab_len (pos + l1) xs (.Label k1 k2 l1 :: acc)
  | pos, .Asm x1 x2 l :: xs, acc =>
      lines_upd_lab_len (pos + l) xs (.Asm x1 x2 l :: acc)
  | pos, .LabAsm a w bytes l :: xs, acc =>
      lines_upd_lab_len (pos + l) xs (.LabAsm a w bytes l :: acc)

/- HOL4:
  (upd_lab_len pos [] = []) /\
  (upd_lab_len pos ((Section s lines md)::rest) =
     let (lines1,pos1) = lines_upd_lab_len pos lines [] in
     let rest1 = upd_lab_len pos1 rest in
       (Section s lines1 md)::rest1)
-/
def upd_lab_len : Nat → prog → prog
  | _, [] => []
  | pos, .Section s lines md :: rest =>
      let (lines1, pos1) := lines_upd_lab_len pos lines []
      let rest1 := upd_lab_len pos1 rest
      .Section s lines1 md :: rest1

/- HOL4:
  (line_ok_light (c:asm_config) (Label _ _ l) <=> T) /\
  (line_ok_light c (Asm b bytes l) <=> T) /\
  (line_ok_light c (LabAsm Halt w bytes l) <=>
     asm_ok (Jump w) c) /\
  (line_ok_light c (LabAsm Install w bytes l) <=>
     asm_ok (Jump w) c) /\
  (line_ok_light c (LabAsm (CallFFI index) w bytes l) <=>
     asm_ok (Jump w) c) /\
  (line_ok_light c (LabAsm (Call v24) w bytes l) <=>
     F (* Call not yet supported *)) /\
  (line_ok_light c (LabAsm a w bytes l) <=>
     asm_ok (lab_inst w a) c)
-/
def line_ok_light (c : asm_config) : line → Prop
  | .Label _ _ _ | .Asm _ _ _ => True
  | .LabAsm .Halt w _ _ | .LabAsm .Install w _ _
  | .LabAsm (.CallFFI _) w _ _ => asm_ok (.Jump w) c
  | .LabAsm (.Call _) _ _ _ => False
  | .LabAsm a w _ _ => asm_ok (lab_inst w a) c

/- HOL4:
  sec_ok_light c (Section k ls _) ⇔
    EVERY (line_ok_light c) ls
-/
def sec_ok_light (c : asm_config) : sec → Prop
  | .Section _ ls _ => EVERY (line_ok_light c) ls

/- HOL4: Overload all_enc_ok_light = ``λc ls. EVERY (sec_ok_light c) ls`` -/
abbrev all_enc_ok_light (c : asm_config) (ls : prog) : Prop :=
  EVERY (sec_ok_light c) ls

/- HOL4:
  pad_bytes bytes len nop =
    let len_bytes = LENGTH bytes in
      if len <= len_bytes then bytes else
        TAKE len (bytes ++ FLAT (REPLICATE len nop))
-/
def pad_bytes {α : Type} (bytes : List α) (len : Nat) (nop : List α) : List α :=
  let len_bytes := bytes.length
  if len ≤ len_bytes then bytes
  else TAKE len (bytes ++ FLAT (REPLICATE len nop))

/- HOL4:
  (add_nop nop [] = []) /\
  (add_nop nop ((Label l1 l2 len)::xs) =
    (Label l1 l2 len)::add_nop nop xs) /\
  (add_nop nop ((Asm x bytes len)::xs) =
    Asm x (bytes ++ nop) (len+1) :: xs) /\
  (add_nop nop ((LabAsm y w bytes len)::xs) =
    LabAsm y w (bytes ++ nop) (len+1) :: xs)
-/
def add_nop (nop : List word8) : List line → List line
  | [] => []
  | .Label l1 l2 len :: xs => .Label l1 l2 len :: add_nop nop xs
  | .Asm x bytes len :: xs => .Asm x (bytes ++ nop) (len + 1) :: xs
  | .LabAsm y w bytes len :: xs => .LabAsm y w (bytes ++ nop) (len + 1) :: xs

/- HOL4:
  (pad_section nop [] aux = REVERSE aux) /\
  (pad_section nop ((Label l1 l2 len)::xs) aux =
     pad_section nop xs ((Label l1 l2 0)::
     if len = 0 then aux else add_nop nop aux)) /\
  (pad_section nop ((Asm x bytes len)::xs) aux =
     pad_section nop xs (Asm x (pad_bytes bytes len nop) len::aux)) /\
  (pad_section nop ((LabAsm y w bytes len)::xs) aux =
     pad_section nop xs (LabAsm y w (pad_bytes bytes len nop) len::aux))
-/
def pad_section (nop : List word8) : List line → List line → List line
  | [], aux => aux.reverse
  | .Label l1 l2 len :: xs, aux =>
      pad_section nop xs (.Label l1 l2 0 :: (if len = 0 then aux else add_nop nop aux))
  | .Asm x bytes len :: xs, aux =>
      pad_section nop xs (.Asm x (pad_bytes bytes len nop) len :: aux)
  | .LabAsm y w bytes len :: xs, aux =>
      pad_section nop xs (.LabAsm y w (pad_bytes bytes len nop) len :: aux)

/- HOL4:
(pad_code nop [] = []) /\
(pad_code nop ((Section n xs md)::ys) =
  Section n (pad_section nop xs []) md :: pad_code nop ys)
-/
def pad_code (nop : List word8) : prog → prog
  | [] => []
  | .Section n xs md :: ys => .Section n (pad_section nop xs []) md :: pad_code nop ys

/- HOL4:
  (sec_length [] k = k) /\
  (sec_length ((Label _ _ l)::xs) k = sec_length xs (k+l)) /\
  (sec_length ((Asm x1 x2 l)::xs) k = sec_length xs (k+l)) /\
  (sec_length ((LabAsm a w bytes l)::xs) k = sec_length xs (k+l))
-/
def sec_length : List line → Nat → Nat
  | [], k => k
  | .Label _ _ l :: xs, k
  | .Asm _ _ l :: xs, k
  | .LabAsm _ _ _ l :: xs, k => sec_length xs (k + l)

/- HOL4:
  (get_symbols pos [] = []) /\
  (get_symbols pos ((Section k l (Metadata name _))::secs) =
    let len = sec_length l 0 in (name, pos, len)::get_symbols (pos+len) secs)
-/
def get_symbols : Nat → prog → List (mlstring.mlstring × Nat × Nat)
  | _, [] => []
  | pos, .Section _ l (.Metadata name _) :: secs =>
      let len := sec_length l 0
      (name, pos, len) :: get_symbols (pos + len) secs

/- HOL4:
  (zero_labs_acc_of (LocValue _ (Lab n1 n2)) acc =
    if n2 = 0 then insert n1 () acc else acc) ∧
  (zero_labs_acc_of (Jump (Lab n1 n2)) acc =
    if n2 = 0 then insert n1 () acc else acc) ∧
  (zero_labs_acc_of (JumpCmp _ _ _ (Lab n1 n2)) acc =
    if n2 = 0 then insert n1 () acc else acc) ∧
  (zero_labs_acc_of _ acc = acc)
-/
def zero_labs_acc_of : asm_with_lab → num_set → num_set
  | .LocValue _ (.Lab n1 n2), acc
  | .Jump (.Lab n1 n2), acc
  | .JumpCmp _ _ _ (.Lab n1 n2), acc =>
      if n2 = 0 then sptree.insert n1 () acc else acc
  | _, acc => acc

/- HOL4:
  line_get_zero_labs_acc (LabAsm a _ _ _) acc = zero_labs_acc_of a acc ∧
  line_get_zero_labs_acc _ acc = acc
-/
def line_get_zero_labs_acc : line → num_set → num_set
  | .LabAsm a _ _ _, acc => zero_labs_acc_of a acc
  | _, acc => acc

/- HOL4:
  sec_get_zero_labs_acc (Section _ lines _) acc =
    FOLDR line_get_zero_labs_acc acc lines
-/
def sec_get_zero_labs_acc : sec → num_set → num_set
  | .Section _ lines _, acc => FOLDR line_get_zero_labs_acc acc lines

/- HOL4:
  get_zero_labs_acc code =
    FOLDR sec_get_zero_labs_acc LN code
-/
def get_zero_labs_acc (code : prog) : num_set :=
  FOLDR sec_get_zero_labs_acc LN code

/- HOL4:
  zero_labs_acc_exist labs code ⇔
    let zlabs = toAList (get_zero_labs_acc code)
    in
    EVERY ( λ(n,_).
    case lookup n labs of
    | NONE => F
    | SOME l => lookup 0 l ≠ NONE) zlabs
-/
def zero_labs_acc_exist {α : Type} (labs : num_map (num_map α)) (code : prog) : Prop :=
  let zlabs := sptree.toAList (get_zero_labs_acc code)
  EVERY (fun (n, _) =>
    match sptree.lookup n labs with
    | none => False
    | some l => sptree.lookup 0 l ≠ none) zlabs

/- HOL4:
  remove_labels_loop clock c pos init_labs ffis sec_list =
    (* compute labels *)
    let labs = compute_labels_alt pos sec_list init_labs in
    (* update encodings and lengths (but not label lengths) *)
    let (sec_list,done) = enc_secs_again pos labs ffis c.encode sec_list in
      (* done ==> labs are still fine *)
      if done then
        (* adjust label lengths *)
        let sec_list = upd_lab_len pos sec_list in
        (* compute labels again *)
        let labs = compute_labels_alt pos sec_list init_labs in
        (* update encodings *)
        let (sec_list,done) = enc_secs_again pos labs ffis c.encode sec_list in
        (* move label padding into instructions *)
        let sec_list = pad_code (c.encode (Inst Skip)) sec_list in
        (* it ought to be impossible for done to be false here *)
          if done /\ all_enc_ok_light c sec_list ∧
             zero_labs_acc_exist labs sec_list
          then SOME (sec_list,labs)
          else NONE
      else
        (* repeat *)
        if clock = 0:num then NONE else
          remove_labels_loop (clock-1) c pos init_labs ffis sec_list
-/
def remove_labels_loop (clock : Nat) (c : asm_config) (pos : Nat)
    (init_labs : num_map (num_map Nat)) (ffis : List ffiname) (sec_list : prog) :
    Option (prog × num_map (num_map Nat)) :=
  let labs := compute_labels_alt pos sec_list init_labs
  let (sec_list, done) := enc_secs_again pos labs ffis c.encode sec_list
  if done then
    let sec_list := upd_lab_len pos sec_list
    let labs := compute_labels_alt pos sec_list init_labs
    let (sec_list, done) := enc_secs_again pos labs ffis c.encode sec_list
    let sec_list := pad_code (c.encode (.Inst .Skip)) sec_list
    if done ∧ all_enc_ok_light c sec_list ∧ zero_labs_acc_exist labs sec_list then
      some (sec_list, labs)
    else none
  else
    match clock with
    | 0 => none
    | n + 1 => remove_labels_loop n c pos init_labs ffis sec_list
termination_by structural clock

/- HOL4:
  remove_labels init_clock c pos labs ffis sec_list =
    remove_labels_loop init_clock c pos labs ffis (enc_sec_list c.encode sec_list)
-/
def remove_labels (init_clock : Nat) (c : asm_config) (pos : Nat)
    (labs : num_map (num_map Nat)) (ffis : List ffiname) (sec_list : prog) :
    Option (prog × num_map (num_map Nat)) :=
  remove_labels_loop init_clock c pos labs ffis (enc_sec_list c.encode sec_list)

/- HOL4:
  (line_bytes (Label _ _ _) = []) /\
  (line_bytes (Asm _ bytes _) = bytes) /\
  (line_bytes (LabAsm _ _ bytes _) = bytes)
-/
def line_bytes : line → List word8
  | .Label _ _ _ => []
  | .Asm _ bytes _ | .LabAsm _ _ bytes _ => bytes

/- HOL4:
  (prog_to_bytes [] = []) /\
  (prog_to_bytes ((Section k [] md)::xs) = prog_to_bytes xs) /\
  (prog_to_bytes ((Section k (y::ys) md)::xs) =
     line_bytes y ++ prog_to_bytes ((Section k ys md)::xs))
-/
def prog_to_bytes : prog → List word8
  | [] => []
  | .Section _ [] _ :: xs => prog_to_bytes xs
  | .Section k (y :: ys) md :: xs =>
      line_bytes y ++ prog_to_bytes (.Section k ys md :: xs)
termination_by code => sizeOf code
decreasing_by all_goals simp_wf <;> omega

/- HOL4:
Datatype:
  shmem_info_num
  = <| entry_pc: num
       ; nbytes: word8
       ; addr_reg: num
       ; addr_off: int
       ; reg: num
       ; exit_pc: num
    |>
End
-/
structure shmem_info_num where
  entry_pc : Nat
  nbytes : word8
  addr_reg : Nat
  addr_off : Int
  reg : Nat
  exit_pc : Nat
  deriving Inhabited

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with entry_pc updated_by f = shmem_info_num (f n) c n0 i n1 n2 -/
def shmem_info_num.entry_pc_fupd (f : Nat → Nat) (s : shmem_info_num) : shmem_info_num :=
  { s with entry_pc := f s.entry_pc }

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with nbytes updated_by f = shmem_info_num n (f c) n0 i n1 n2 -/
def shmem_info_num.nbytes_fupd (f : word8 → word8) (s : shmem_info_num) : shmem_info_num :=
  { s with nbytes := f s.nbytes }

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with addr_reg updated_by f = shmem_info_num n c (f n0) i n1 n2 -/
def shmem_info_num.addr_reg_fupd (f : Nat → Nat) (s : shmem_info_num) : shmem_info_num :=
  { s with addr_reg := f s.addr_reg }

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with addr_off updated_by f = shmem_info_num n c n0 (f i) n1 n2 -/
def shmem_info_num.addr_off_fupd (f : Int → Int) (s : shmem_info_num) : shmem_info_num :=
  { s with addr_off := f s.addr_off }

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with reg updated_by f = shmem_info_num n c n0 i (f n1) n2 -/
def shmem_info_num.reg_fupd (f : Nat → Nat) (s : shmem_info_num) : shmem_info_num :=
  { s with reg := f s.reg }

/- HOL4: ∀f n c n0 i n1 n2. shmem_info_num n c n0 i n1 n2 with exit_pc updated_by f = shmem_info_num n c n0 i n1 (f n2) -/
def shmem_info_num.exit_pc_fupd (f : Nat → Nat) (s : shmem_info_num) : shmem_info_num :=
  { s with exit_pc := f s.exit_pc }

/- HOL4: ∀a0 a1 a2 a3 a4 a5. shmem_info_num_size (shmem_info_num a0 a1 a2 a3 a4 a5) = 1 + (a0 + (w2n a1 + (a2 + (a4 + a5)))) -/
def shmem_info_num_size (s : shmem_info_num) : Nat :=
  1 + (s.entry_pc + (w2n s.nbytes + (s.addr_reg + (s.reg + s.exit_pc))))

/- HOL4: ∀a0 a1 a2 a3 a4 a5 f. shmem_info_num_CASE (shmem_info_num a0 a1 a2 a3 a4 a5) f = f a0 a1 a2 a3 a4 a5 -/
def shmem_info_num_CASE {α : Type} (s : shmem_info_num)
    (f : Nat → word8 → Nat → Int → Nat → Nat → α) : α :=
  f s.entry_pc s.nbytes s.addr_reg s.addr_off s.reg s.exit_pc

/- HOL4: (∀a. shmem_info_num_ABS (shmem_info_num_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ shmem_info_num_REP (shmem_info_num_ABS r) = r -/
opaque shmem_info_num_bij : HOL.Aux.DatatypeBijection
    (Nat × word8 × Nat × Int × Nat × Nat) shmem_info_num := {
  abs := fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩
  rep := fun s => (s.entry_pc, s.nbytes, s.addr_reg, s.addr_off, s.reg, s.exit_pc)
  abs_rep := by intro s; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. shmem_info_num_ABS (shmem_info_num_REP a) = a -/
def shmem_info_num_ABS := shmem_info_num_bij.abs

/- HOL4: ∀r. (λx. T) r ⇔ shmem_info_num_REP (shmem_info_num_ABS r) = r -/
def shmem_info_num_REP := shmem_info_num_bij.rep

/- HOL4: shmem_info_num_CONS = shmem_info_num_ABS -/
abbrev shmem_info_num_CONS := shmem_info_num_ABS

/- HOL4:
Datatype:
  config = <|
    labels : num num_map num_map
    ; sec_pos_len : (mlstring # num # num) list
    ; pos : num
    ; init_clock : num
    ; ffi_names : ffiname list option
    ; shmem_extra: shmem_info_num list
    ; hash_size : num
    |>
End
-/
structure config where
  labels : num_map (num_map Nat)
  sec_pos_len : List (mlstring.mlstring × Nat × Nat)
  pos : Nat
  init_clock : Nat
  ffi_names : Option (List ffiname)
  shmem_extra : List shmem_info_num
  hash_size : Nat
  deriving Inhabited

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with labels updated_by f = config (f s) l n n0 $o l0 n1 -/
def config.labels_fupd (f : num_map (num_map Nat) → num_map (num_map Nat)) (c : config) :
    config := { c with labels := f c.labels }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with sec_pos_len updated_by f = config s (f l) n n0 $o l0 n1 -/
def config.sec_pos_len_fupd
    (f : List (mlstring.mlstring × Nat × Nat) → List (mlstring.mlstring × Nat × Nat))
    (c : config) : config := { c with sec_pos_len := f c.sec_pos_len }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with pos updated_by f = config s l (f n) n0 $o l0 n1 -/
def config.pos_fupd (f : Nat → Nat) (c : config) : config :=
  { c with pos := f c.pos }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with init_clock updated_by f = config s l n (f n0) $o l0 n1 -/
def config.init_clock_fupd (f : Nat → Nat) (c : config) : config :=
  { c with init_clock := f c.init_clock }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with ffi_names updated_by f = config s l n n0 (f $o) l0 n1 -/
def config.ffi_names_fupd (f : Option (List ffiname) → Option (List ffiname)) (c : config) :
    config := { c with ffi_names := f c.ffi_names }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with shmem_extra updated_by f = config s l n n0 $o (f l0) n1 -/
def config.shmem_extra_fupd (f : List shmem_info_num → List shmem_info_num) (c : config) :
    config := { c with shmem_extra := f c.shmem_extra }

/- HOL4: ∀f s l n n0 $o l0 n1. config s l n n0 $o l0 n1 with hash_size updated_by f = config s l n n0 $o l0 (f n1) -/
def config.hash_size_fupd (f : Nat → Nat) (c : config) : config :=
  { c with hash_size := f c.hash_size }

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6.
    config_size (config a0 a1 a2 a3 a4 a5 a6) =
    1 +
    (spt_size (spt_size (λx. x)) a0 +
     (list_size (pair_size mlstring_size (pair_size (λx. x) (λx. x))) a1 +
      (a2 + (a3 + (option_size (list_size ffiname_size) a4 + (list_size shmem_info_num_size a5 + a6))))))
-/
def config_size (c : config) : Nat :=
  1 + (sptree.spt_size (sptree.spt_size id) c.labels +
    (list_size (pair_size mlstring.mlstring_size (pair_size id id)) c.sec_pos_len +
      (c.pos + (c.init_clock + (option_size (list_size ffiname_size) c.ffi_names +
        (list_size shmem_info_num_size c.shmem_extra + c.hash_size))))))

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 f. config_CASE (config a0 a1 a2 a3 a4 a5 a6) f = f a0 a1 a2 a3 a4 a5 a6 -/
def config_CASE {α : Type} (c : config)
    (f : num_map (num_map Nat) → List (mlstring.mlstring × Nat × Nat) → Nat → Nat →
      Option (List ffiname) → List shmem_info_num → Nat → α) : α :=
  f c.labels c.sec_pos_len c.pos c.init_clock c.ffi_names c.shmem_extra c.hash_size

/- HOL4: (∀a. config_ABS (config_REP a) = a) ∧ ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection
    (num_map (num_map Nat) × List (mlstring.mlstring × Nat × Nat) × Nat × Nat ×
      Option (List ffiname) × List shmem_info_num × Nat) config := {
  abs := fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩
  rep := fun c => (c.labels, c.sec_pos_len, c.pos, c.init_clock, c.ffi_names, c.shmem_extra, c.hash_size)
  abs_rep := by intro c; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. config_ABS (config_REP a) = a -/
def config_ABS := config_bij.abs

/- HOL4: ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
def config_REP := config_bij.rep

/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4:
  (list_add_if_fresh e [] = [e]) /\
  (list_add_if_fresh e (f::r) =
    if e = f then f::r else f::list_add_if_fresh e r)
-/
def list_add_if_fresh {α : Type} (e : α) : List α → List α
  | [] => [e]
  | f :: r => if e = f then f :: r else f :: list_add_if_fresh e r

/- HOL4:
  (find_ffi_names [] = []) /\
  (find_ffi_names (Section k [] md::rest) =
     find_ffi_names rest) /\
  (find_ffi_names (Section k (x::xs) md::rest) =
   (case x of LabAsm (CallFFI s) _ _ _ =>
       list_add_if_fresh (ExtCall s) (find_ffi_names (Section k xs md::rest))
   | _ => find_ffi_names (Section k xs md::rest)))
-/
def find_ffi_names : prog → List ffiname
  | [] => []
  | .Section _ [] _ :: rest => find_ffi_names rest
  | .Section k (x :: xs) md :: rest =>
      let names := find_ffi_names (.Section k xs md :: rest)
      match x with
      | .LabAsm (.CallFFI s) _ _ _ => list_add_if_fresh (ExtCall s) names
      | _ => names
termination_by code => sizeOf code
decreasing_by all_goals simp_wf <;> omega

/- HOL4:
  get_memop_info Load = (MappedRead, 0w:word8) /\
  get_memop_info Load32 = (MappedRead,4w) /\
  get_memop_info Load16 = (MappedRead,2w) /\
  get_memop_info Load8 = (MappedRead,1w) /\
  get_memop_info Store = (MappedWrite, 0w) /\
  get_memop_info Store32 = (MappedWrite,4w) /\
  get_memop_info Store16 = (MappedWrite,2w) /\
  get_memop_info Store8 =(MappedWrite,1w)
-/
def get_memop_info : asm.memop → shmem_op × word8
  | .Load => (MappedRead, 0)
  | .Load32 => (MappedRead, 4)
  | .Load16 => (MappedRead, 2)
  | .Load8 => (MappedRead, 1)
  | .Store => (MappedWrite, 0)
  | .Store32 => (MappedWrite, 4)
  | .Store16 => (MappedWrite, 2)
  | .Store8 => (MappedWrite, 1)

/- HOL4:
  (get_shmem_info ([]:prog) pos ffi_names (shmem_info: shmem_info_num list) =
    (ffi_names, shmem_info)) /\
  (get_shmem_info (Section k [] md::rest) pos ffi_names shmem_info =
    get_shmem_info rest pos ffi_names shmem_info) /\
  (get_shmem_info (Section k ((Label _ _ _)::xs) md::rest) pos ffi_names shmem_info =
    get_shmem_info (Section k xs md::rest) pos ffi_names shmem_info) /\
  (get_shmem_info (Section k ((Asm (ShareMem m r ad) bytes _)::xs) md::rest) pos
  ffi_names shmem_info =
    let (name,nb) = get_memop_info m in
    get_shmem_info (Section k xs md::rest) (pos+LENGTH bytes)
      (ffi_names ++ [SharedMem name])
      (shmem_info ++
      [
        <|entry_pc:=pos
        ; nbytes:=nb
        ; addr_reg := (case ad of Addr r off => r)
        ; addr_off := (case ad of Addr r off => off)
        ; reg:=r
        ; exit_pc:=pos+LENGTH bytes|>
      ]
      )) /\
  (get_shmem_info (Section k ((LabAsm _ _ bytes _)::xs) md::rest) pos ffi_names shmem_info =
    get_shmem_info (Section k xs md::rest) (pos+LENGTH bytes) ffi_names shmem_info) /\
  (get_shmem_info (Section k ((Asm _ bytes _)::xs) md::rest) pos ffi_names shmem_info =
    get_shmem_info (Section k xs md::rest) (pos+LENGTH bytes) ffi_names shmem_info)
-/
def get_shmem_info : prog → Nat → List ffiname → List shmem_info_num →
    List ffiname × List shmem_info_num
  | [], _, ffi_names, shmem_info => (ffi_names, shmem_info)
  | .Section _ [] _ :: rest, pos, ffi_names, shmem_info =>
      get_shmem_info rest pos ffi_names shmem_info
  | .Section k (.Label _ _ _ :: xs) md :: rest, pos, ffi_names, shmem_info =>
      get_shmem_info (.Section k xs md :: rest) pos ffi_names shmem_info
  | .Section k (.Asm (.ShareMem m r (.Addr base off)) bytes _ :: xs) md :: rest,
      pos, ffi_names, shmem_info =>
      let (name, nb) := get_memop_info m
      let info : shmem_info_num := {
        entry_pc := pos
        nbytes := nb
        addr_reg := base
        addr_off := off
        reg := r
        exit_pc := pos + bytes.length
      }
      get_shmem_info (.Section k xs md :: rest) (pos + bytes.length)
        (ffi_names ++ [SharedMem name]) (shmem_info ++ [info])
  | .Section k (.LabAsm _ _ bytes _ :: xs) md :: rest, pos, ffi_names, shmem_info
  | .Section k (.Asm (.Asmi _) bytes _ :: xs) md :: rest, pos, ffi_names, shmem_info =>
      get_shmem_info (.Section k xs md :: rest) (pos + bytes.length) ffi_names shmem_info
termination_by code _ _ _ => sizeOf code
decreasing_by all_goals simp_wf <;> omega

/- HOL4:
  compile_lab asm_conf c sec_list =
    let current_ffis = find_ffi_names sec_list in
    let (ffis,ffis_ok) =
        (case c.ffi_names of
         | SOME ffis => (ffis, list_subset current_ffis ffis)
         | _ => (current_ffis,T))
    in
    if ffis_ok then
      case remove_labels c.init_clock asm_conf c.pos c.labels ffis sec_list of
      | SOME (sec_list,l1) =>
          let bytes = prog_to_bytes sec_list in
          let (new_ffis,shmem_infos) = get_shmem_info sec_list c.pos [] [] in
          SOME (bytes,
                c with <| labels := l1;
                          pos := LENGTH bytes + c.pos;
                          sec_pos_len := get_symbols c.pos sec_list;
                          ffi_names := SOME (ffis ++ new_ffis) ;
                          shmem_extra := shmem_infos |>)
      | NONE => NONE
    else NONE
-/
def compile_lab (asm_conf : asm_config) (c : config) (sec_list : prog) :
    Option (List word8 × config) :=
  let current_ffis := find_ffi_names sec_list
  let (ffis, ffis_ok) :=
    match c.ffi_names with
    | some ffis => (ffis, misc.list_subset current_ffis ffis)
    | none => (current_ffis, True)
  if ffis_ok then
    match remove_labels c.init_clock asm_conf c.pos c.labels ffis sec_list with
    | some (sec_list, l1) =>
        let bytes := prog_to_bytes sec_list
        let (new_ffis, shmem_infos) := get_shmem_info sec_list c.pos [] []
        some (bytes, { c with
          labels := l1
          pos := bytes.length + c.pos
          sec_pos_len := get_symbols c.pos sec_list
          ffi_names := some (ffis ++ new_ffis)
          shmem_extra := shmem_infos })
    | none => none
  else none

/- HOL4:
  compile asm_conf c sec_list = compile_lab asm_conf c (filter_skip sec_list)
-/
def compile (asm_conf : asm_config) (c : config) (sec_list : prog) :
    Option (List word8 × config) :=
  compile_lab asm_conf c (filter_skip sec_list)

/- HOL4:
   ∀ls. prog_to_bytes ls = FLAT
          (MAP (FLAT o MAP line_bytes o Section_lines) ls)
-/
theorem prog_to_bytes_MAP :
    ∀ ls : labLang.prog,
      prog_to_bytes ls = FLAT (MAP (FLAT ∘ MAP line_bytes ∘ labLang.Section_lines) ls) := by
  intro ls
  induction ls with
  | nil => rw [prog_to_bytes]; rfl
  | cons sec rest ih =>
    obtain ⟨k, lines, md⟩ := sec
    simp only [MAP, List.map_cons, FLAT, Function.comp_apply, labLang.Section_lines]
    induction lines with
    | nil => rw [prog_to_bytes]; exact ih
    | cons y ys ihLines =>
      rw [prog_to_bytes, ihLines, List.map_cons, FLAT, List.append_assoc]

end lab_to_target

/-! ## More theorems of the script -/

namespace lab_to_target
open Classical
open HOL
open backend_common (metadata)
open labLang (Section Section_lines Section_metadata Section_num line sec)

/- HOL4: pad_code nop = MAP (λx. Section (Section_num x) (pad_section nop (Section_lines x) []) (Section_metadata x)) -/
theorem pad_code_MAP (nop : List (word (Fin 8))) :
    pad_code nop = MAP fun x => Section (Section_num x) (pad_section nop (Section_lines x) []) (Section_metadata x) := by
  funext sections
  induction sections with
  | nil => rfl
  | cons sec rest ih =>
    obtain ⟨n, lines, md⟩ := sec
    rw [pad_code, ih]
    rfl

end lab_to_target
