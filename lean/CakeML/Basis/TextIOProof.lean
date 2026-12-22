-- Translation of CakeML `basis/TextIOProofScript.sml` (milestone 7).
import CakeML.Characteristic.CfMain
import CakeML.Characteristic.CfLetAuto
import CakeML.Translator.Monadic.CfMonad
import CakeML.Basis.Pure.Mllist
import CakeML.Basis.FsFFI
import CakeML.Basis.FsFFIProps
import CakeML.Basis.Word8Prog
import CakeML.Basis.Word8ArrayProof
import CakeML.Basis.TextIOProg
import CakeML.Basis.MarshallingProg
import CakeML.Basis.Marshalling
import CakeML.Aux.M7PartA.Calls
import CakeML.Aux.M7PartA.Size
import CakeML.Aux.M7PartA.All
import CakeML.Aux.M7PartA.Buffer
import CakeML.Aux.M7PartA.Chars
import CakeML.Aux.M7PartA.Scan
import CakeML.Aux.M7PartA.Until
import CakeML.Aux.M7PartA.Copy
import CakeML.Aux.M7PartA.Refill
import CakeML.Aux.M7PartA.Extend
import CakeML.Aux.M7PartA.BuffRead
import CakeML.Aux.M7PartA.Output
import CakeML.Aux.M7PartA.Files
import CakeML.Aux.M7PartA.Open
import CakeML.Aux.M7PartA.Optional
import CakeML.Aux.M7PartA.Collect
import CakeML.Aux.M7PartA.Folds
import CakeML.Aux.M7PartA.Loops
import CakeML.Aux.M7PartA.Sequences
import CakeML.Aux.M7PartA.Alloc
import CakeML.Aux.M7PartA.Byte
import CakeML.Aux.M7PartA.Write
import CakeML.Aux.M7PartA.Single
import CakeML.Aux.M7PartA.Chunk
import CakeML.Aux.M7PartA.Close
import CakeML.Aux.M7PartA.Opening
import CakeML.Aux.M7PartA.Read
import CakeML.Aux.M7PartA.Retry
import CakeML.Aux.M7PartA.Raw
import CakeML.Aux.M7PartA.Line
import CakeML.Aux.M7PartA.Input
import CakeML.Aux.M7PartA.Tokens

noncomputable section
open Classical
namespace TextIOProof
open HOL mlstring cfHeapsBase set_sep semanticPrimitives ml_monadBase
open ml_translator (STRING_TYPE NUM UNIT_TYPE)
open fsFFI Marshalling TextIOProg
open fsFFIProps hiding lineForwardFD
variable {φ : Type}

/- HOL4: Definition IOFS_iobuff_def:
  IOFS_iobuff =
    SEP_EXISTS v. W8ARRAY iobuff_loc v * cond (LENGTH v >= 2052) -/
def IOFS_iobuff : hprop :=
  SEP_EXISTS fun v => STAR (W8ARRAY iobuff_loc v) (cond (LENGTH v ≥ 2052))

/- HOL4: Definition IOFS_def:
  IOFS fs = IOx (fs_ffi_part) fs * IOFS_iobuff * &wfFS fs -/
def IOFS (fs : IO_fs) : hprop := STAR (STAR (IOx fs_ffi_part fs) IOFS_iobuff) (cond (wfFS fs))

/- HOL4: Definition IOFS_WO_iobuff_def:
  IOFS_WO_iobuff fs = IOx (fs_ffi_part) fs * &wfFS fs -/
def IOFS_WO_iobuff (fs : IO_fs) : hprop := STAR (IOx fs_ffi_part fs) (cond (wfFS fs))

/- HOL4: Definition STDIO_def:
 STDIO fs = (SEP_EXISTS ll. IOFS (fs with numchars := ll)) *
   &STD_streams fs -/
def STDIO (fs : IO_fs) : hprop :=
  STAR (SEP_EXISTS fun ll => IOFS { fs with numchars := ll }) (cond (STD_streams fs))

/- HOL4: Definition MONAD_IO_def:
  MONAD_IO fs = STDIO fs * &hasFreeFD fs -/
def MONAD_IO (fs : IO_fs) : hprop := STAR (STDIO fs) (cond (hasFreeFD fs))

/- HOL4: Definition FILENAME_def:
  FILENAME s sv =
    (STRING_TYPE s sv ∧
     ¬MEM (CHR 0) (explode s) ∧
     strlen s < 256 * 256) -/
def FILENAME (s : mlstring) (sv : v) : Prop :=
  STRING_TYPE s sv ∧ ¬ MEM (CHR 0) (explode s) ∧ strlen s < 256 * 256

/- HOL4: Definition stdo_def:
  stdo fd name fs out =
    (ALOOKUP fs.infds fd = SOME(UStream(implode name),WriteMode,strlen out) /\
     ALOOKUP fs.inode_tbl (UStream(implode name)) = SOME (explode out)) -/
def stdo (fd : Nat) (name : List char) (fs : IO_fs) (out : mlstring) : Prop :=
  ALOOKUP fs.infds fd = some (UStream (implode name), WriteMode, strlen out) ∧
  ALOOKUP fs.inode_tbl (UStream (implode name)) = some (explode out)

/- HOL4: Overload stdout = ``stdo 1 "stdout"`` -/
abbrev stdout : IO_fs → mlstring → Prop := stdo 1 (lit "stdout")
/- HOL4: Overload stderr = ``stdo 2 "stderr"`` -/
abbrev stderr : IO_fs → mlstring → Prop := stdo 2 (lit "stderr")

/- HOL4: Definition up_stdo_def:
  up_stdo fd fs out = fsupdate fs fd 0 (strlen out) (explode out) -/
def up_stdo (fd : Nat) (fs : IO_fs) (out : mlstring) : IO_fs := fsupdate fs fd 0 (strlen out) (explode out)

/- HOL4: Overload up_stdout = ``up_stdo 1`` -/
abbrev up_stdout : IO_fs → mlstring → IO_fs := up_stdo 1
/- HOL4: Overload up_stderr = ``up_stdo 2`` -/
abbrev up_stderr : IO_fs → mlstring → IO_fs := up_stdo 2

/- HOL4: Definition add_stdo_def:
  add_stdo fd nm fs out = up_stdo fd fs ((@init. stdo fd nm fs init) ^ out) -/
def add_stdo (fd : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) : IO_fs :=
  up_stdo fd fs (strcat (SELECT fun init => stdo fd nm fs init) out)

/- HOL4: Overload add_stdout = ``add_stdo 1 "stdout"`` -/
abbrev add_stdout : IO_fs → mlstring → IO_fs := add_stdo 1 (lit "stdout")
/- HOL4: Overload add_stderr = ``add_stdo 2 "stderr"`` -/
abbrev add_stderr : IO_fs → mlstring → IO_fs := add_stdo 2 (lit "stderr")

/- HOL4: Definition stdin_def:
  stdin fs inp pos = (ALOOKUP fs.infds 0 = SOME(UStream «stdin»,ReadMode,pos) /\
                     ALOOKUP fs.inode_tbl (UStream «stdin»)= SOME inp) -/
def stdin (fs : IO_fs) (inp : List char) (pos : Nat) : Prop :=
  ALOOKUP fs.infds 0 = some (UStream (mlit "stdin"), ReadMode, pos) ∧
  ALOOKUP fs.inode_tbl (UStream (mlit "stdin")) = some inp

/- HOL4: Definition up_stdin_def:
  up_stdin inp pos fs = fsupdate fs 0 0 pos inp -/
def up_stdin (inp : List char) (pos : Nat) (fs : IO_fs) : IO_fs := fsupdate fs 0 0 pos inp

/- HOL4: Definition get_stdin_def:
  get_stdin fs = let (inp,pos) = @(inp,pos). stdin fs inp pos in DROP pos inp -/
def get_stdin (fs : IO_fs) : List char :=
  let (inp, pos) := SELECT fun (p : List char × Nat) => stdin fs p.1 p.2
  DROP pos inp

/- HOL4: Definition FD_def:
  FD fd fdv = (STRING_TYPE (implode(MAP (CHR ∘ w2n) (n2w8 fd))) fdv ∧ fd < 256**8) -/
def FD (fd : Nat) (fdv : v) : Prop :=
  STRING_TYPE (implode (MAP (CHR ∘ w2n) (n2w8 fd))) fdv ∧ fd < 256 ^ 8

/- HOL4: Definition INSTREAM_def:
  INSTREAM fd fdv <=>
    INSTREAM_TYPE (Instream (implode(MAP (CHR ∘ w2n) (n2w8 fd)))) fdv ∧
    fd < 256**8 -/
def INSTREAM (fd : Nat) (fdv : v) : Prop :=
  INSTREAM_TYPE (Instream (implode (MAP (CHR ∘ w2n) (n2w8 fd)))) fdv ∧ fd < 256 ^ 8

/- HOL4: Definition OUTSTREAM_def:
  OUTSTREAM fd fdv <=>
    OUTSTREAM_TYPE (Outstream (implode(MAP (CHR ∘ w2n) (n2w8 fd)))) fdv ∧
    fd < 256**8 -/
def OUTSTREAM (fd : Nat) (fdv : v) : Prop :=
  OUTSTREAM_TYPE (Outstream (implode (MAP (CHR ∘ w2n) (n2w8 fd)))) fdv ∧ fd < 256 ^ 8

/- HOL4: Definition REF_NUM_def:
  REF_NUM loc n =
    SEP_EXISTS v. REF loc v * & (NUM n v) -/
def REF_NUM (loc : v) (n : Nat) : hprop := SEP_EXISTS fun v => STAR (REF loc v) (cond (NUM n v))

/- HOL4: Definition instream_buffered_inv_def:
  instream_buffered_inv r w bcontent bactive =
      (1028 <= LENGTH bcontent  /\
       LENGTH bcontent < 256**2 /\
      4 <= w /\
      4 <= r /\
      r <= LENGTH bcontent /\
      w <= LENGTH bcontent /\
      r <= w /\
      LENGTH bactive = w - r /\
      LENGTH bactive < LENGTH bcontent /\
      bactive = TAKE (w-r) (DROP r bcontent)) -/
def instream_buffered_inv {α : Type} (r w : Nat) (bcontent bactive : List α) : Prop :=
  1028 ≤ LENGTH bcontent ∧ LENGTH bcontent < 256 ^ 2 ∧ 4 ≤ w ∧ 4 ≤ r ∧ r ≤ LENGTH bcontent ∧
  w ≤ LENGTH bcontent ∧ r ≤ w ∧ LENGTH bactive = w - r ∧ LENGTH bactive < LENGTH bcontent ∧
  bactive = TAKE (w - r) (DROP r bcontent)

/- HOL4: Overload TypeStamp_InstreamBuffered = “TypeStamp «InstreamBuffered» 35 0” -/
abbrev TypeStamp_InstreamBuffered : stamp := TypeStamp (mlit "InstreamBuffered") 35 0

/- HOL4: Definition INSTREAM_BUFFERED_def:
  INSTREAM_BUFFERED bactive is =
    SEP_EXISTS rr r wr w buff bcontent fd fdv.
      & (is = (Conv instreambuffered_con_stamp [fdv; rr; wr; buff]) /\
        INSTREAM fd fdv /\
        instream_buffered_inv r w bcontent bactive) *
      REF_NUM rr r *
      REF_NUM wr w *
      W8ARRAY buff bcontent -/
def INSTREAM_BUFFERED (bactive : List word8) (is : v) : hprop :=
  SEP_EXISTS fun rr => SEP_EXISTS fun r => SEP_EXISTS fun wr => SEP_EXISTS fun w =>
  SEP_EXISTS fun buff => SEP_EXISTS fun bcontent => SEP_EXISTS fun fd => SEP_EXISTS fun fdv =>
    STAR (STAR (STAR
      (cond (is = Conv instreambuffered_con_stamp [fdv, rr, wr, buff] ∧ INSTREAM fd fdv ∧
        instream_buffered_inv r w bcontent bactive))
      (REF_NUM rr r)) (REF_NUM wr w)) (W8ARRAY buff bcontent)

/- HOL4: Definition INSTREAM_BUFFERED_FD_def:
  INSTREAM_BUFFERED_FD bactive fd is =
    SEP_EXISTS rr r wr w buff bcontent fdv.
      & (is = (Conv instreambuffered_con_stamp [fdv; rr; wr; buff]) /\
        INSTREAM fd fdv /\
        instream_buffered_inv r w bcontent bactive) *
      REF_NUM rr r *
      REF_NUM wr w *
      W8ARRAY buff bcontent -/
def INSTREAM_BUFFERED_FD (bactive : List word8) (fd : Nat) (is : v) : hprop :=
  SEP_EXISTS fun rr => SEP_EXISTS fun r => SEP_EXISTS fun wr => SEP_EXISTS fun w =>
  SEP_EXISTS fun buff => SEP_EXISTS fun bcontent => SEP_EXISTS fun fdv =>
    STAR (STAR (STAR
      (cond (is = Conv instreambuffered_con_stamp [fdv, rr, wr, buff] ∧ INSTREAM fd fdv ∧
        instream_buffered_inv r w bcontent bactive))
      (REF_NUM rr r)) (REF_NUM wr w)) (W8ARRAY buff bcontent)

/- HOL4: Definition INSTREAM_BUFFERED_BL_FD_def:
  INSTREAM_BUFFERED_BL_FD bcontent bactive fd is =
    SEP_EXISTS rr r wr w buff fdv.
      & (is = (Conv instreambuffered_con_stamp [fdv; rr; wr; buff]) /\
        INSTREAM fd fdv /\
        instream_buffered_inv r w bcontent bactive) *
      REF_NUM rr r *
      REF_NUM wr w *
      W8ARRAY buff bcontent -/
def INSTREAM_BUFFERED_BL_FD (bcontent bactive : List word8) (fd : Nat) (is : v) : hprop :=
  SEP_EXISTS fun rr => SEP_EXISTS fun r => SEP_EXISTS fun wr => SEP_EXISTS fun w =>
  SEP_EXISTS fun buff => SEP_EXISTS fun fdv =>
    STAR (STAR (STAR
      (cond (is = Conv instreambuffered_con_stamp [fdv, rr, wr, buff] ∧ INSTREAM fd fdv ∧
        instream_buffered_inv r w bcontent bactive))
      (REF_NUM rr r)) (REF_NUM wr w)) (W8ARRAY buff bcontent)

/- HOL4: Definition INSTREAM_BUFFERED_BL_FD_RW_def:
  INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is =
    SEP_EXISTS rr wr buff fdv.
      & (is = (Conv instreambuffered_con_stamp [fdv; rr; wr; buff]) /\
        INSTREAM fd fdv /\
        instream_buffered_inv r w bcontent bactive) *
      REF_NUM rr r *
      REF_NUM wr w *
      W8ARRAY buff bcontent -/
def INSTREAM_BUFFERED_BL_FD_RW (bcontent bactive : List word8) (fd r w : Nat) (is : v) : hprop :=
  SEP_EXISTS fun rr => SEP_EXISTS fun wr => SEP_EXISTS fun buff => SEP_EXISTS fun fdv =>
    STAR (STAR (STAR
      (cond (is = Conv instreambuffered_con_stamp [fdv, rr, wr, buff] ∧ INSTREAM fd fdv ∧
        instream_buffered_inv r w bcontent bactive))
      (REF_NUM rr r)) (REF_NUM wr w)) (W8ARRAY buff bcontent)

/- HOL4: Definition print_def:
  print s = (\fs. (M_success (), add_stdout fs s)) -/
def print {α : Type} (s : mlstring) : M IO_fs Unit α := fun fs => (M_success (), add_stdout fs s)

/- HOL4: Definition print_err_def:
  print_err s = (\fs. (M_success (), add_stderr fs s)) -/
def print_err {α : Type} (s : mlstring) : M IO_fs Unit α := fun fs => (M_success (), add_stderr fs s)

/- HOL4: Definition take_fromI_def:
  take_fromI n l i = TAKE n (DROP i l) -/
def take_fromI {α : Type} (n : Nat) (l : List α) (i : Nat) : List α := TAKE n (DROP i l)

/- HOL4: Definition explode_fromI_def:
  explode_fromI n (content:string) pos =
      take_fromI n (MAP (n2w o ORD) content) pos :word8 list -/
def explode_fromI (n : Nat) (content : List char) (pos : Nat) : List word8 :=
  take_fromI n (MAP (n2w ∘ ORD) content) pos

/- HOL4: Definition takeUntilIncl_def:
  ((takeUntilIncl p [] = []) /\
  takeUntilIncl p (x::xs) = if p x then [x] else (x::takeUntilIncl p xs)) -/
def takeUntilIncl {α : Type} (p : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if p x then [x] else x :: takeUntilIncl p xs

/- HOL4: Definition dropUntilIncl_def:
  dropUntilIncl p l = DROP 1 (dropUntil p l) -/
def dropUntilIncl {α : Type} (p : α → Prop) (l : List α) : List α := DROP 1 (mllist.dropUntil p l)

/- HOL4: Definition lineForwardFD_def:
    lineForwardFD buff fs fd extra =
         case get_fd_content fs fd of
           NONE => fs
         | SOME (content,pos') =>
           if EXISTS ($= (10w:word8)) buff then fs
            else if pos' < STRLEN content then
             (let
                (l,r) = SPLITP ($= #"\n") (DROP pos' content)
              in
                forwardFD fs fd (LENGTH extra + STRLEN l + if NULL r then 0 else 1))
           else fs -/
def lineForwardFD {α : Type} (buff : List word8) (fs : IO_fs) (fd : Nat) (extra : List α) : IO_fs :=
  match get_fd_content fs fd with
  | none => fs
  | some (content, pos') =>
    if EXISTS (fun w => (n2w 10 : word8) = w) buff then fs
    else if pos' < LENGTH content then
      let (l, r) := SPLITP (fun c => chr '\n' = c) (DROP pos' content)
      forwardFD fs fd (LENGTH extra + LENGTH l + if NULL r then 0 else 1)
    else fs

/- HOL4: Definition takeLine_def:
  takeLine s = takeUntilIncl ($= #"\n") s -/
def takeLine (s : List char) : List char := takeUntilIncl (fun c => chr '\n' = c) s

/- HOL4: Definition dropLine_def:
  dropLine s = dropUntilIncl ($= #"\n") s -/
def dropLine (s : List char) : List char := dropUntilIncl (fun c => chr '\n' = c) s

/- HOL4: Definition inputLine_def:
  inputLine s =
    implode (if EXISTS ($= #"\n") s
             then takeLine s
             else STRCAT s "\n") -/
def inputLine (s : List char) : mlstring :=
  implode (if EXISTS (fun c => chr '\n' = c) s then takeLine s else s ++ lit "\n")

/- HOL4: Definition gen_inputLine_def:
  gen_inputLine c s =
    implode (if EXISTS ($= c) s
             then takeUntilIncl ($= c) s
             else STRCAT s [c]) -/
def gen_inputLine (c : char) (s : List char) : mlstring :=
  implode (if EXISTS (fun d => c = d) s then takeUntilIncl (fun d => c = d) s else s ++ [c])

/- HOL4: Definition INSTREAM_STR_def:
  INSTREAM_STR fd is (str:string) fs =
    SEP_EXISTS read active left.
      INSTREAM_BUFFERED_FD (MAP (n2w o ORD) active) fd is *
      & (str = active ++ left /\
         get_fd_content fs fd = SOME(read ++ str, LENGTH read + LENGTH active) /\
         get_mode fs fd = SOME ReadMode) -/
def INSTREAM_STR (fd : Nat) (is : v) (str : List char) (fs : IO_fs) : hprop :=
  SEP_EXISTS fun read : List char => SEP_EXISTS fun active : List char => SEP_EXISTS fun left : List char =>
    STAR (INSTREAM_BUFFERED_FD (MAP (n2w ∘ ORD) active) fd is)
      (cond (str = active ++ left ∧ get_fd_content fs fd = some (read ++ str, LENGTH read + LENGTH active) ∧
        get_mode fs fd = some ReadMode))

/- HOL4: Definition INSTREAM_STR'_def:
  INSTREAM_STR' fd is (str:string) fs non_empty is_empty =
    SEP_EXISTS read active left.
      INSTREAM_BUFFERED_FD (MAP (n2w o ORD) active) fd is *
      & (str = active ++ left /\
         (non_empty ⇒ active ≠ []) ∧ (is_empty ⇒ active = []) ∧
         get_fd_content fs fd = SOME(read ++ str, LENGTH read + LENGTH active) /\
         get_mode fs fd = SOME ReadMode) -/
def INSTREAM_STR' (fd : Nat) (is : v) (str : List char) (fs : IO_fs) (non_empty is_empty : Prop) : hprop :=
  SEP_EXISTS fun read : List char => SEP_EXISTS fun active : List char => SEP_EXISTS fun left : List char =>
    STAR (INSTREAM_BUFFERED_FD (MAP (n2w ∘ ORD) active) fd is)
      (cond (str = active ++ left ∧ (non_empty → active ≠ []) ∧ (is_empty → active = []) ∧
        get_fd_content fs fd = some (read ++ str, LENGTH read + LENGTH active) ∧
        get_mode fs fd = some ReadMode))

/- HOL4: Definition splitlines_at_def:
  splitlines_at c0 ls =
    (let
       lines = FIELDS ($= c0) ls
     in
       if NULL (LAST lines) then FRONT lines else lines) -/
def splitlines_at (c0 : char) (ls : List char) : List (List char) :=
  let lines := FIELDS (fun c => c0 = c) ls
  if NULL (LAST lines) then FRONT lines else lines

/- HOL4: Definition lines_of_gen_def:
  lines_of_gen c0 s =
    MAP (λx. implode x ^ (toString c0)) (splitlines_at c0 (explode s)) -/
def lines_of_gen (c0 : char) (s : mlstring) : List mlstring :=
  MAP (fun x => strcat (implode x) (chr_to_str c0)) (splitlines_at c0 (explode s))

/- HOL4: Definition INSTREAM_LINES_def:
  INSTREAM_LINES c0 fd is (lines:mlstring list) fs =
    SEP_EXISTS rest.
      INSTREAM_STR fd is rest fs *
      & (lines_of_gen c0 (implode rest) = lines) -/
def INSTREAM_LINES (c0 : char) (fd : Nat) (is : v) (lines : List mlstring) (fs : IO_fs) : hprop :=
  SEP_EXISTS fun rest => STAR (INSTREAM_STR fd is rest fs) (cond (lines_of_gen c0 (implode rest) = lines))

/- HOL4: Definition stdin_content_def:
  stdin_content fs =
    if ALOOKUP fs.infds 0 = SOME (UStream «stdin»,ReadMode,0) then
      SOME (THE (ALOOKUP fs.inode_tbl (UStream «stdin»)))
    else NONE -/
def stdin_content (fs : IO_fs) : Option (List char) :=
  if ALOOKUP fs.infds 0 = some (UStream (mlit "stdin"), ReadMode, 0) then
    some (THE (ALOOKUP fs.inode_tbl (UStream (mlit "stdin"))))
  else none

/- HOL4: Overload all_lines_inode_gen =
  ``λc0 fs ino. lines_of_gen c0 (implode (THE (ALOOKUP fs.inode_tbl ino)))`` -/
abbrev all_lines_inode_gen (c0 : char) (fs : IO_fs) (ino : inode) : List mlstring :=
  lines_of_gen c0 (implode (THE (ALOOKUP fs.inode_tbl ino)))

/- HOL4: Definition all_lines_file_gen_def:
  all_lines_file_gen c0 fs fname =
    all_lines_inode_gen c0 fs (File (THE(ALOOKUP fs.files fname))) -/
def all_lines_file_gen (c0 : char) (fs : IO_fs) (fname : mlstring) : List mlstring :=
  all_lines_inode_gen c0 fs (File (THE (ALOOKUP fs.files fname)))

/- HOL4: Definition find_surplus_fun_def:
  find_surplus_fun c (wl:word8 list) (i:num) (j:num) =
    if i = j ∨ LENGTH wl < i ∨ LENGTH wl < j then NONE else
    if ORD c = w2n (EL i wl) then SOME i else
      find_surplus_fun c wl (i+1) j -/
def find_surplus_fun (c : char) (wl : List word8) (i j : Nat) : Option Nat :=
  if h : i = j ∨ LENGTH wl < i ∨ LENGTH wl < j then none
  else if ORD c = w2n (EL i wl) then some i
  else find_surplus_fun c wl (i + 1) j
termination_by LENGTH wl + 1 - i
decreasing_by omega

/- HOL4: Definition sub_spec_def:
  sub_spec f p is fd =
          ∀fs text v.
            UNIT_TYPE () v ∧ fd ≥ 3 ∧ fd ≤ fs.maxFD ∧ validFileFD fd fs.infds ⇒
            app (p:'ffi ffi_proj) f [v] (STDIO fs * INSTREAM_STR fd is text fs)
              (POSTv u.
                 &(UNIT_TYPE () u ∧ validFileFD fd fs.infds) *
                 STDIO (fs with infds updated_by ADELKEY fd)) -/
def sub_spec (f : v) (p : ffi_proj φ) (is : v) (fd : Nat) : Prop :=
  ∀ (fs : IO_fs) (text : List char) (v : v),
    UNIT_TYPE () v ∧ fd ≥ 3 ∧ fd ≤ fs.maxFD ∧ validFileFD fd fs.infds →
    cfApp.app p f [v] (STAR (STDIO fs) (INSTREAM_STR fd is text fs))
      (POSTv fun u => STAR (cond (UNIT_TYPE () u ∧ validFileFD fd fs.infds))
        (STDIO { fs with infds := ADELKEY fd fs.infds }))

/- HOL4: Definition sub_spec_none_def:
  sub_spec_none f p is =
          ∀fs text v k.
            UNIT_TYPE () v ⇒
            app (p:'ffi ffi_proj) f [v]
              (STDIO (forwardFD fs 0 k) *
               INSTREAM_STR 0 is text (forwardFD fs 0 k))
              (POSTv u. STDIO (fastForwardFD fs 0)) -/
def sub_spec_none (f : v) (p : ffi_proj φ) (is : v) : Prop :=
  ∀ (fs : IO_fs) (text : List char) (v : v) (k : Nat),
    UNIT_TYPE () v →
    cfApp.app p f [v] (STAR (STDIO (forwardFD fs 0 k)) (INSTREAM_STR 0 is text (forwardFD fs 0 k)))
      (POSTv fun _ => STDIO (fastForwardFD fs 0))

/-! ## Theorem statements

`p ⋆ₕ q` is the separating conjunction (HOL4 `p * q`), `&ₕ c` is the pure assertion (HOL4 `&c` / `cond c`),
`p ⟹ₕ q` is `SEP_IMP p q` (HOL4 `p ==>> q`). HOL4 `$= c` is written `(c = ·)`. -/

set_option autoImplicit false
open cfMain (FFI_part_hprop)
open cfLetAuto (VALID_HEAP HPROP_INJ)
open cfApp (app)
open ml_translator (CHAR BOOL LIST_TYPE PAIR_TYPE Arrow Eval)
open std_prelude (OPTION_TYPE SUM_TYPE)
open ml_monad_translator (EvalM MONAD)
open mllist (takeUntil dropUntil foldl)
open misc (insert_atI splitlines Lnext_pos)
open ast (App Opapp Var)
open «namespace» (nsLookup Long Short)

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
local prefix:max "&ₕ" => set_sep.cond

end TextIOProof

namespace Aux.M7PartA
open TextIOProof
open HOL mlstring cfHeapsBase set_sep semanticPrimitives ml_monadBase
open ml_translator (STRING_TYPE NUM UNIT_TYPE)
open fsFFI Marshalling TextIOProg
open fsFFIProps hiding lineForwardFD
variable {φ : Type}

set_option autoImplicit false
open cfMain (FFI_part_hprop)
open cfLetAuto (VALID_HEAP HPROP_INJ)
open cfApp (app)
open ml_translator (CHAR BOOL LIST_TYPE PAIR_TYPE Arrow Eval)
open std_prelude (OPTION_TYPE SUM_TYPE)
open ml_monad_translator (EvalM MONAD)
open mllist (takeUntil dropUntil foldl)
open misc (insert_atI splitlines Lnext_pos)
open ast (App Opapp Var)
open «namespace» (nsLookup Long Short)

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
local prefix:max "&ₕ" => set_sep.cond

theorem pureR (H : hprop) (p : Prop) (s : heap) :
    (H ⋆ₕ &ₕ p) s ↔ H s ∧ p := by
  constructor
  · rintro ⟨x, y, ⟨e, _⟩, hx, rfl, hp⟩
    have : x = s := by
      rw [← e]
      funext z
      exact (or_false _).symm
    exact ⟨this ▸ hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨s, EMPTY, ⟨by funext z; exact (or_false _), by funext z; exact (and_false _)⟩, hx, rfl, hp⟩

theorem attachPure {H : hprop} {p : Prop} (h : ∀ s, H s → p) : H = H ⋆ₕ &ₕ p := by
  funext s
  rw [pureR]
  exact propext ⟨fun hs => ⟨hs, h s hs⟩, And.left⟩

theorem lookup_update {α β : Type} (l : List (α × β)) (k q : α) (f : β → β) :
    ALOOKUP (AFUPDKEY k f l) q =
      if k = q then (ALOOKUP l q).map f else ALOOKUP l q := by
  induction l with
  | nil => simp [AFUPDKEY, ALOOKUP]
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    by_cases h : k = x
    · subst x
      by_cases e : k = q <;> simp [AFUPDKEY, ALOOKUP, e]
    · by_cases e : x = q
      · subst q
        simp [AFUPDKEY, ALOOKUP, h]
      · simp [AFUPDKEY, ALOOKUP, h, e, ih]

theorem stdChoice {fd : Nat} {nm : List char} {fs : IO_fs} {out : mlstring}
    (h : stdo fd nm fs out) : SELECT (stdo fd nm fs) = out := by
  have he := Classical.epsilon_spec (show ∃ x, stdo fd nm fs x from ⟨_, h⟩)
  exact (implode_explode _).symm.trans
    ((congrArg implode (Option.some.inj (he.2.symm.trans h.2))).trans (implode_explode _))

theorem setOut {fd : Nat} {nm : List char} {fs : IO_fs} {out : mlstring}
    (h : stdo fd nm fs out) (s : mlstring) : stdo fd nm (up_stdo fd fs s) s := by
  simp [up_stdo, fsupdate, stdo, h.1, lookup_update, h.2, K, I, PAIR_MAP]

variable {α : Type}

theorem joinParts (P : α → Prop) (l : List α) :
    takeUntil P l ++ dropUntil P l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [takeUntil, dropUntil, h, ih]

theorem joinIncl (P : α → Prop) (l : List α) :
    takeUntilIncl P l ++ dropUntilIncl P l = l := by
  unfold dropUntilIncl DROP
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [takeUntilIncl, dropUntil, h, ← List.drop_one, ih]

theorem dropParts (P : α → Prop) (l : List α) :
    DROP (LENGTH (takeUntil P l)) l = dropUntil P l := by
  calc
    _ = DROP (LENGTH (takeUntil P l)) (takeUntil P l ++ dropUntil P l) := by rw [joinParts]
    _ = _ := List.drop_left

theorem segEq (n i : Nat) (l : List α) (h : n + i ≤ l.length) :
    SEG n i l = (l.drop i).take n := by
  induction l generalizing n i with
  | nil => cases n <;> simp_all [SEG]
  | cons a l ih =>
    cases n with
    | zero => simp [SEG]
    | succ n =>
      cases i <;> simp [SEG] <;> apply ih <;> simp at h <;> omega

theorem pref (l r : List α) : isPREFIX l r ↔ ∃ t, r = l ++ t := by
  induction l generalizing r with
  | nil => simp [isPREFIX]
  | cons x xs ih =>
    cases r with
    | nil => simp [isPREFIX]
    | cons y ys =>
      simp [isPREFIX, ih, eq_comm]

theorem noHit (P : α → Prop) (l : List α) : EVERY (Not ∘ P) l ↔ ¬ EXISTS P l := by
  induction l <;> simp_all [EVERY, EXISTS]

theorem before (P : α → Prop) (l r : List α) (h : ¬ EXISTS P l) :
    takeUntil P (l ++ r) = l ++ takeUntil P r ∧
    takeUntilIncl P (l ++ r) = l ++ takeUntilIncl P r ∧
    dropUntil P (l ++ r) = dropUntil P r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [EXISTS] at h
    obtain ⟨a,b,c⟩ := ih h.2
    simp [takeUntil, takeUntilIncl, dropUntil, h.1, a, b, c]

theorem afterHit (P : α → Prop) (l r : List α) (h : EXISTS P l) :
    takeUntil P (l ++ r) = takeUntil P l ∧
    takeUntilIncl P (l ++ r) = takeUntilIncl P l ∧
    dropUntil P (l ++ r) = dropUntil P l ++ r ∧
    dropUntilIncl P (l ++ r) = dropUntilIncl P l ++ r := by
  unfold dropUntilIncl DROP
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : P x
    · simp [takeUntil, takeUntilIncl, dropUntil, e]
    · simp [EXISTS, e] at h
      obtain ⟨a,b,c,d⟩ := ih h
      simp only [List.cons_append, takeUntil, takeUntilIncl, dropUntil, if_neg e, a, b, d]
      exact ⟨trivial,trivial,c,trivial⟩

theorem sizeParts (P : α → Prop) (l : List α) :
    LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntil P l) := by
  simpa [LENGTH, Nat.add_comm, eq_comm] using congrArg List.length (joinParts P l)

theorem sizeIncl (P : α → Prop) (l : List α) :
    LENGTH l = LENGTH (dropUntilIncl P l) + LENGTH (takeUntilIncl P l) := by
  simpa [LENGTH, Nat.add_comm, eq_comm] using congrArg List.length (joinIncl P l)

theorem splitSizes (P : α → Prop) (l : List α) (h : EXISTS P l) :
    0 < LENGTH (dropUntil P l) ∧ LENGTH (takeUntil P l) + 1 = LENGTH (takeUntilIncl P l) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : P x
    · simp [takeUntil, takeUntilIncl, dropUntil, e, LENGTH]
    · simp [EXISTS,e] at h
      simp [takeUntil, takeUntilIncl, dropUntil, e, LENGTH, (ih h).1, ← (ih h).2]

theorem dropCons (P : α → Prop) (x : α) (xs : List α) :
    dropUntilIncl P (x :: xs) = if P x then xs else dropUntilIncl P xs := by
  by_cases h : P x <;> simp [dropUntilIncl,dropUntil,h,DROP]

theorem hitsAppend (P : α → Prop) (l r : List α) :
    EXISTS P (l ++ r) ↔ EXISTS P l ∨ EXISTS P r := by
  induction l <;> simp_all [EXISTS, or_assoc]

theorem filtAppend (P : α → Prop) (l r : List α) :
    FILTER P (l ++ r) = FILTER P l ++ FILTER P r := by
  induction l with
  | nil => simp [FILTER]
  | cons x xs ih => by_cases h : P x <;> simp [FILTER,h,ih]

theorem miss (P : α → Prop) (l : List α) (h : ¬ EXISTS P l) :
    takeUntil P l = l ∧ dropUntil P l = [] := by
  simpa [takeUntil,dropUntil] using And.intro (before P l [] h).1 (before P l [] h).2.2

theorem splitEq (P : α → Prop) (l : List α) :
    SPLITP P l = (takeUntil P l, dropUntil P l) := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases e : P x <;> simp [SPLITP,takeUntil,dropUntil,e,ih]

theorem fieldsMiss (P : α → Prop) (l : List α) (h : ¬ EXISTS P l) :
    FIELDS P l = [l] := by
  cases l with
  | nil => rw [FIELDS]
  | cons x xs =>
    rw [FIELDS]
    simp [splitEq,(miss _ _ h).1,(miss _ _ h).2]

theorem tlEq (l : List α) : TL l = DROP 1 l := by cases l <;> rfl

theorem fieldsHit (P : α → Prop) (l : List α) (h : EXISTS P l) :
    FIELDS P l = takeUntil P l :: FIELDS P (dropUntilIncl P l) := by
  have ne : dropUntil P l ≠ [] := by
    intro e
    have := (splitSizes P l h).1
    simp [e,LENGTH] at this
  cases l with
  | nil => contradiction
  | cons x xs =>
    rw [FIELDS]
    simp only [splitEq,ne,↓reduceDIte,tlEq,dropUntilIncl]
    split
    · rename_i e
      rw [e]
    · rfl

theorem fieldsNe (P : α → Prop) (l : List α) : FIELDS P l ≠ [] := by
  by_cases h : EXISTS P l
  · rw [fieldsHit _ _ h]
    simp
  · rw [fieldsMiss _ _ h]
    simp

theorem linesHit (c : char) (l : List char) (h : EXISTS (c = ·) l) :
    splitlines_at c l = takeUntil (c = ·) l :: splitlines_at c (dropUntilIncl (c = ·) l) := by
  unfold splitlines_at
  rw [fieldsHit _ _ h]
  have a := fieldsNe (c = ·) (dropUntilIncl (c = ·) l)
  generalize FIELDS (c = ·) (dropUntilIncl (c = ·) l) = xs at *
  cases xs with
  | nil => contradiction
  | cons y ys => simp only [LAST, FRONT]; split <;> rfl

theorem linesMiss (c : char) (l : List char) (h : ¬ EXISTS (c = ·) l) :
    splitlines_at c l = if l = [] then [] else [l] := by
  unfold splitlines_at
  rw [fieldsMiss _ _ h]
  cases l <;> simp [NULL,LAST,FRONT]

theorem nextDrop (P : α → Prop) (l : List α) :
    DROP (LENGTH (takeUntil P l) + 1) l = dropUntilIncl P l := by
  unfold dropUntilIncl
  rw [← dropParts]
  exact List.drop_drop.symm

theorem frontHit (P : α → Prop) (l : List α) :
    EXISTS P (FRONT l) ↔ dropUntilIncl P l ≠ [] := by
  induction l with
  | nil => simp [FRONT, EXISTS,dropUntilIncl,dropUntil,DROP]
  | cons x xs ih =>
    cases xs with
    | nil => by_cases h : P x <;> simp [FRONT, EXISTS,dropCons,dropUntilIncl,dropUntil,DROP,h]
    | cons y ys =>
      by_cases h : P x
      · simp [FRONT,EXISTS,dropCons,h]
      · rw [FRONT, EXISTS, dropCons, if_neg h, ih]
        simp [h]

theorem lastApp [Nonempty α] (l r : List α) (h : r ≠ []) : LAST (l ++ r) = LAST r := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ne : xs ++ r ≠ [] := by simp [h]
    rw [List.cons_append]
    generalize xs ++ r = ys at *
    cases ys with
    | nil => contradiction
    | cons => exact ih

theorem frontLast [Nonempty α] (l : List α) (h : l ≠ []) :
    FRONT l ++ [LAST l] = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [FRONT,LAST,List.cons_append,ih (by simp)]

theorem charMiss (c : char) (xs : List char) :
    EVERY (fun x => x ≠ c) xs ↔ ¬ EXISTS (c = ·) xs := by
  induction xs <;> simp_all [EVERY,EXISTS,eq_comm]

theorem byteChar (c : char) : CHR (w2n (n2w (ORD c) : word8)) = c := by
  have a : ORD c < 256 := c.val.isLt
  have b : w2n (n2w (ORD c) : word8) = ORD c := by
    simp only [w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_8]
    exact Nat.mod_eq_of_lt a
  rw [b,CHR,dif_pos a]
  rfl

theorem charByte (w : word8) : n2w (ORD (CHR (w2n w))) = w := by
  have a : w2n w < 256 := by
    have b := BitVec.isLt w
    exact lt_of_lt_of_eq b (by rw [Aux.dimindex_8])
  rw [CHR,dif_pos a]
  apply BitVec.eq_of_toNat_eq
  simp only [n2w,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (BitVec.isLt w)

theorem byteEq (c : char) (w : word8) : (n2w (ORD c) : word8) = w ↔ c = CHR (w2n w) := by
  constructor
  · rintro rfl
    exact (byteChar _).symm
  · rintro rfl
    exact charByte _

theorem appendOut {fd : Nat} {nm : List char} {fs : IO_fs} {out : mlstring}
    {l : List char} {p : Nat} (h : stdo fd nm fs out)
    (hc : get_fd_content fs fd = some (l,p)) (s : List char) :
    fsupdate fs fd 0 (p + LENGTH s) (insert_atI s p l) = add_stdo fd nm fs (implode s) := by
  simp [get_fd_content,h.1,h.2,OPTION_BIND] at hc
  obtain ⟨rfl,rfl⟩ := hc
  unfold add_stdo up_stdo
  rw [stdChoice h,explode_strcat,explode_implode]
  cases out
  simp [explode_implode,insert_atI,strlen,TAKE,DROP,LENGTH,strcat,concat,FLAT,MAP,strlit,List.drop_eq_nil_of_le (Nat.le_add_right _ _)]

theorem eraseLookup {β : Type} (l : List (α × β)) (x y : α) (h : x ≠ y) :
    ALOOKUP (ADELKEY y l) x = ALOOKUP l x := by
  unfold ADELKEY
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    by_cases e : k = y
    · subst k
      simp [FILTER,ALOOKUP,Ne.symm h,ih]
    · simp [FILTER,ALOOKUP,e,ih]

theorem commuteUpd {β : Type} (l : List (α × β)) (x y : α) (h : x ≠ y) (f g : β → β) :
    AFUPDKEY x f (AFUPDKEY y g l) = AFUPDKEY y g (AFUPDKEY x f l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    by_cases e : x = k
    · subst k
      simp [AFUPDKEY,Ne.symm h]
    by_cases d : y = k
    · subst k
      simp [AFUPDKEY,h]
    simp [AFUPDKEY,e,d,ih]

theorem updByLookup {β : Type} (l : List (α × β)) (x : α) (f g : β → β)
    (h : ∀ v, ALOOKUP l x = some v → f v = g v) :
    AFUPDKEY x f l = AFUPDKEY x g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    by_cases e : x = k
    · subst k
      simp [AFUPDKEY,h v (by simp [ALOOKUP])]
    simp [AFUPDKEY,e,ih (by simpa [ALOOKUP,Ne.symm e] using h)]

theorem keysUpdate {β : Type} (l : List (α × β)) (k : α) (f : β → β) :
    MAP Prod.fst (AFUPDKEY k f l) = MAP Prod.fst l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    by_cases e : k = x <;> simp [AFUPDKEY, MAP, e] at *
    exact ih

theorem updSame {β : Type} (l : List (α × β)) (k : α) (f : β → β)
    (h : ∀ v, ALOOKUP l k = some v → f v = v) : AFUPDKEY k f l = l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    by_cases e : k = x
    · subst k; simp [AFUPDKEY,h y (by simp [ALOOKUP])]
    simp [AFUPDKEY,e,ih (by simpa [ALOOKUP,Ne.symm e] using h)]

theorem updTwice {β : Type} (l : List (α × β)) (k : α) (f g : β → β) (h : ∀ v, f (g v) = f v) :
    AFUPDKEY k f (AFUPDKEY k g l) = AFUPDKEY k f l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    by_cases e : k = x <;> simp [AFUPDKEY,e,h,ih]

theorem eraseUpd {β : Type} (l : List (α × β)) (k q : α) (f : β → β) (ne : k ≠ q) :
    AFUPDKEY k f (ADELKEY q l) = ADELKEY q (AFUPDKEY k f l) := by
  unfold ADELKEY
  induction l with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    by_cases e : k = x
    · subst x; simp [FILTER,AFUPDKEY,ne]
    by_cases g : x = q <;> simp [FILTER,AFUPDKEY,e,g,ih,ne]

theorem forwardZero (fs : IO_fs) (fd : Nat) : forwardFD fs fd 0 = fs := by
  unfold forwardFD
  rw [updSame _ _ _ (by intro v _; simp [PAIR_MAP,I])]

theorem advance (fs : IO_fs) (fd n : Nat) :
    get_fd_content (forwardFD fs fd n) fd =
      OPTION_MAP (PAIR_MAP I (fun m => n + m)) (get_fd_content fs fd) := by
  simp only [get_fd_content,forwardFD,lookup_update,if_pos rfl]
  cases ALOOKUP fs.infds fd with
  | none => rfl
  | some v =>
    obtain ⟨ino,m,p⟩ := v
    simp [OPTION_BIND,OPTION_MAP,PAIR_MAP,I]
    cases ALOOKUP fs.inode_tbl ino <;> rfl

theorem modes (fs : IO_fs) (h : STD_streams fs) :
    get_mode fs 1 = some WriteMode ∧ get_mode fs 2 = some WriteMode := by
  obtain ⟨i,o,r,_,_,_,a,b⟩ := h
  simp [get_mode,(a 1 WriteMode (LENGTH o)).mpr ⟨rfl,rfl,rfl⟩,
    (b 2 WriteMode (LENGTH r)).mpr ⟨rfl,rfl,rfl⟩,OPTION_MAP]

theorem encEq (x y : cfFFIType.Aux.Input) :
    cfFFIType.Aux.enc.val x = cfFFIType.Aux.enc.val y ↔ x = y :=
  ⟨cfFFIType.Aux.enc.property x y,fun h => h ▸ rfl⟩

theorem encodeListInj (f : α → cfFFIType.ffi) (h : ∀ a b, f a = f b → a = b)
    (x y : List α) (e : encode_list f x = encode_list f y) : x = y := by
  simp only [encode_list,cfFFIType.List,encEq,cfFFIType.Aux.Input.list.injEq] at e
  induction x generalizing y with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases y with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj e
      rw [h _ _ a,ih _ b]

theorem inodeInj (x y : inode) : encode_inode x = encode_inode y → x = y := by
  cases x <;> cases y <;> simp [encode_inode,cfFFIType.Cons,cfFFIType.Num,cfFFIType.Str,encEq]

theorem encInj (x y : IO_fs) (e : encode x = encode y) : x = y := by
  cases x; cases y
  simp [encode,cfFFIType.Cons,cfFFIType.Num,cfFFIType.Stream,encEq] at e
  obtain ⟨⟨⟨⟨a,b⟩,rfl⟩,c⟩,rfl⟩ := e
  have eq : ∀ x y, encode_inode x = encode_inode y ↔ x = y :=
    fun x y => ⟨inodeInj x y,fun h => h ▸ rfl⟩
  have md : ∀ x y, encode_mode x = encode_mode y ↔ x = y := by
    intro x y; cases x <;> cases y <;> simp [encode_mode,cfFFIType.Num,encEq]
  unfold encode_inode_tbl at a
  unfold encode_fds at b
  unfold encode_files at c
  rw [encodeListInj _ (by rintro ⟨i,l⟩ ⟨j,r⟩; simp [encode_pair,eq,cfFFIType.Cons,cfFFIType.Str,encEq]) _ _ a,
      encodeListInj _ (by rintro ⟨i,x,m,n⟩ ⟨j,y,v,w⟩; simp [encode_pair,eq,md,cfFFIType.Cons,cfFFIType.Num,encEq]) _ _ b,
      encodeListInj _ (by rintro ⟨i,x⟩ ⟨j,y⟩; simp [encode_pair,cfFFIType.Cons,cfFFIType.Str,encEq]) _ _ c]

theorem fastAsForward (fs : IO_fs) (fd : Nat) :
    fastForwardFD fs fd = forwardFD fs fd
      (match get_fd_content fs fd with | none => 0 | some (c,p) => LENGTH c - p) := by
  unfold fastForwardFD get_fd_content
  cases e : ALOOKUP fs.infds fd with
  | none => simp [OPTION_BIND,misc.the,forwardZero]
  | some v =>
    obtain ⟨i,m,p⟩ := v
    cases d : ALOOKUP fs.inode_tbl i with
    | none => simp [OPTION_BIND,d,misc.the,forwardZero]
    | some c =>
      simp only [OPTION_BIND,d,misc.the,forwardFD]
      congr 1
      apply updByLookup
      intro v h
      obtain rfl := Option.some.inj (e.symm.trans h)
      simp [PAIR_MAP,I,MAX]
      split <;> omega

theorem otherContent {fs : IO_fs} {fd k : Nat} {nm : List char} {out : mlstring}
    (h : stdo k nm fs out) (ne : fd ≠ k)
    (unique : ∀ m p, ALOOKUP fs.infds fd ≠ some (UStream (implode nm),m,p)) (s : mlstring) :
    get_fd_content (up_stdo k fs s) fd = get_fd_content fs fd := by
  simp only [get_fd_content,up_stdo,fsupdate,h.1,lookup_update,if_neg (Ne.symm ne)]
  cases e : ALOOKUP fs.infds fd with
  | none => rfl
  | some v =>
    obtain ⟨ino,m,p⟩ := v
    have diff : UStream (implode nm) ≠ ino := by
      rintro rfl
      exact unique _ _ e
    simp [OPTION_BIND,lookup_update,diff]

theorem stdInj {fs1 fs2 : IO_fs} {fd : Nat} {nm : List char} {x y s : mlstring}
    (e : add_stdo fd nm fs1 x = add_stdo fd nm fs2 y)
    (h : stdo fd nm fs1 s) (g : stdo fd nm fs2 s) : x = y := by
  unfold add_stdo at e
  rw [stdChoice h,stdChoice g] at e
  have a := setOut h (strcat s x)
  rw [e] at a
  have b := Option.some.inj (a.2.symm.trans (setOut g (strcat s y)).2)
  simp [explode_strcat] at b
  exact (implode_explode _).symm.trans ((congrArg implode b).trans (implode_explode _))

theorem pureL (H : hprop) (p : Prop) (s : heap) :
    (&ₕ p ⋆ₕ H) s ↔ p ∧ H s := by
  constructor
  · rintro ⟨x,y,⟨e,_⟩,⟨rfl,hp⟩,hy⟩
    have he : y = s := by rw [← e]; funext z; exact (false_or _).symm
    exact ⟨hp,he ▸ hy⟩
  · rintro ⟨hp,hy⟩
    exact ⟨EMPTY,s,⟨by funext z; exact false_or _,by funext z; exact false_and _⟩,⟨rfl,hp⟩,hy⟩

theorem addGC (H : hprop) : H ⟹ₕ H ⋆ₕ GC := by
  intro s h
  exact ⟨s,EMPTY,⟨by funext z; exact or_false _,by funext z; exact and_false _⟩,h,fun _ => True,trivial⟩

theorem readNotWrite {fs : IO_fs} {fd : Nat} (h : STD_streams fs)
    (m : get_mode fs fd = some ReadMode) : fd ≠ 1 ∧ fd ≠ 2 := by
  obtain ⟨a,b⟩ := modes _ h
  constructor <;> rintro rfl <;> simp_all

theorem elAppend [Nonempty α] (l r : List α) (i : Nat) :
    EL (i + l.length) (l ++ r) = EL i r := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [EL,TL,ih]

theorem suffixLast (c : char) (l : List char) (h : l ≠ []) :
    isSuffix (chr_to_str c) (implode l) ↔ c = LAST l := by
  have pos : 1 ≤ l.length := List.length_pos_iff.mpr h
  have e : EL (l.length - 1) l = LAST l := by
    have b := elAppend (FRONT l) [LAST l] 0
    have d := congrArg List.length (frontLast _ h)
    simp at d
    rw [frontLast _ h,Nat.zero_add,show (FRONT l).length = l.length - 1 by omega] at b
    exact b
  simp [isSuffix,chr_to_str,strlen,LENGTH,pos,isStringThere_aux,strsub,EL,HD,e]

theorem endFields (P : char → Prop) (l : List char) (ne : l ≠ []) :
    P (LAST l) ↔ NULL (LAST (FIELDS P l)) := by
  by_cases h : EXISTS P l
  · rw [fieldsHit _ _ h, ← List.singleton_append, lastApp _ _ (fieldsNe _ _)]
    by_cases g : dropUntilIncl P l = []
    · have a := joinIncl P l
      rw [g,List.append_nil] at a
      have b : P (LAST (takeUntilIncl P l)) := by
        clear a g ne
        induction l with
        | nil => contradiction
        | cons x xs ih =>
          by_cases e : P x
          · simp [takeUntilIncl,e,LAST]
          simp [EXISTS,e] at h
          have d := ih h
          have f := (splitSizes P xs h).2
          rw [takeUntilIncl,if_neg e]
          generalize takeUntilIncl P xs = ys at *
          cases ys <;> simp_all [LENGTH,LAST]
      rw [a] at b
      rw [g,fieldsMiss _ _ (by simp [EXISTS])]
      simp [b,LAST,NULL]
    · have a := lastApp (takeUntilIncl P l) _ g
      rw [joinIncl] at a
      rw [a]
      exact endFields P _ g
  · have b := h
    rw [← frontLast l ne,hitsAppend] at b
    simp [EXISTS] at b
    rw [fieldsMiss _ _ h]
    cases l <;> simp_all [NULL,LAST]
termination_by l.length
decreasing_by
  have a := sizeIncl P l
  have b := (splitSizes P l h).2
  unfold LENGTH at *
  omega

theorem countFields (P : char → Prop) (l : List char) :
    (FIELDS P l).length = (FILTER P l).length + 1 := by
  by_cases h : EXISTS P l
  · rw [fieldsHit _ _ h,List.length_cons,countFields P (dropUntilIncl P l)]
    suffices (FILTER P (dropUntilIncl P l)).length + 1 = (FILTER P l).length by omega
    induction l with
    | nil => contradiction
    | cons x xs ih => by_cases e : P x <;> simp_all [EXISTS,FILTER,dropCons]
  · rw [fieldsMiss _ _ h]
    have e : FILTER P l = [] := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [EXISTS] at h; simp [FILTER,h.1,ih h.2]
    rw [e]
    rfl
termination_by l.length
decreasing_by
  have a := sizeIncl P l
  have b := (splitSizes P l h).2
  unfold LENGTH at *
  omega

theorem noChar (c : char) (l : List char) : EXISTS (c = ·) l ↔ MEM c l := by
  induction l <;> simp_all [EXISTS,MEM]

theorem appIntro {p : ffi_proj φ} {f x : v} {xs : List v} {H : hprop} {Q : res → hprop}
    {b : Prop} (h : ∀ s, H s → b) (g : b → app p f (x :: xs) H Q) :
    app p f (x :: xs) H Q := by
  cases xs <;> rw [app] at * <;> intro i k s sp hi <;> exact g (h i hi) i k s sp hi

theorem stdApp {p : ffi_proj φ} {f x : v} {xs : List v} {fs : IO_fs} {Q : res → hprop}
    (g : STD_streams fs → app p f (x :: xs) (STDIO fs) Q) :
    app p f (x :: xs) (STDIO fs) Q :=
  appIntro (fun _ h => ((pureR _ _ _).mp h).2) g

theorem valueWeaken {p : ffi_proj φ} {f : v} {xs : List v} {H : hprop} {Q R : v → hprop}
    (a : app p f xs H (POSTv Q)) (g : ∀ v, Q v ⟹ₕ R v) : app p f xs H (POSTv R) := by
  apply cfApp.app_weaken _ _ _ _ _ _ a
  intro x s h
  cases x with
  | Val v => exact g v s h
  | _ => exact h

theorem fmapLookup {β : Type} (l : List (α × β)) (k : α) :
    (alist_to_fmap l).look k = ALOOKUP l k := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    by_cases e : x = k
    · subst k; simp [alist_to_fmap,FUPDATE,ALOOKUP]
    · simp [alist_to_fmap,FUPDATE,ALOOKUP,e,Ne.symm e] at *
      exact ih

theorem finishPos {fs : IO_fs} {fd k : Nat} {is : v} {t : heap}
    (a : INSTREAM_STR fd is [] (forwardFD fs fd k) t) :
    forwardFD fs fd k = fastForwardFD fs fd := by
  obtain ⟨r,b,l,h⟩ := a
  obtain ⟨_,e,g,_⟩ := (pureR _ _ _).mp h
  simp at e
  rw [advance] at g
  rw [fastAsForward]
  cases u : get_fd_content fs fd with
  | none => simp [u,OPTION_MAP] at g
  | some v =>
    obtain ⟨c,p⟩ := v
    simp [u,OPTION_MAP,PAIR_MAP,I,e.1,LENGTH] at g
    simp [g.1,LENGTH,← g.2]

theorem ioMember {fs : IO_fs} {H : hprop} {s : heap} (h : (IOFS fs ⋆ₕ H) s) :
    ∃ ev, FFI_part (encode fs) (mk_ffi_next fs_ffi_part) (List.map Prod.fst fs_ffi_part.2.2) ev ∈ s := by
  obtain ⟨i,j,⟨e,_⟩,a,_⟩ := h
  obtain ⟨⟨x,y,⟨d,_⟩,⟨ev,g⟩,_⟩,_⟩ := (pureR _ _ _).mp a
  have b := ((pureR _ _ _).mp g).1
  unfold one at b
  change UNION x y = i at d
  change UNION i j = s at e
  subst s i x
  exact ⟨ev,Or.inl (Or.inl (Or.inl rfl))⟩

theorem unpackStd {fs : IO_fs} {H : hprop} {s : heap} (h : (STDIO fs ⋆ₕ H) s) :
    ∃ ll, (IOFS {fs with numchars := ll} ⋆ₕ H) s := by
  obtain ⟨i,j,e,a,b⟩ := h
  obtain ⟨⟨ll,g⟩,_⟩ := (pureR _ _ _).mp a
  exact ⟨ll,i,j,e,g,b⟩

theorem appCases {p : ffi_proj φ} {f x : v} {xs : List v} {H : hprop} {Q : res → hprop}
    (h : ∀ s, H s → ∃ H' : hprop, H' s ∧ app p f (x :: xs) H' Q) :
    app p f (x :: xs) H Q := by
  cases xs <;> rw [app] <;> intro i k s sp hi <;>
    obtain ⟨H',a,b⟩ := h i hi <;> rw [app] at b <;> exact b i k s sp a

theorem useStd {p : ffi_proj φ} {f x : v} {xs : List v} {fs : IO_fs} {Q : res → hprop}
    (h : ∀ ll, STD_streams fs → app p f (x :: xs) (IOFS {fs with numchars := ll}) Q) :
    app p f (x :: xs) (STDIO fs) Q := by
  apply appCases
  intro s g
  obtain ⟨⟨ll,a⟩,b⟩ := (pureR _ _ _).mp g
  exact ⟨_,a,h ll b⟩

theorem useStdFrame {p : ffi_proj φ} {f x : v} {xs : List v} {fs : IO_fs} {Q : res → hprop}
    {H : hprop} (h : ∀ ll, STD_streams fs → app p f (x :: xs) (IOFS {fs with numchars := ll} ⋆ₕ H) Q) :
    app p f (x :: xs) (STDIO fs ⋆ₕ H) Q := by
  apply appCases
  rintro s ⟨i,j,e,g,t⟩
  obtain ⟨⟨ll,a⟩,b⟩ := (pureR _ _ _).mp g
  exact ⟨_,⟨i,j,e,a,t⟩,h ll b⟩

theorem packStd {fs : IO_fs} {ll : llist Nat} {t : heap} (g : STD_streams fs)
    (a : IOFS {fs with numchars := ll} t) : STDIO fs t :=
  (pureR _ _ _).mpr ⟨⟨ll,a⟩,g⟩

theorem packUpdate {fs : IO_fs} {ll : llist Nat} {t : heap} {fd k n : Nat} {l : List char}
    (g : STD_streams fs) (h : (fd = 1 ∨ fd = 2) → LENGTH l = n)
    (a : IOFS (fsupdate {fs with numchars := ll} fd k n l) t) :
    STDIO (fsupdate fs fd 0 n l) t := by
  let s := fsupdate {fs with numchars := ll} fd k n l
  apply packStd (ll := s.numchars) (STD_streams_fsupdate _ _ _ _ _ ⟨h,g⟩)
  have e : {fsupdate fs fd 0 n l with numchars := s.numchars} = s := by
    unfold s fsupdate
    dsimp only
    split <;> rfl
  rw [e]
  exact a

theorem stdLen {fs : IO_fs} {l : List char} {fd pos : Nat} (g : STD_streams fs)
    (h : get_fd_content fs fd = some (l,pos)) (s : List char)
    (e : fd = 1 ∨ fd = 2) : LENGTH (insert_atI s pos l) = pos + LENGTH s := by
  obtain ⟨i,o,r,a,b,_,u,v⟩ := g
  have k : l.length = pos := by
    rcases e with rfl|rfl
    · simp [get_fd_content,(u 1 WriteMode (LENGTH o)).mpr ⟨rfl,rfl,rfl⟩,OPTION_BIND,a] at h
      exact h.1 ▸ h.2
    · simp [get_fd_content,(v 2 WriteMode (LENGTH r)).mpr ⟨rfl,rfl,rfl⟩,OPTION_BIND,b] at h
      exact h.1 ▸ h.2
  simp [insert_atI,TAKE,DROP,LENGTH,k]

theorem veWeaken {p : ffi_proj φ} {f : v} {xs : List v} {H : hprop} {Q R A B : v → hprop}
    (a : app p f xs H (POSTve Q A)) (g : ∀ v, Q v ⟹ₕ R v) (e : ∀ v, A v ⟹ₕ B v) :
    app p f xs H (POSTve R B) := by
  apply cfApp.app_weaken _ _ _ _ _ _ a
  intro x s h
  cases x with
  | Val v => exact g v s h
  | Exn v => exact e v s h
  | _ => exact h

theorem stdErase {fs : IO_fs} {fd : Nat} (h : STD_streams fs) (a : validFileFD fd fs.infds) :
    STD_streams {fs with infds := ADELKEY fd fs.infds} := by
  obtain ⟨f,m,p,d⟩ := a
  obtain ⟨i,o,r,g,b,u,v,w⟩ := h
  have er : ∀ k n md off, ALOOKUP (ADELKEY fd fs.infds) k = some (UStream n,md,off) ↔
      ALOOKUP fs.infds k = some (UStream n,md,off) := by
    intro k n md off
    by_cases e : k = fd
    · subst k
      rw [d]
      have z : ∀ l : List (Nat × inode × mode × Nat), ALOOKUP (ADELKEY fd l) fd = none := by
        intro l
        unfold ADELKEY
        induction l with
        | nil => rfl
        | cons x xs ih =>
          obtain ⟨j,y⟩ := x
          by_cases a : j = fd <;> simp [FILTER,ALOOKUP,a,ih]
      simp [z]
    rw [eraseLookup _ _ _ e]
  exact ⟨i,o,r,g,b,fun _ _ _ => (er ..).trans (u ..),fun _ _ _ => (er ..).trans (v ..),
    fun _ _ _ => (er ..).trans (w ..)⟩

theorem swapSplit {s i j : heap} (e : SPLIT s (i,j)) : SPLIT s (j,i) := by
  obtain ⟨a,b⟩ := e
  constructor
  · rw [← a]
    funext z
    exact propext (or_comm)
  · unfold DISJOINT at *
    rw [← b]
    funext z
    exact propext (and_comm)

theorem startStr {fs : IO_fs} {fd : Nat} {is : v} {text : List char}
    (g : get_fd_content fs fd = some (text,0)) (m : get_mode fs fd = some ReadMode) :
    INSTREAM_BUFFERED_FD [] fd is ⋆ₕ STDIO fs ⟹ₕ STDIO fs ⋆ₕ INSTREAM_STR fd is text fs := by
  rintro t ⟨i,j,e,a,b⟩
  exact ⟨j,i,swapSplit e,b,[],[],text,(pureR _ _ _).mpr ⟨a,rfl,g,m⟩⟩

theorem startStdin {fs : IO_fs} {is : v} {text : List char}
    (h : stdin_content fs = some text) :
    INSTREAM_BUFFERED_FD [] 0 is ⋆ₕ STDIO fs ⟹ₕ STDIO fs ⋆ₕ INSTREAM_STR 0 is text fs := by
  intro t b
  have ⟨i,j,e,x,y⟩ := b
  obtain ⟨⟨ll,u⟩,_⟩ := (pureR _ _ _).mp y
  have wf := ((pureR _ _ _).mp u).2
  unfold stdin_content at h
  split at h
  · rename_i d
    obtain ⟨_,n,o,a,z⟩ := wf.1 0 (by
      change ((alist_to_fmap fs.infds).look 0).isSome = true
      rw [fmapLookup,d]; rfl)
    change ALOOKUP fs.infds 0 = _ at a
    rw [d] at a
    cases a
    change ((alist_to_fmap fs.inode_tbl).look _).isSome = true at z
    rw [fmapLookup] at z
    apply startStr (m := by simp [get_mode,d,OPTION_MAP]) _ t b
    cases c : ALOOKUP fs.inode_tbl (UStream (mlit "stdin")) <;>
      simp_all only [Option.isSome_none, Bool.false_eq_true, get_fd_content,d,OPTION_BIND,THE]
  · contradiction

theorem toLines {fs : IO_fs} {fd : Nat} {is : v} {text : List char} (c : char) :
    STDIO fs ⋆ₕ INSTREAM_STR fd is text fs ⟹ₕ
      STDIO fs ⋆ₕ INSTREAM_LINES c fd is (lines_of_gen c (implode text)) fs := by
  rintro t ⟨i,j,e,a,b⟩
  exact ⟨i,j,e,a,text,(pureR _ _ _).mpr ⟨b,rfl⟩⟩

theorem contentSome (fs : IO_fs) (fname : mlstring) :
    inFS_fname fs fname ∧ consistentFS fs → ∃ s, file_content fs fname = some s := by
  rintro ⟨⟨i,e⟩,h⟩
  have a : ((alist_to_fmap fs.inode_tbl).look (File i)).isSome = true := h _ _ e
  rw [fmapLookup] at a
  unfold file_content
  rw [e]
  cases b : ALOOKUP fs.inode_tbl (File i) <;> simp_all

theorem indexEl [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) :
    EL i l = l[i] := by
  induction l generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem lineCount (c : char) (l : List char) (ne : l ≠ []) :
    (splitlines_at c l).length = (FILTER (c = ·) l).length + (if c = LAST l then 0 else 1) := by
  have a := countFields (c = ·) l
  have b := congrArg List.length (frontLast _ (fieldsNe (c = ·) l))
  simp only [List.length_append,List.length_singleton] at b
  unfold splitlines_at
  dsimp only
  rw [← endFields _ _ ne]
  split <;> omega

theorem packBump {fs : IO_fs} {fd n : Nat} {ll : llist Nat} {t : heap}
    (g : STD_streams fs) (m : get_mode fs fd = some ReadMode)
    (a : IOFS (bumpFD fd {fs with numchars := ll} n) t) :
    STDIO (bumpFD fd fs n) t :=
  packStd (ll := THE (LTL ll)) ((STD_streams_bumpFD _ _ _ (readNotWrite g m)).mpr g) a

theorem sameFD {fd : Nat} {nm : List char} {fs : IO_fs} {s : mlstring}
    (h : stdo fd nm fs s) : fastForwardFD fs fd = fs := by
  rw [fastAsForward]
  simp only [get_fd_content,h.1,OPTION_BIND,h.2]
  cases s
  simp [strlen,explode_implode,forwardZero]

theorem packBL {b l : List word8} {fd : Nat} {is : v} :
    INSTREAM_BUFFERED_BL_FD b l fd is ⟹ₕ INSTREAM_BUFFERED_FD l fd is := by
  rintro s ⟨rr,r,wr,w,buff,v,h⟩
  exact ⟨rr,r,wr,w,buff,b,v,h⟩

theorem lineDesc (c : char) (l r : List char) (a : EVERY (fun x => x ≠ c) l)
    (b : r ≠ [] → HD r = c) :
    lines_of_gen c (implode (l ++ r)) =
      if l = [] ∧ r = [] then [] else
        strcat (implode l) (chr_to_str c) :: lines_of_gen c (implode (TL r)) := by
  have h := (charMiss c l).mp a
  unfold lines_of_gen
  simp only [explode_implode]
  cases r with
  | nil =>
    rw [List.append_nil,linesMiss _ _ h,TL,linesMiss c [] (by simp [EXISTS])]
    by_cases e : l = [] <;> simp [e,MAP]
  | cons y ys =>
    have e : y = c := b (by simp)
    subst y
    have f : EXISTS (c = ·) (l ++ c :: ys) := (hitsAppend ..).mpr (.inr (.inl rfl))
    rw [linesHit _ _ f,(before _ _ _ h).1,dropUntilIncl,(before _ _ _ h).2.2]
    simp [takeUntil,dropUntil,DROP,TL,MAP]

theorem charByteNe (c : char) (l : List char) (a : EVERY (fun x => x ≠ c) l) :
    EVERY (fun w : word8 => w2n w ≠ ORD c) (MAP (n2w ∘ ORD) l) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨h,g⟩ := a
    refine ⟨fun e => h ?_, ih g⟩
    have b := congrArg CHR e
    change CHR (w2n (n2w (ORD x) : word8)) = CHR (ORD c) at b
    rw [byteChar,CHR,dif_pos (show ORD c < 256 from c.val.isLt)] at b
    exact b

theorem frontSing (l : List α) (c : α) : FRONT (l ++ [c]) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [FRONT] at *; exact ih

theorem splitText (c0 : char) :
    ∀ input : List char, ∃ to_read text : List char, input = to_read ++ text ∧
      ((text ≠ [] → HD text = c0) ∧ EVERY (fun c => c ≠ c0) to_read) := by
  intro l
  induction l with
  | nil => exact ⟨[],[],rfl,fun h => False.elim (h rfl),trivial⟩
  | cons x xs ih =>
    by_cases e : x = c0
    · exact ⟨[],_,rfl,fun _ => e,trivial⟩
    obtain ⟨a,b,rfl,h,g⟩ := ih
    exact ⟨x::a,b,rfl,h,e,g⟩

theorem tokenEnd (f : char → Prop) (c : char) (e : f c) (l : List char) :
    mlstring.tokens f (strcat (implode l) (chr_to_str c)) = mlstring.tokens f (implode l) := by
  suffices ∀ n i acc, i + n = l.length →
      tokens_aux f (implode (l ++ [c])) acc i (n+1) = tokens_aux f (implode l) acc i n by
    simp [mlstring.tokens,chr_to_str,strcat,concat,MAP,FLAT,strlit,strlen,LENGTH]
    exact this _ _ _ (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro i acc h
    have a : strsub (implode (l ++ [c])) i = c := by
      rw [show i = 0 + l.length by omega,strsub,elAppend]
      rfl
    cases acc <;> simp [tokens_aux,a,e]
  | succ n ih =>
    intro i acc h
    have a : strsub (implode (l ++ [c])) i = strsub (implode l) i := by
      change EL i (l ++ [c]) = EL i l
      rw [indexEl (l ++ [c]) i (by simp; omega),indexEl l _ (by omega),List.getElem_append_left (by omega)]
    cases acc
    all_goals
      conv => lhs; rw [tokens_aux,a]
      conv => rhs; rw [tokens_aux]
      split <;> rw [ih (i+1) _ (by omega)]

theorem forwardRead {fs : IO_fs} {fd pos : Nat} {l : List char}
    (h : get_fd_content fs fd = some (l,pos)) (n : Nat) :
    get_fd_content (forwardFD fs fd n) fd = some (l,pos+n) := by
  rw [advance,h]
  simp [OPTION_MAP,PAIR_MAP,I,Nat.add_comm]

theorem fromRead {r s : List char} {n : Nat} :
    explode_fromI n (r ++ s) r.length = MAP (n2w ∘ ORD) (s.take n) := by
  simp [explode_fromI,take_fromI,TAKE,DROP,MAP,List.map_take]

theorem elRead (r : List char) (x : char) (s : List char) :
    EL r.length (r ++ x :: s) = x := by
  simpa [EL,HD] using elAppend r (x::s) 0

theorem stdAfter {fs : IO_fs} {k : Nat} {nm : mlstring} {init : List char}
    (h : ALOOKUP fs.infds k = some (UStream nm, WriteMode, LENGTH init))
    (l : List char) (fd : Nat) (md : mode) (pos : Nat) :
    ALOOKUP (up_stdo k fs (implode l)).infds fd = some (UStream nm,md,pos) ↔
      (if k = fd then md = WriteMode ∧ pos = LENGTH l
       else ALOOKUP fs.infds fd = some (UStream nm,md,pos)) := by
  by_cases e : k = fd
  · subst fd
    simp [up_stdo,fsupdate,h,lookup_update,PAIR_MAP,K,I,strlen,eq_comm]
  simp [up_stdo,fsupdate,h,lookup_update,e]

theorem stdOther {fs : IO_fs} {k : Nat} {nm : mlstring} {init : List char}
    (h : ALOOKUP fs.infds k = some (UStream nm, WriteMode, LENGTH init))
    (l : List char) (fd : Nat) (md : mode) (pos : Nat) (nm' : mlstring) (ne : nm ≠ nm') :
    ALOOKUP (up_stdo k fs (implode l)).infds fd = some (UStream nm',md,pos) ↔
      ALOOKUP fs.infds fd = some (UStream nm',md,pos) := by
  by_cases e : k = fd
  · subst fd
    simp [up_stdo,fsupdate,h,lookup_update,PAIR_MAP,K,I,ne]
  simp [up_stdo,fsupdate,h,lookup_update,e]

theorem refNumEq (x : v) (r : Nat) : REF_NUM x r = REF x (ml_translator.NUM_v r) := by
  funext t
  apply propext
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨g,e⟩ := (pureR _ _ _).mp h
    rwa [← show y = ml_translator.NUM_v r from e]
  · exact fun h => ⟨_,(pureR _ _ _).mpr ⟨h,rfl⟩⟩

theorem unpackCells {rr wr b f is : v} {fd r w : Nat} {xs ys : List word8} {t : heap} :
    (&ₕ (is = Conv instreambuffered_con_stamp [f,rr,wr,b] ∧ INSTREAM fd f ∧
        instream_buffered_inv r w xs ys) ⋆ₕ REF_NUM rr r ⋆ₕ REF_NUM wr w ⋆ₕ W8ARRAY b xs) t ↔
    (is = Conv instreambuffered_con_stamp [f,rr,wr,b] ∧ INSTREAM fd f ∧
        instream_buffered_inv r w xs ys) ∧ cells rr wr b r w xs t := by
  rw [refNumEq,refNumEq]
  constructor
  · rintro ⟨a,c,d,⟨i,j,e,h,u⟩,g⟩
    obtain ⟨z,v⟩ := (pureL _ _ _).mp h
    exact ⟨z,a,c,d,⟨i,j,e,v,u⟩,g⟩
  · rintro ⟨z,a,c,d,⟨i,j,e,v,u⟩,g⟩
    exact ⟨a,c,d,⟨i,j,e,(pureL _ _ _).mpr ⟨z,v⟩,u⟩,g⟩

theorem frameChar {p : ffi_proj φ} {f i : v} {H J : hprop} {Q : v → hprop}
    {fs : IO_fs} {ys xs : List word8} {fd r w : Nat} {c : Option char}
    (h : app p f [i] H (POSTv fun y => SEP_EXISTS fun _ : Unit =>
      &ₕ (OPTION_TYPE CHAR c y) ⋆ₕ INSTREAM_BUFFERED_BL_FD_RW xs ys fd r w i))
    (pre : J ⟹ₕ H ⋆ₕ IOFS fs)
    (post : ∀ y, OPTION_TYPE CHAR c y → IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD ys fd i ⟹ₕ Q y) :
    app p f [i] J (POSTv Q) := by
  apply cfApp.app_wgframe p _ _ _ _ _ _ _ h pre
  rintro x s ⟨l,b,d,z,u⟩
  cases x with
  | Val v =>
    obtain ⟨_,z⟩ := z
    obtain ⟨k,rr,wr,buff,fdv,m⟩ := (pureL _ _ _).mp z
    exact addGC _ s (post v k _ ⟨b,l,swapSplit d,u,rr,r,wr,w,buff,xs,fdv,m⟩)
  | _ => exact False.elim z.2

theorem readHead (n : Nat) (cs : List char) (pos : Nat) (h : pos < cs.length) :
    explode_fromI (n+1) cs pos =
      n2w (ORD (EL pos cs)) :: explode_fromI n cs (pos+1) := by
  have e : cs.drop pos = EL pos cs :: cs.drop (pos+1) := by
    induction pos generalizing cs with
    | zero => cases cs <;> simp_all [EL,HD]
    | succ p ih =>
      cases cs with
      | nil => simp at h
      | cons x t => simpa [EL,TL] using ih t (by simpa using h)
  simp only [explode_fromI,take_fromI,TAKE,DROP,MAP,← List.map_drop,e,List.map_cons,
    List.take_succ_cons,Function.comp_apply]

theorem bytesBefore (c : char) (l t : List word8)
    (h : EVERY (fun w => w2n w ≠ ORD c) l) :
    (SPLITP (fun w => w = char_to_word8 c) (l ++ t)).1 =
      l ++ (SPLITP (fun w => w = char_to_word8 c) t).1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [EVERY] at h
    have ne : x ≠ char_to_word8 c := by
      intro e
      apply h.1
      rw [e,char_to_word8,w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_8]
      exact Nat.mod_eq_of_lt c.val.isLt
    simp [SPLITP,ne,ih h.2]

open Aux.M5PartB (starAssoc starComm)

theorem rotateRead (A B C D : hprop) :
    (A ⋆ₕ B) ⋆ₕ (C ⋆ₕ D) = (D ⋆ₕ A) ⋆ₕ (B ⋆ₕ C) := by
  rw [← starAssoc (A ⋆ₕ B),starComm _ D,starAssoc,starAssoc]

theorem refillFrame (fs : IO_fs) (rr wr b : v) (r w : Nat) (xs : List word8)
    (wf : wfFS fs) :
    IOFS fs ⋆ₕ cells rr wr b r w xs =
      (W8ARRAY b xs ⋆ₕ IOx fs_ffi_part fs) ⋆ₕ
      (IOFS_iobuff ⋆ₕ (REF rr (ml_translator.NUM_v r) ⋆ₕ REF wr (ml_translator.NUM_v w))) := by
  have e : IOFS fs = IOx fs_ffi_part fs ⋆ₕ IOFS_iobuff := by
    funext s
    exact propext ⟨fun a => ((pureR _ _ _).mp a).1,fun a => (pureR _ _ _).mpr ⟨a,wf⟩⟩
  rw [e]
  exact rotateRead ..

end Aux.M7PartA

namespace TextIOProof
open Aux.M7PartA
open HOL mlstring cfHeapsBase set_sep semanticPrimitives ml_monadBase
open ml_translator (STRING_TYPE NUM UNIT_TYPE)
open fsFFI Marshalling TextIOProg
open fsFFIProps hiding lineForwardFD
variable {φ : Type}

set_option autoImplicit false
open cfMain (FFI_part_hprop)
open cfLetAuto (VALID_HEAP HPROP_INJ)
open cfApp (app)
open ml_translator (CHAR BOOL LIST_TYPE PAIR_TYPE Arrow Eval)
open std_prelude (OPTION_TYPE SUM_TYPE)
open ml_monad_translator (EvalM MONAD)
open mllist (takeUntil dropUntil foldl)
open misc (insert_atI splitlines Lnext_pos)
open ast (App Opapp Var)
open «namespace» (nsLookup Long Short)

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
local prefix:max "&ₕ" => set_sep.cond

/- HOL4: ADELKEY k ((k,v)::xs) = ADELKEY k xs -/
theorem ADELKEY_cons {α β : Type} (k : α) (v : β) (xs : List (α × β)) :
    ADELKEY k ((k, v) :: xs) = ADELKEY k xs := by
  simp [ADELKEY, FILTER]

/- HOL4: !s. VALID_HEAP s ==> !fs1 fs2 H1 H2. (IOFS fs1 * H1) s /\
                                      (IOFS fs2 * H2) s ==> fs1 = fs2 -/
theorem UNIQUE_IOFS :
    ∀ s : heap, VALID_HEAP s → ∀ (fs1 fs2 : IO_fs) (H1 H2 : hprop),
      (IOFS fs1 ⋆ₕ H1) s ∧ (IOFS fs2 ⋆ₕ H2) s → fs1 = fs2 := by
  rintro s h f g A B ⟨a,b⟩
  obtain ⟨i,x⟩ := ioMember a
  obtain ⟨j,y⟩ := ioMember b
  apply encInj
  exact (cfLetAuto.NON_OVERLAP_FFI_PART _ h _ _ _ _ _ _ _ _
    ⟨y,x,mlit "open_in",.head _,.head _⟩).1

/- HOL4: FFI_part_hprop (IOFS fs) -/
theorem IOFS_FFI_part_hprop (fs : IO_fs) : FFI_part_hprop (IOFS fs) := by
  intro s h
  obtain ⟨⟨x, y, ⟨e, _⟩, ⟨ev, he⟩, _⟩, _⟩ := (pureR _ _ _).mp h
  obtain ⟨hx, _⟩ := (pureR _ _ _).mp he
  unfold one at hx
  change UNION x y = s at e
  subst s x
  exact ⟨_, _, _, ev, Or.inl (Or.inl rfl)⟩

/- HOL4: !fs1 fs2. HPROP_INJ (IOFS fs1) (IOFS fs2) (fs2 = fs1) -/
theorem IOFS_iobuff_HPROP_INJ :
    ∀ fs1 fs2 : IO_fs, HPROP_INJ (IOFS fs1) (IOFS fs2) (fs2 = fs1) := by
  intro f g s h H K a
  rw [pureL]
  constructor
  · intro b
    have e := UNIQUE_IOFS _ h _ _ _ _ ⟨b,a⟩
    exact ⟨e,e ▸ b⟩
  · rintro ⟨rfl,b⟩
    exact b

/- HOL4: IOFS fs = IOFS fs * &(consistentFS fs) -/
theorem IOFS_consistentFS (fs : IO_fs) : IOFS fs = IOFS fs ⋆ₕ &ₕ (consistentFS fs) := by
  apply attachPure
  intro s h
  exact ((pureR _ _ _).mp h).2.2.1

/- HOL4: STDIO fs = STDIO fs * &STD_streams fs -/
theorem STDIO_STD_streams (fs : IO_fs) : STDIO fs = STDIO fs ⋆ₕ &ₕ (STD_streams fs) := by
  apply attachPure
  intro s h
  exact ((pureR _ _ _).mp h).2

/- HOL4: STDIO fs = STDIO fs * &(consistentFS fs) -/
theorem STDIO_consistentFS (fs : IO_fs) : STDIO fs = STDIO fs ⋆ₕ &ₕ (consistentFS fs) := by
  apply attachPure
  intro s h
  obtain ⟨⟨ll, hio⟩, _⟩ := (pureR _ _ _).mp h
  exact ((pureR _ _ _).mp hio).2.2.1

/- HOL4: STDIO (fs with numchars := x) = STDIO fs -/
theorem STDIO_numchars (fs : IO_fs) (x : llist Nat) :
    STDIO { fs with numchars := x } = STDIO fs := by
  rfl

/- HOL4: STDIO (bumpFD fd fs n) = STDIO (forwardFD fs fd n) -/
theorem STDIO_bumpFD (fd n : Nat) (fs : IO_fs) :
    STDIO (bumpFD fd fs n) = STDIO (forwardFD fs fd n) := by
  rfl

/- HOL4: !s. VALID_HEAP s ==> !fs1 fs2 H1 H2. (STDIO fs1 * H1) s /\
                                      (STDIO fs2 * H2) s ==>
              (fs1.infds = fs2.infds /\ fs1.files = fs2.files /\ fs1.maxFD = fs2.maxFD /\ fs1.inode_tbl = fs2.inode_tbl) -/
theorem UNIQUE_STDIO :
    ∀ s : heap, VALID_HEAP s → ∀ (fs1 fs2 : IO_fs) (H1 H2 : hprop),
      (STDIO fs1 ⋆ₕ H1) s ∧ (STDIO fs2 ⋆ₕ H2) s →
      fs1.infds = fs2.infds ∧ fs1.files = fs2.files ∧ fs1.maxFD = fs2.maxFD ∧
      fs1.inode_tbl = fs2.inode_tbl := by
  rintro s h f g A B ⟨a,b⟩
  obtain ⟨i,x⟩ := unpackStd a
  obtain ⟨j,y⟩ := unpackStd b
  have e := UNIQUE_IOFS _ h _ _ _ _ ⟨x,y⟩
  have a := congrArg IO_fs.infds e
  have b := congrArg IO_fs.files e
  have c := congrArg IO_fs.maxFD e
  have d := congrArg IO_fs.inode_tbl e
  exact ⟨a,b,c,d⟩

/- HOL4: HPROP_INJ (STDIO fs1) (STDIO fs2)
           (fs1.infds = fs2.infds /\ fs1.files = fs2.files /\ fs1.maxFD = fs2.maxFD /\ fs1.inode_tbl = fs2.inode_tbl) -/
theorem STDIO_HPROP_INJ (fs1 fs2 : IO_fs) :
    HPROP_INJ (STDIO fs1) (STDIO fs2)
      (fs1.infds = fs2.infds ∧ fs1.files = fs2.files ∧ fs1.maxFD = fs2.maxFD ∧
       fs1.inode_tbl = fs2.inode_tbl) := by
  intro s h H K a
  rw [pureL]
  have same : fs1.infds = fs2.infds ∧ fs1.files = fs2.files ∧ fs1.maxFD = fs2.maxFD ∧
      fs1.inode_tbl = fs2.inode_tbl → STDIO fs1 = STDIO fs2 := by
    cases fs1; cases fs2
    simp only
    rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
  constructor
  · intro b
    have e := UNIQUE_STDIO _ h _ _ _ _ ⟨a,b⟩
    exact ⟨e,by rw [same e]; exact b⟩
  · rintro ⟨e,b⟩
    rw [← same e]
    exact b

/- HOL4: !f fv fv'. FILENAME f fv ==> (FILENAME f fv' <=> fv' = fv) -/
theorem FILENAME_UNICITY_R :
    ∀ (f : mlstring) (fv fv' : v), FILENAME f fv → (FILENAME f fv' ↔ fv' = fv) := by
  rintro f fv fv' ⟨rfl, h⟩
  simp [FILENAME, STRING_TYPE, h.1, h.2]

/- HOL4: !f f' fv. FILENAME f fv ==> (FILENAME f' fv <=> f' = f) -/
theorem FILENAME_UNICITY_L :
    ∀ (f f' : mlstring) (fv : v), FILENAME f fv → (FILENAME f' fv ↔ f' = f) := by
  rintro f f' fv ⟨rfl, h⟩
  simp only [FILENAME, STRING_TYPE, ml_translator.STRING_v, v.Litv.injEq, ast.lit.StrLit.injEq]
  exact ⟨fun g => g.1.symm, by rintro rfl; exact ⟨rfl, h⟩⟩

/- HOL4: !f fv fv'. FILENAME f fv ==> (STRING_TYPE f fv' <=> fv' = fv) -/
theorem FILENAME_STRING_UNICITY_R :
    ∀ (f : mlstring) (fv fv' : v), FILENAME f fv → (STRING_TYPE f fv' ↔ fv' = fv) := by
  rintro f fv fv' ⟨rfl, _⟩
  rfl

/- HOL4: !f f' fv. FILENAME f fv ==> (STRING_TYPE f' fv <=> f' = f) -/
theorem FILENAME_STRING_UNICITY_L :
    ∀ (f f' : mlstring) (fv : v), FILENAME f fv → (STRING_TYPE f' fv ↔ f' = f) := by
  rintro f f' fv ⟨rfl, _⟩
  simp [STRING_TYPE, ml_translator.STRING_v, eq_comm]

/- HOL4: !f fv fv'. STRING_TYPE f fv ==>
    (FILENAME f fv' <=> fv' = fv /\ ¬MEM #"\^@" (explode f) /\ strlen f < 256 * 256) -/
theorem STRING_FILENAME_UNICITY_R :
    ∀ (f : mlstring) (fv fv' : v), STRING_TYPE f fv →
      (FILENAME f fv' ↔ fv' = fv ∧ ¬ MEM (CHR 0) (explode f) ∧ strlen f < 256 * 256) := by
  rintro f fv fv' rfl
  rfl

/- HOL4: !f f' fv. STRING_TYPE f fv ==>
    (FILENAME f' fv <=> f' = f /\ ¬MEM #"\^@" (explode f) /\ strlen f < 256 * 256) -/
theorem STRING_FILENAME_UNICITY_L :
    ∀ (f f' : mlstring) (fv : v), STRING_TYPE f fv →
      (FILENAME f' fv ↔ f' = f ∧ ¬ MEM (CHR 0) (explode f) ∧ strlen f < 256 * 256) := by
  rintro f f' fv rfl
  simp [STRING_TYPE, FILENAME, ml_translator.STRING_v, eq_comm]
  rintro rfl
  rfl

/- HOL4: !v1 v2. BadFileName_exn v1 ==> (BadFileName_exn v2 <=> v2 = v1) -/
theorem BadFileName_UNICITY :
    ∀ v1 v2 : v, BadFileName_exn v1 → (BadFileName_exn v2 ↔ v2 = v1) := by
  rintro v1 v2 rfl
  rfl

/- HOL4: !v1 v2. InvalidFD_exn v1 ==> (InvalidFD_exn v2 <=> v2 = v1) -/
theorem InvalidFD_UNICITY :
    ∀ v1 v2 : v, InvalidFD_exn v1 → (InvalidFD_exn v2 ↔ v2 = v1) := by
  rintro v1 v2 rfl
  rfl

/- HOL4: !v1 v2. EndOfFile_exn v1 ==> (EndOfFile_exn v2 <=> v2 = v1) -/
theorem EndOfFile_UNICITY :
    ∀ v1 v2 : v, EndOfFile_exn v1 → (EndOfFile_exn v2 ↔ v2 = v1) := by
  rintro v1 v2 rfl
  rfl

/- HOL4: !v1 v2. IllegalArgument_exn v1 ==> (IllegalArgument_exn v2 <=> v2 = v1) -/
theorem IllegalArgument_UNICITY :
    ∀ v1 v2 : v, IllegalArgument_exn v1 → (IllegalArgument_exn v2 ↔ v2 = v1) := by
  rintro v1 v2 rfl
  rfl

/- HOL4: !fd name fs out out'. stdo fd name fs out ==> (stdo fd name fs out' <=> out = out') -/
theorem stdo_UNICITY_R :
    ∀ (fd : Nat) (name : List char) (fs : IO_fs) (out out' : mlstring),
      stdo fd name fs out → (stdo fd name fs out' ↔ out = out') := by
  intro fd nm fs out out' h
  constructor
  · intro g
    exact (implode_explode _).symm.trans
      ((congrArg implode (Option.some.inj (h.2.symm.trans g.2))).trans (implode_explode _))
  · rintro rfl
    exact h

/- HOL4: stdo fd name (fs with numchars := l) out ⇔ stdo fd name fs out -/
theorem stdo_numchars (fd : Nat) (name : List char) (fs : IO_fs) (l : llist Nat) (out : mlstring) :
    stdo fd name { fs with numchars := l } out ↔ stdo fd name fs out := by
  rfl

/- HOL4: (up_stdo fd fs x).numchars = fs.numchars -/
theorem up_stdo_numchars (fd : Nat) (fs : IO_fs) (x : mlstring) :
    (up_stdo fd fs x).numchars = fs.numchars := by
  unfold up_stdo fsupdate
  split <;> rfl

/- HOL4: (fsupdate fs fd k pos c).files = fs.files -/
theorem fsupdate_files (fs : IO_fs) (fd k pos : Nat) (c : List char) :
    (fsupdate fs fd k pos c).files = fs.files := by
  unfold fsupdate
  split <;> rfl

/- HOL4: (up_stdo fd fs x).files = fs.files -/
theorem up_stdo_files (fd : Nat) (fs : IO_fs) (x : mlstring) :
    (up_stdo fd fs x).files = fs.files := by
  exact fsupdate_files ..

/- HOL4: (up_stdo fd fs x).maxFD = fs.maxFD -/
theorem up_stdo_maxFD (fd : Nat) (fs : IO_fs) (x : mlstring) :
    (up_stdo fd fs x).maxFD = fs.maxFD := by
  unfold up_stdo fsupdate
  split <;> rfl

/- HOL4: up_stdo fd (fs with numchars := ns) x =
   up_stdo fd fs x with numchars := ns -/
theorem up_stdo_with_numchars (fd : Nat) (fs : IO_fs) (ns : llist Nat) (x : mlstring) :
    up_stdo fd { fs with numchars := ns } x = { up_stdo fd fs x with numchars := ns } := by
  unfold up_stdo fsupdate
  dsimp only
  split <;> rfl

/- HOL4: stdo fd nm fs init ⇒ stdo fd nm (add_stdo fd nm fs out) (strcat init out) -/
theorem stdo_add_stdo (fd : Nat) (nm : List char) (fs : IO_fs) (init out : mlstring) :
    stdo fd nm fs init → stdo fd nm (add_stdo fd nm fs out) (strcat init out) := by
  intro h
  unfold add_stdo
  rw [stdChoice h]
  exact setOut h _

/- HOL4: !fs out. stdo fd nm fs out ==> up_stdo fd fs out = fs -/
theorem up_stdo_unchanged (fd : Nat) (nm : List char) :
    ∀ (fs : IO_fs) (out : mlstring), stdo fd nm fs out → up_stdo fd fs out = fs := by
  intro fs out h
  simp only [up_stdo,fsupdate,h.1]
  rw [updSame _ _ _ (by intro v e; rw [← Option.some.inj (h.2.symm.trans e)]; rfl),
    updSame _ _ _ (by intro v e; rw [← Option.some.inj (h.1.symm.trans e)]; rfl)]
  rfl

/- HOL4: !fs out out'. stdo fd nm fs out ==> stdo fd nm (up_stdo fd fs out') out' -/
theorem stdo_up_stdo (fd : Nat) (nm : List char) :
    ∀ (fs : IO_fs) (out out' : mlstring),
      stdo fd nm fs out → stdo fd nm (up_stdo fd fs out') out' := by
  intro fs out out' h
  exact setOut h _

/- HOL4: stdo fd nm fs out ⇒ add_stdo fd nm fs «» = fs -/
theorem add_stdo_nil (fd : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    stdo fd nm fs out → add_stdo fd nm fs (mlit "") = fs := by
  intro h
  unfold add_stdo
  rw [stdChoice h, show strcat out (mlit "") = out by
    cases out
    simp [strcat, concat, FLAT, MAP, mlit, lit, strlit]]
  exact up_stdo_unchanged _ _ _ _ h

/- HOL4: STD_streams fs ⇒ add_stdout fs «» = fs -/
theorem add_stdout_nil (fs : IO_fs) :
    STD_streams fs → add_stdout fs (mlit "") = fs := by
  rintro ⟨i,o,e,ho,_,_,fo,_⟩
  apply add_stdo_nil _ _ _ (implode o)
  exact ⟨(fo ..).mpr ⟨rfl,rfl,rfl⟩, by rw [explode_implode]; exact ho⟩

/- HOL4: stdo fd nm fs out ⇒
   add_stdo fd nm (add_stdo fd nm fs x1) x2 = add_stdo fd nm fs (x1 ^ x2) -/
theorem add_stdo_o (fd : Nat) (nm : List char) (fs : IO_fs) (out x1 x2 : mlstring) :
    stdo fd nm fs out →
    add_stdo fd nm (add_stdo fd nm fs x1) x2 = add_stdo fd nm fs (strcat x1 x2) := by
  intro h
  have h' := stdo_add_stdo _ _ _ _ x1 h
  unfold add_stdo at *
  rw [stdChoice h', stdChoice h]
  have eq : strcat (strcat out x1) x2 = strcat out (strcat x1 x2) := by
    rw [← implode_explode (strcat (strcat out x1) x2), ← implode_explode (strcat out (strcat x1 x2))]
    simp [explode_strcat]
  rw [eq]
  simp only [up_stdo,fsupdate,h.1,lookup_update,↓reduceIte,Option.map_some,PAIR_MAP,I]
  congr 1 <;> apply updTwice <;> intro v <;> rfl

/- HOL4: (add_stdo fd nm fs x).numchars = fs.numchars -/
theorem add_stdo_numchars (fd : Nat) (nm : List char) (fs : IO_fs) (x : mlstring) :
    (add_stdo fd nm fs x).numchars = fs.numchars := by
  exact up_stdo_numchars ..

/- HOL4: (add_stdo fd nm fs x).maxFD = fs.maxFD -/
theorem add_stdo_maxFD (fd : Nat) (nm : List char) (fs : IO_fs) (x : mlstring) :
    (add_stdo fd nm fs x).maxFD = fs.maxFD := by
  exact up_stdo_maxFD ..

/- HOL4: add_stdo fd nm (fs with numchars := ns) x =
   add_stdo fd nm fs x with numchars := ns -/
theorem add_stdo_with_numchars (fd : Nat) (nm : List char) (fs : IO_fs) (ns : llist Nat)
    (x : mlstring) :
    add_stdo fd nm { fs with numchars := ns } x =
    { add_stdo fd nm fs x with numchars := ns } := by
  exact up_stdo_with_numchars ..

/- HOL4: MAP FST (up_stdo fd fs out).infds = MAP FST fs.infds -/
theorem up_stdo_MAP_FST_infds (fd : Nat) (fs : IO_fs) (out : mlstring) :
    MAP Prod.fst (up_stdo fd fs out).infds = MAP Prod.fst fs.infds := by
  unfold up_stdo fsupdate
  split
  · rfl
  · exact keysUpdate ..

/- HOL4: MAP FST (add_stdo fd nm fs out).infds = MAP FST fs.infds -/
theorem add_stdo_MAP_FST_infds (fd : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    MAP Prod.fst (add_stdo fd nm fs out).infds = MAP Prod.fst fs.infds := by
  exact up_stdo_MAP_FST_infds ..

/- HOL4: MAP FST (up_stdo fd fs out).files = MAP FST fs.files -/
theorem up_stdo_MAP_FST_files (fd : Nat) (fs : IO_fs) (out : mlstring) :
    MAP Prod.fst (up_stdo fd fs out).files = MAP Prod.fst fs.files := by
  rw [up_stdo_files]

/- HOL4: MAP FST (up_stdo fd fs out).inode_tbl = MAP FST fs.inode_tbl -/
theorem up_stdo_MAP_FST_inode_tbl (fd : Nat) (fs : IO_fs) (out : mlstring) :
    MAP Prod.fst (up_stdo fd fs out).inode_tbl = MAP Prod.fst fs.inode_tbl := by
  unfold up_stdo fsupdate
  split
  · rfl
  · exact keysUpdate ..

/- HOL4: MAP FST (add_stdo fd nm fs out).inode_tbl = MAP FST fs.inode_tbl -/
theorem add_stdo_MAP_FST_inode_tbl (fd : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    MAP Prod.fst (add_stdo fd nm fs out).inode_tbl = MAP Prod.fst fs.inode_tbl := by
  exact up_stdo_MAP_FST_inode_tbl ..

/- HOL4: inFS_fname (add_stdo fd nm fs out) = inFS_fname fs -/
theorem inFS_fname_add_stdo (fd : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    inFS_fname (add_stdo fd nm fs out) = inFS_fname fs := by
  unfold inFS_fname add_stdo
  rw [up_stdo_files]

/- HOL4: stdo fd nm fs init ⇒
  file_content (add_stdo fd nm fs out) f = file_content fs f -/
theorem file_content_add_stdo (fd : Nat) (nm : List char) (fs : IO_fs) (init out f : mlstring) :
    stdo fd nm fs init →
    file_content (add_stdo fd nm fs out) f = file_content fs f := by
  intro h
  unfold file_content add_stdo up_stdo fsupdate
  simp [h.1, lookup_update]

/- HOL4: STD_streams fs ⇒ ∃out. stdout fs out -/
theorem STD_streams_stdout (fs : IO_fs) : STD_streams fs → ∃ out, stdout fs out := by
  rintro ⟨i,o,e,ho,he,_,fo,fe⟩
  refine ⟨implode o, (fo ..).mpr ⟨rfl,rfl,rfl⟩, ?_⟩
  rw [explode_implode]
  exact ho

/- HOL4: STD_streams fs ⇒ ∃out. stderr fs out -/
theorem STD_streams_stderr (fs : IO_fs) : STD_streams fs → ∃ out, stderr fs out := by
  rintro ⟨i,o,e,ho,he,_,fo,fe⟩
  refine ⟨implode e, (fe ..).mpr ⟨rfl,rfl,rfl⟩, ?_⟩
  rw [explode_implode]
  exact he

/- HOL4: STD_streams fs ⇒ STD_streams (add_stdout fs out) -/
theorem STD_streams_add_stdout (fs : IO_fs) (out : mlstring) :
    STD_streams fs → STD_streams (add_stdout fs out) := by
  rintro ⟨inp,o,r,ho,hr,u,a,b⟩
  unfold add_stdout add_stdo
  generalize strcat _ _ = s
  obtain ⟨l⟩ := s
  have h := (a 1 WriteMode (LENGTH o)).mpr ⟨rfl,rfl,rfl⟩
  have ne : mlit "stdout" ≠ mlit "stderr" := by
    intro e
    have d := congrArg (fun x => ORD (EL 3 (explode x))) e
    change 111 = 101 at d
    contradiction
  have ni : mlit "stdout" ≠ mlit "stdin" := by
    intro e
    have d := congrArg (fun x => ORD (EL 3 (explode x))) e
    change 111 = 105 at d
    contradiction
  refine ⟨inp,l,r,?_,?_,?_,?_,?_⟩
  · simp [up_stdo,fsupdate,h,lookup_update,ho,hr,ne,K,explode_implode]
  · simp [up_stdo,fsupdate,h,lookup_update,ho,hr,ne,K,explode_implode]
  · intro fd md pos
    rw [stdOther h _ _ _ _ _ ni,u]
  · intro fd md pos
    rw [stdAfter h,a]
    by_cases e : fd = 1
    · simp [e]
    · simp [e,Ne.symm e]
  · intro fd md pos
    rw [stdOther h _ _ _ _ _ ne,b]

/- HOL4: STD_streams fs ⇒ STD_streams (add_stderr fs out) -/
theorem STD_streams_add_stderr (fs : IO_fs) (out : mlstring) :
    STD_streams fs → STD_streams (add_stderr fs out) := by
  rintro ⟨inp,o,r,ho,hr,u,a,b⟩
  unfold add_stderr add_stdo
  generalize strcat _ _ = s
  obtain ⟨l⟩ := s
  have h := (b 2 WriteMode (LENGTH r)).mpr ⟨rfl,rfl,rfl⟩
  have ne : mlit "stderr" ≠ mlit "stdout" := by
    intro e
    have d := congrArg (fun x => ORD (EL 3 (explode x))) e
    change 101 = 111 at d
    contradiction
  have ni : mlit "stderr" ≠ mlit "stdin" := by
    intro e
    have d := congrArg (fun x => ORD (EL 3 (explode x))) e
    change 101 = 105 at d
    contradiction
  refine ⟨inp,o,l,?_,?_,?_,?_,?_⟩
  · simp [up_stdo,fsupdate,h,lookup_update,ho,hr,ne,K,explode_implode]
  · simp [up_stdo,fsupdate,h,lookup_update,ho,hr,ne,K,explode_implode]
  · intro fd md pos
    rw [stdOther h _ _ _ _ _ ni,u]
  · intro fd md pos
    rw [stdOther h _ _ _ _ _ ne,a]
  · intro fd md pos
    rw [stdAfter h,b]
    by_cases e : fd = 2
    · simp [e]
    · simp [e,Ne.symm e]

/- HOL4: STD_streams fs ∧ get_fd_content fs 1 = SOME (content,pos) ⇒
  (fsupdate fs 1 0 (pos + LENGTH s) (insert_atI s pos content)) =
  (add_stdout fs (implode s)) -/
theorem fsupdate_add_stdout_implode (fs : IO_fs) (content s : List char) (pos : Nat) :
    STD_streams fs ∧ get_fd_content fs 1 = some (content, pos) →
    fsupdate fs 1 0 (pos + LENGTH s) (insert_atI s pos content) =
    add_stdout fs (implode s) := by
  rintro ⟨h,g⟩
  obtain ⟨o,e⟩ := STD_streams_stdout fs h
  exact appendOut e g s

/- HOL4: STD_streams fs ∧ get_fd_content fs 1 = SOME (content,pos) ⇒
  (fsupdate fs 1 0 (pos + 1) (insert_atI [c] pos content)) =
  (add_stdout fs (toString c)) -/
theorem fsupdate_add_stdout_str (fs : IO_fs) (content : List char) (pos : Nat) (c : char) :
    STD_streams fs ∧ get_fd_content fs 1 = some (content, pos) →
    fsupdate fs 1 0 (pos + 1) (insert_atI [c] pos content) =
    add_stdout fs (chr_to_str c) := by
  exact fsupdate_add_stdout_implode fs content [c] pos

/- HOL4: STD_streams fs ∧ get_fd_content fs 2 = SOME (content,pos) ⇒
  (fsupdate fs 2 0 (pos + LENGTH s) (insert_atI s pos content)) =
  (add_stderr fs (implode s)) -/
theorem fsupdate_add_stderr_implode (fs : IO_fs) (content s : List char) (pos : Nat) :
    STD_streams fs ∧ get_fd_content fs 2 = some (content, pos) →
    fsupdate fs 2 0 (pos + LENGTH s) (insert_atI s pos content) =
    add_stderr fs (implode s) := by
  rintro ⟨h,g⟩
  obtain ⟨o,e⟩ := STD_streams_stderr fs h
  exact appendOut e g s

/- HOL4: STD_streams fs ∧ get_fd_content fs 2 = SOME (content,pos) ⇒
  (fsupdate fs 2 0 (pos + strlen s) (insert_atI (explode s) pos content)) =
  (add_stderr fs s) -/
theorem fsupdate_add_stderr (fs : IO_fs) (content : List char) (pos : Nat) (s : mlstring) :
    STD_streams fs ∧ get_fd_content fs 2 = some (content, pos) →
    fsupdate fs 2 0 (pos + strlen s) (insert_atI (explode s) pos content) =
    add_stderr fs s := by
  cases s
  rw [explode_implode]
  intro h
  exact fsupdate_add_stderr_implode _ _ _ _ h

/- HOL4: validFD fd (up_stdo fd' fs out) ⇔ validFD fd fs -/
theorem validFD_up_stdo (fd fd' : Nat) (fs : IO_fs) (out : mlstring) :
    validFD fd (up_stdo fd' fs out) ↔ validFD fd fs := by
  change ((alist_to_fmap (up_stdo fd' fs out).infds).look fd).isSome = true ↔ ((alist_to_fmap fs.infds).look fd).isSome = true
  rw [fmapLookup,fmapLookup]
  unfold up_stdo fsupdate
  split
  · rfl
  · simp [lookup_update]
    split <;> simp

/- HOL4: validFD fd (add_stdo fd' nm fs out) ⇔ validFD fd fs -/
theorem validFD_add_stdo (fd fd' : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    validFD fd (add_stdo fd' nm fs out) ↔ validFD fd fs := by
  exact validFD_up_stdo ..

/- HOL4: validFileFD fd (up_stdo fd' fs out).infds ⇔ validFileFD fd fs.infds -/
theorem validFileFD_up_stdo (fd fd' : Nat) (fs : IO_fs) (out : mlstring) :
    validFileFD fd (up_stdo fd' fs out).infds ↔ validFileFD fd fs.infds := by
  unfold validFileFD up_stdo fsupdate
  split
  · rfl
  · simp only [lookup_update]
    split
    · cases ALOOKUP fs.infds fd with
      | none => simp
      | some v =>
        obtain ⟨i,m,p⟩ := v
        simp [I,PAIR_MAP,K]
    · rfl

/- HOL4: validFileFD fd (add_stdo fd' nm fs out).infds ⇔ validFileFD fd fs.infds -/
theorem validFileFD_add_stdo (fd fd' : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    validFileFD fd (add_stdo fd' nm fs out).infds ↔ validFileFD fd fs.infds := by
  exact validFileFD_up_stdo ..

/- HOL4: consistentFS (add_stdout fs s) = consistentFS fs -/
theorem consistentFS_add_stdout (fs : IO_fs) (s : mlstring) :
    consistentFS (add_stdout fs s) = consistentFS fs := by
  unfold add_stdout add_stdo up_stdo fsupdate
  split
  · rfl
  · unfold consistentFS
    simp only [show ∀ (l : List (inode × List char)) (k : inode),
      k ∈ FDOM (alist_to_fmap l) ↔ (ALOOKUP l k).isSome = true from
        fun l k => by rw [← fmapLookup]; rfl, lookup_update]
    simp only [apply_ite Option.isSome,Option.isSome_map,ite_self]

/- HOL4: fd ≠ fd' ⇒
   up_stdo fd (fs with infds updated_by ADELKEY fd') out =
   up_stdo fd fs out with infds updated_by ADELKEY fd' -/
theorem up_stdo_ADELKEY (fd fd' : Nat) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' →
    up_stdo fd { fs with infds := ADELKEY fd' fs.infds } out =
    { up_stdo fd fs out with infds := ADELKEY fd' (up_stdo fd fs out).infds } := by
  intro h
  simp only [up_stdo,fsupdate,eraseLookup _ _ _ h]
  cases ALOOKUP fs.infds fd with
  | none => rfl
  | some v =>
    obtain ⟨i,p⟩ := v
    simp [eraseUpd _ _ _ _ h]

/- HOL4: fd ≠ fd' ⇒
   stdo fd nm (fs with infds updated_by ADELKEY fd') = stdo fd nm fs -/
theorem stdo_ADELKEY (fd fd' : Nat) (nm : List char) (fs : IO_fs) :
    fd ≠ fd' →
    stdo fd nm { fs with infds := ADELKEY fd' fs.infds } = stdo fd nm fs := by
  intro e
  funext out
  simp [stdo,eraseLookup _ _ _ e]

/- HOL4: fd ≠ fd' ⇒
   add_stdo fd nm (fs with infds updated_by ADELKEY fd') out =
   add_stdo fd nm fs out with infds updated_by ADELKEY fd' -/
theorem add_stdo_ADELKEY (fd fd' : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' →
    add_stdo fd nm { fs with infds := ADELKEY fd' fs.infds } out =
    { add_stdo fd nm fs out with infds := ADELKEY fd' (add_stdo fd nm fs out).infds } := by
  intro ne
  unfold add_stdo
  rw [stdo_ADELKEY _ _ _ _ ne, up_stdo_ADELKEY _ _ _ _ ne]

/- HOL4: STD_streams fs ∧ fd ≠ 1 ⇒
   get_fd_content (add_stdout fs out) fd = get_fd_content fs fd -/
theorem get_fd_content_add_stdout (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 1 →
    get_fd_content (add_stdout fs out) fd = get_fd_content fs fd := by
  rintro ⟨h,e⟩
  obtain ⟨o,g⟩ := STD_streams_stdout fs h
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h
  apply otherContent g e
  intro m p d
  exact e ((a _ _ _).mp d).1

/- HOL4: get_mode (add_stdo fd nm fs x) fd' = get_mode fs fd' -/
theorem get_mode_add_stdo (fd fd' : Nat) (nm : List char) (fs : IO_fs) (x : mlstring) :
    get_mode (add_stdo fd nm fs x) fd' = get_mode fs fd' := by
  unfold add_stdo up_stdo fsupdate get_mode
  split
  · rfl
  · simp only [lookup_update]
    split
    · cases ALOOKUP fs.infds fd' <;> rfl
    · rfl

/- HOL4: get_mode (bumpFD fd fs n) fd' = get_mode fs fd' -/
theorem get_mode_bumpFD (fd fd' n : Nat) (fs : IO_fs) :
    get_mode (bumpFD fd fs n) fd' = get_mode fs fd' := by
  simp only [get_mode,bumpFD,lookup_update]
  split
  · cases ALOOKUP fs.infds fd' <;> rfl
  · rfl

/- HOL4: STD_streams fs ∧ fd ≠ 1 ⇒
   linesFD (add_stdout fs out) fd = linesFD fs fd -/
theorem linesFD_add_stdout (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 1 →
    linesFD (add_stdout fs out) fd = linesFD fs fd := by
  intro h
  rw [linesFD, linesFD,get_fd_content_add_stdout _ _ _ h]

/- HOL4: STD_streams fs ∧ fd ≠ 2 ⇒
   get_fd_content (add_stderr fs err) fd = get_fd_content fs fd -/
theorem get_fd_content_add_stderr (fs : IO_fs) (fd : Nat) (err : mlstring) :
    STD_streams fs ∧ fd ≠ 2 →
    get_fd_content (add_stderr fs err) fd = get_fd_content fs fd := by
  rintro ⟨h,e⟩
  obtain ⟨o,g⟩ := STD_streams_stderr fs h
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h
  apply otherContent g e
  intro m p d
  exact e ((b _ _ _).mp d).1

/- HOL4: STD_streams fs ∧ fd ≠ 2 ⇒
   linesFD (add_stderr fs err) fd = linesFD fs fd -/
theorem linesFD_add_stderr (fs : IO_fs) (fd : Nat) (err : mlstring) :
    STD_streams fs ∧ fd ≠ 2 →
    linesFD (add_stderr fs err) fd = linesFD fs fd := by
  intro h
  rw [linesFD, linesFD,get_fd_content_add_stderr _ _ _ h]

/- HOL4: fd ≠ fd' ⇒ up_stdo fd' (forwardFD fs fd n) out = forwardFD (up_stdo fd' fs out) fd n -/
theorem up_stdo_forwardFD (fd fd' n : Nat) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' →
    up_stdo fd' (forwardFD fs fd n) out = forwardFD (up_stdo fd' fs out) fd n := by
  intro h
  simp only [up_stdo,fsupdate,forwardFD,lookup_update,if_neg h]
  cases e : ALOOKUP fs.infds fd' with
  | none => rfl
  | some v =>
    obtain ⟨i,m,p⟩ := v
    simp [commuteUpd _ fd fd' h]

/- HOL4: STD_streams fs ⇒
   up_stdout (fastForwardFD fs fd) out = fastForwardFD (up_stdout fs out) fd -/
theorem up_stdout_fastForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs →
    up_stdout (fastForwardFD fs fd) out = fastForwardFD (up_stdout fs out) fd := by
  intro h
  obtain ⟨s,g⟩ := STD_streams_stdout fs h
  by_cases e : fd = 1
  · subst fd
    rw [sameFD g,sameFD (setOut g out)]
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h
  have d := otherContent g e (fun m p h => e ((a _ _ _).mp h).1) out
  unfold up_stdout
  rw [fastAsForward,fastAsForward,d,up_stdo_forwardFD _ _ _ _ _ e]

/- HOL4: STD_streams fs ⇒
   up_stderr (fastForwardFD fs fd) out = fastForwardFD (up_stderr fs out) fd -/
theorem up_stderr_fastForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs →
    up_stderr (fastForwardFD fs fd) out = fastForwardFD (up_stderr fs out) fd := by
  intro h
  obtain ⟨s,g⟩ := STD_streams_stderr fs h
  by_cases e : fd = 2
  · subst fd
    rw [sameFD g,sameFD (setOut g out)]
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h
  have d := otherContent g e (fun m p h => e ((b _ _ _).mp h).1) out
  unfold up_stderr
  rw [fastAsForward,fastAsForward,d,up_stdo_forwardFD _ _ _ _ _ e]

/- HOL4: fd ≠ fd' ⇒ (stdo fd' nm (forwardFD fs fd n) out ⇔ stdo fd' nm fs out) -/
theorem stdo_forwardFD (fd fd' n : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' → (stdo fd' nm (forwardFD fs fd n) out ↔ stdo fd' nm fs out) := by
  intro h
  simp [stdo,forwardFD,lookup_update,h]

/- HOL4: fd ≠ fd' ⇒ (stdo fd' nm (fastForwardFD fs fd) out ⇔ stdo fd' nm fs out) -/
theorem stdo_fastForwardFD (fd fd' : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' → (stdo fd' nm (fastForwardFD fs fd) out ↔ stdo fd' nm fs out) := by
  intro h
  rw [fastAsForward,stdo_forwardFD _ _ _ _ _ _ h]

/- HOL4: fd ≠ fd' ⇒ add_stdo fd' nm (forwardFD fs fd n) out = forwardFD (add_stdo fd' nm fs out) fd n -/
theorem add_stdo_forwardFD (fd fd' n : Nat) (nm : List char) (fs : IO_fs) (out : mlstring) :
    fd ≠ fd' →
    add_stdo fd' nm (forwardFD fs fd n) out = forwardFD (add_stdo fd' nm fs out) fd n := by
  intro h
  have a : stdo fd' nm (forwardFD fs fd n) = stdo fd' nm fs :=
    funext fun _ => propext (stdo_forwardFD _ _ _ _ _ _ h)
  unfold add_stdo
  rw [a,up_stdo_forwardFD _ _ _ _ _ h]

/- HOL4: STD_streams fs ∧ fd ≠ 1 ⇒
   add_stdout (lineForwardFD fs fd) out = lineForwardFD (add_stdout fs out) fd -/
theorem add_stdout_lineForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 1 →
    add_stdout (fsFFIProps.lineForwardFD fs fd) out =
    fsFFIProps.lineForwardFD (add_stdout fs out) fd := by
  intro h
  unfold fsFFIProps.lineForwardFD
  rw [get_fd_content_add_stdout _ _ _ h]
  split
  · rfl
  · split
    · split
      exact add_stdo_forwardFD _ _ _ _ _ _ h.2
    · rfl

/- HOL4: STD_streams fs ∧ fd ≠ 1 ⇒
   add_stdout (fastForwardFD fs fd) out = fastForwardFD (add_stdout fs out) fd -/
theorem add_stdout_fastForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 1 →
    add_stdout (fastForwardFD fs fd) out = fastForwardFD (add_stdout fs out) fd := by
  intro h
  rw [fastAsForward,fastAsForward,get_fd_content_add_stdout _ _ _ h]
  exact add_stdo_forwardFD _ _ _ _ _ _ h.2

/- HOL4: STD_streams fs ∧ fd ≠ 2 ⇒
   add_stderr (lineForwardFD fs fd) out = lineForwardFD (add_stderr fs out) fd -/
theorem add_stderr_lineForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 2 →
    add_stderr (fsFFIProps.lineForwardFD fs fd) out =
    fsFFIProps.lineForwardFD (add_stderr fs out) fd := by
  intro h
  unfold fsFFIProps.lineForwardFD
  rw [get_fd_content_add_stderr _ _ _ h]
  split
  · rfl
  · split
    · split
      exact add_stdo_forwardFD _ _ _ _ _ _ h.2
    · rfl

/- HOL4: STD_streams fs ∧ fd ≠ 2 ⇒
   add_stderr (fastForwardFD fs fd) out = fastForwardFD (add_stderr fs out) fd -/
theorem add_stderr_fastForwardFD (fs : IO_fs) (fd : Nat) (out : mlstring) :
    STD_streams fs ∧ fd ≠ 2 →
    add_stderr (fastForwardFD fs fd) out = fastForwardFD (add_stderr fs out) fd := by
  intro h
  rw [fastAsForward,fastAsForward,get_fd_content_add_stderr _ _ _ h]
  exact add_stdo_forwardFD _ _ _ _ _ _ h.2

/- HOL4: stdo fd nm fs init ⇒
   FILTER (isFile o FST) (add_stdo fd nm fs out).inode_tbl = FILTER (isFile o FST) fs.inode_tbl -/
theorem FILTER_File_add_stdo (fd : Nat) (nm : List char) (fs : IO_fs) (init out : mlstring) :
    stdo fd nm fs init →
    FILTER (isFile ∘ Prod.fst) (add_stdo fd nm fs out).inode_tbl =
    FILTER (isFile ∘ Prod.fst) fs.inode_tbl := by
  intro h
  simp only [add_stdo, up_stdo, fsupdate, h.1]
  generalize K _ = f
  generalize fs.inode_tbl = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨k,x⟩ := v
    by_cases e : UStream (implode nm) = k
    · subst k
      simp [AFUPDKEY,FILTER,isFile]
    simp [AFUPDKEY,FILTER,e,ih]

/- HOL4: STD_streams fs ⇒
   FILTER (isFile o FST) (add_stdout fs out).inode_tbl = FILTER (isFile o FST) fs.inode_tbl -/
theorem FILTER_File_add_stdout (fs : IO_fs) (out : mlstring) :
    STD_streams fs →
    FILTER (isFile ∘ Prod.fst) (add_stdout fs out).inode_tbl =
    FILTER (isFile ∘ Prod.fst) fs.inode_tbl := by
  intro h
  obtain ⟨o,g⟩ := STD_streams_stdout fs h
  exact FILTER_File_add_stdo _ _ _ _ _ g

/- HOL4: STD_streams fs ⇒
   FILTER (isFile o FST) (add_stderr fs out).inode_tbl = FILTER (isFile o FST) fs.inode_tbl -/
theorem FILTER_File_add_stderr (fs : IO_fs) (out : mlstring) :
    STD_streams fs →
    FILTER (isFile ∘ Prod.fst) (add_stderr fs out).inode_tbl =
    FILTER (isFile ∘ Prod.fst) fs.inode_tbl := by
  intro h
  obtain ⟨o,g⟩ := STD_streams_stderr fs h
  exact FILTER_File_add_stdo _ _ _ _ _ g

/- HOL4: STD_streams fs ∧ stdout fs out ⇒
  stdout (add_stderr fs err) out -/
theorem stdout_add_stderr (fs : IO_fs) (out err : mlstring) :
    STD_streams fs ∧ stdout fs out → stdout (add_stderr fs err) out := by
  rintro ⟨h,g⟩
  obtain ⟨o,a⟩ := STD_streams_stderr fs h
  have ne : mlit "stdout" ≠ mlit "stderr" := by
    intro d
    have := congrArg (fun x => ORD (EL 3 (explode x))) d
    change 111 = 101 at this
    contradiction
  simp only [stdout,add_stderr,add_stdo,up_stdo,fsupdate,a.1,stdo,lookup_update]
  simpa [show implode (lit "stdout") = mlit "stdout" from rfl,
    show implode (lit "stderr") = mlit "stderr" from rfl,ne,Ne.symm ne] using g

/- HOL4: STD_streams fs ⇒
  (stdout (add_stderr fs err) = stdout fs) -/
theorem stdout_add_stderr' (fs : IO_fs) (err : mlstring) :
    STD_streams fs → stdout (add_stderr fs err) = stdout fs := by
  intro h
  obtain ⟨out,g⟩ := STD_streams_stdout fs h
  have a := stdout_add_stderr fs out err ⟨h,g⟩
  funext x
  exact propext ((stdo_UNICITY_R _ _ _ _ _ a).trans (stdo_UNICITY_R _ _ _ _ _ g).symm)

/- HOL4: STD_streams fs ∧ stderr fs err ⇒
  stderr (add_stdout fs out) err -/
theorem stderr_add_stdout (fs : IO_fs) (out err : mlstring) :
    STD_streams fs ∧ stderr fs err → stderr (add_stdout fs out) err := by
  rintro ⟨h,g⟩
  obtain ⟨o,a⟩ := STD_streams_stdout fs h
  have ne : mlit "stdout" ≠ mlit "stderr" := by
    intro d
    have := congrArg (fun x => ORD (EL 3 (explode x))) d
    change 111 = 101 at this
    contradiction
  simp only [stderr,add_stdout,add_stdo,up_stdo,fsupdate,a.1,stdo,lookup_update]
  simpa [show implode (lit "stdout") = mlit "stdout" from rfl,
    show implode (lit "stderr") = mlit "stderr" from rfl,ne,Ne.symm ne] using g

/- HOL4: add_stdout fs1 out1 = add_stdout fs2 out2 ∧
  stdout fs1 out ∧ stdout fs2 out ⇒
  out1 = out2 -/
theorem add_stdout_inj (fs1 fs2 : IO_fs) (out1 out2 out : mlstring) :
    add_stdout fs1 out1 = add_stdout fs2 out2 ∧ stdout fs1 out ∧ stdout fs2 out →
    out1 = out2 := by
  rintro ⟨e,h,g⟩
  exact stdInj e h g

/- HOL4: add_stderr fs1 err1 = add_stderr fs2 err2 ∧
  stderr fs1 err ∧ stderr fs2 err ⇒
  err1 = err2 -/
theorem add_stderr_inj (fs1 fs2 : IO_fs) (err1 err2 err : mlstring) :
    add_stderr fs1 err1 = add_stderr fs2 err2 ∧ stderr fs1 err ∧ stderr fs2 err →
    err1 = err2 := by
  rintro ⟨e,h,g⟩
  exact stdInj e h g

/- HOL4: stdin fs i1 p1 ∧ stdin fs i2 p2 ⇒ i1 = i2 ∧ p1 = p2 -/
theorem stdin_11 (fs : IO_fs) (i1 i2 : List char) (p1 p2 : Nat) :
    stdin fs i1 p1 ∧ stdin fs i2 p2 → i1 = i2 ∧ p1 = p2 := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact ⟨Option.some.inj (b.symm.trans d), by simpa using a.symm.trans c⟩

/- HOL4: stdin fs inp pos ⇒ get_fd_content fs 0 = SOME (inp,pos) -/
theorem stdin_get_fd_content (fs : IO_fs) (inp : List char) (pos : Nat) :
    stdin fs inp pos → get_fd_content fs 0 = some (inp, pos) := by
  intro h
  simp [get_fd_content, h.1, h.2, OPTION_BIND]

/- HOL4: stdin fs inp pos ⇒
   stdin (forwardFD fs fd n) inp (if fd = 0 then pos+n else pos) -/
theorem stdin_forwardFD (fs : IO_fs) (inp : List char) (pos fd n : Nat) :
    stdin fs inp pos →
    stdin (forwardFD fs fd n) inp (if fd = 0 then pos + n else pos) := by
  intro h
  refine ⟨?_, h.2⟩
  by_cases e : fd = 0 <;> simp [forwardFD, lookup_update, e, h.1, I, PAIR_MAP, Nat.add_comm]

/- HOL4: stdin fs inp pos ⇒ get_stdin fs = DROP pos inp -/
theorem stdin_get_stdin (fs : IO_fs) (inp : List char) (pos : Nat) :
    stdin fs inp pos → get_stdin fs = DROP pos inp := by
  intro h
  let P := fun p : List char × Nat => stdin fs p.1 p.2
  have hs : P (SELECT P) := Classical.epsilon_spec ⟨(inp,pos),h⟩
  obtain ⟨a,b⟩ := stdin_11 fs _ _ _ _ ⟨hs,h⟩
  change DROP (SELECT P).2 (SELECT P).1 = _
  rw [a,b]

/- HOL4: stdin fs inp pos ⇒
   get_stdin (forwardFD fs fd n) =
   if fd = 0 then
     DROP n (get_stdin fs)
   else get_stdin fs -/
theorem get_stdin_forwardFD (fs : IO_fs) (inp : List char) (pos fd n : Nat) :
    stdin fs inp pos →
    get_stdin (forwardFD fs fd n) =
    if fd = 0 then DROP n (get_stdin fs) else get_stdin fs := by
  intro h
  rw [stdin_get_stdin _ _ _ (stdin_forwardFD _ _ _ _ _ h), stdin_get_stdin _ _ _ h]
  split <;> simp [DROP]

/- HOL4: stdin fs inp pos ⇒
    MAP (λl. l ++ "\n") (splitlines (get_stdin fs)) = linesFD fs 0 -/
theorem linesFD_splitlines_get_stdin (fs : IO_fs) (inp : List char) (pos : Nat) :
    stdin fs inp pos →
    MAP (fun l => l ++ lit "\n") (splitlines (get_stdin fs)) = linesFD fs 0 := by
  intro h
  rw [linesFD, stdin_get_fd_content _ _ _ h, stdin_get_stdin _ _ _ h]

/- HOL4: INSTREAM 0 raw_stdin_v -/
theorem INSTREAM_stdin : INSTREAM 0 raw_stdin_v := by
  exact ⟨⟨_, rfl, rfl⟩, by decide⟩

/- HOL4: OUTSTREAM 1 stdout_v -/
theorem OUTSTREAM_stdout : OUTSTREAM 1 stdout_v := by
  exact ⟨⟨_, rfl, rfl⟩, by decide⟩

/- HOL4: OUTSTREAM 2 stderr_v -/
theorem OUTSTREAM_stderr : OUTSTREAM 2 stderr_v := by
  exact ⟨⟨_, rfl, rfl⟩, by decide⟩

/- HOL4: instream_buffered_inv r w bcontent bactive =
    ∃old unused.
      bcontent = old ++ bactive ++ unused ∧
      1028 <= LENGTH bcontent /\
      LENGTH bcontent < 256**2 /\
      4 <= LENGTH old /\
      LENGTH (old ++ bactive) = w /\
      LENGTH old = r -/
theorem instream_buffered_inv_alt {α : Type} (r w : Nat) (bcontent bactive : List α) :
    instream_buffered_inv r w bcontent bactive ↔
    ∃ old unused : List α,
      bcontent = old ++ bactive ++ unused ∧
      1028 ≤ LENGTH bcontent ∧
      LENGTH bcontent < 256 ^ 2 ∧
      4 ≤ LENGTH old ∧
      LENGTH (old ++ bactive) = w ∧
      LENGTH old = r := by
  simp only [instream_buffered_inv, LENGTH, TAKE, DROP, List.length_append]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,rfl⟩
    refine ⟨bcontent.take r, (bcontent.drop r).drop (w-r), ?_, a,b,?_,?_,?_⟩
    · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    all_goals simp only [List.length_take,List.length_drop]; omega
  · rintro ⟨l,t,rfl,a,b,c,rfl,rfl⟩
    simp only [List.length_append] at *
    refine ⟨a,b,by omega,c,by omega,by omega,by omega,by omega,by omega,?_⟩
    simp [List.append_assoc]

/- HOL4: ∀s sv fs.
     FILENAME s sv ∧
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_raw_openIn_v [sv]
       (IOFS fs)
       (POSTve
          (\fdv. &(INSTREAM (nextFD fs) fdv ∧
                  validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                IOFS (openFileFS s fs ReadMode 0))
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s) * IOFS fs)) -/
theorem raw_openIn_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (fs : IO_fs),
      FILENAME s sv ∧ hasFreeFD fs →
      app p TextIO_raw_openIn_v [sv] (IOFS fs)
        (POSTve
          (fun fdv => &ₕ (INSTREAM (nextFD fs) fdv ∧
              validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            IOFS (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ IOFS fs)) := by
  rintro s sv fs ⟨⟨hs,hn,_⟩,free⟩
  rw [show sv = ml_translator.STRING_v s from hs]
  obtain ⟨nul,eq⟩ := nameProps s hn byteChar
  have le := nextFD_maxFD fs free
  apply appCases
  intro t h
  obtain ⟨a,wf⟩ := (pureR _ _ _).mp h
  refine ⟨IOx fs_ffi_part fs ⋆ₕ IOFS_iobuff,a,?_⟩
  by_cases ok : inFS_fname fs s
  · obtain ⟨ino,hit⟩ := ok
    have mem := wf.2.1 _ _ hit
    change ((alist_to_fmap fs.inode_tbl).look _).isSome = true at mem
    rw [fmapLookup] at mem
    obtain ⟨bytes,g⟩ := Option.isSome_iff_exists.mp mem
    have op := openedFile ReadMode le hit g
    have vf := validFileFD_nextFD fs s ReadMode ⟨⟨ino,hit⟩,wf.2.1,le⟩
    obtain ⟨fnm,md,off,d⟩ := vf
    have valid : validFD (nextFD fs) (openFileFS s fs ReadMode 0) := by
      change ((alist_to_fmap _).look _).isSome = true
      rw [fmapLookup,d]; rfl
    refine openFrame (r := .Val (inVal (ml_translator.STRING_v (descStr (nextFD fs)))))
      (gs := openFileFS s fs ReadMode 0) (x := n2w 0) (xs := n2w8 (nextFD fs))
      (launch_raw_openIn s fs _ _ _ eq (decodeFs encInj fs) (foundFile nul op)
        (fun _ => ⟨rfl,fun _ h => ⟨rfl,h⟩⟩) (fun ne => (ne rfl).elim)) ?_
    intro s' h
    exact (pureL _ _ _).mpr ⟨⟨⟨⟨_,rfl,rfl⟩,freeBound free⟩,valid,ino,hit⟩,
      (pureR _ _ _).mpr ⟨h,wfFS_openFile _ _ _ _ wf⟩⟩
  · refine openFrame (r := .Exn (Conv (some (ExnStamp 5)) []))
      (gs := fs) (x := n2w 1) (xs := REPLICATE 8 (n2w 0))
      (launch_raw_openIn s fs _ _ _ eq (decodeFs encInj fs) (missingFile nul ok)
        (fun he => False.elim ((by simp [n2w,Aux.dimindex_8] : (n2w 1 : word8) ≠ n2w 0) he))
        (fun _ _ h => ⟨rfl,h⟩)) ?_
    intro s' h
    exact (pureL _ _ _).mpr ⟨⟨rfl,ok⟩,(pureR _ _ _).mpr ⟨h,wf⟩⟩

/- HOL4: ∀s sv fs.
     FILENAME s sv ∧
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_raw_openIn_v [sv]
       (STDIO fs)
       (POSTve
          (\fdv. &(INSTREAM (nextFD fs) fdv ∧
                  validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                [HOL4 proof text removed]
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s) * STDIO fs)) -/
theorem raw_openIn_STDIO_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (fs : IO_fs),
      FILENAME s sv ∧ hasFreeFD fs →
      app p TextIO_raw_openIn_v [sv] (STDIO fs)
        (POSTve
          (fun fdv => &ₕ (INSTREAM (nextFD fs) fdv ∧
              validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            STDIO (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ STDIO fs)) := by
  intro s sv fs h
  apply useStd
  intro ll g
  apply veWeaken (raw_openIn_spec p s sv {fs with numchars := ll} h)
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    simp only [nextFD_numchars,openFileFS_fupd_numchars,validFD_numchars] at b c
    exact (pureL _ _ _).mpr ⟨b,packStd (STD_streams_openFileFS _ _ _ _ g) c⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: (!xs. MAP (n2w ∘ ORD) (MAP (CHR ∘ (w2n:word8 -> num)) xs) = xs) /\
  (!xs. MAP (CHR ∘ (w2n:word8 -> num)) (MAP (n2w ∘ ORD) xs) = xs) -/
theorem MAP_MAP_n2w_ORD :
    (∀ xs : List word8, MAP (n2w ∘ ORD) (MAP (CHR ∘ w2n) xs) = xs) ∧
    (∀ xs : List char, MAP (CHR ∘ (w2n : word8 → Nat)) (MAP (n2w ∘ ORD) xs) = xs) := by
  constructor <;> intro xs <;> induction xs <;>
    simp_all only [MAP,List.map_cons,List.map_nil,Function.comp_apply,byteChar,charByte]

/- HOL4: FILENAME s sv ∧
  hasFreeFD fs ⇒
  app (p:'ffi ffi_proj) TextIO_openOut_v [sv]
    (IOFS fs)
    (POSTv fdv.
       &(OUTSTREAM (nextFD fs) fdv ∧
       validFileFD (nextFD fs) (openFileFS s (emptyFile fs s) WriteMode 0).infds) *
     IOFS (openFileFS s (emptyFile fs s) WriteMode 0)) -/
theorem openOut_IOFS_spec (p : ffi_proj φ) (s : mlstring) (sv : v) (fs : IO_fs) :
    FILENAME s sv ∧ hasFreeFD fs →
    app p TextIO_openOut_v [sv] (IOFS fs)
      (POSTv fun fdv =>
        &ₕ (OUTSTREAM (nextFD fs) fdv ∧
          validFileFD (nextFD fs) (openFileFS s (emptyFile fs s) WriteMode 0).infds) ⋆ₕ
        IOFS (openFileFS s (emptyFile fs s) WriteMode 0)) := by
  rintro ⟨⟨hs,hn,_⟩,free⟩
  rw [show sv = ml_translator.STRING_v s from hs]
  obtain ⟨nul,eq⟩ := nameProps s hn byteChar
  have le := nextFD_maxFD fs free
  apply appCases
  intro t h
  obtain ⟨a,wf⟩ := (pureR _ _ _).mp h
  refine ⟨IOx fs_ffi_part fs ⋆ₕ IOFS_iobuff,a,?_⟩
  obtain ⟨ino,hit,g⟩ := ALOOKUP_emptyFile_SOME fs s wf.2.1
  have le' : nextFD (emptyFile fs s) ≤ (emptyFile fs s).maxFD := by
    rw [nextFD_emptyFile]
    unfold emptyFile write_file
    split <;> exact le
  have op := openedFile WriteMode le' hit g
  have wf' := (wfFS_emptyFile fs s).mpr wf
  have vf := validFileFD_nextFD (emptyFile fs s) s WriteMode ⟨⟨ino,hit⟩,wf'.2.1,le'⟩
  rw [nextFD_emptyFile] at op vf
  refine openFrame (r := .Val (outVal (ml_translator.STRING_v (descStr (nextFD fs)))))
    (gs := openFileFS s (emptyFile fs s) WriteMode 0) (x := n2w 0) (xs := n2w8 (nextFD fs))
    (launch_openOut s fs _ _ _ eq (decodeFs encInj fs) (newFile nul op)
      (fun _ => ⟨rfl,fun _ h => ⟨rfl,h⟩⟩) (fun ne => (ne rfl).elim)) ?_
  intro s' h
  exact (pureL _ _ _).mpr ⟨⟨⟨⟨_,rfl,rfl⟩,freeBound free⟩,vf⟩,
    (pureR _ _ _).mpr ⟨h,wfFS_openFile _ _ _ _ wf'⟩⟩

/- HOL4: FILENAME s sv ∧
  hasFreeFD fs ⇒
  app (p:'ffi ffi_proj) TextIO_openOut_v [sv]
    (STDIO fs)
    (POSTv fdv.
       &(OUTSTREAM (nextFD fs) fdv ∧
       validFileFD (nextFD fs) (openFileFS s (emptyFile fs s) WriteMode 0).infds) *
     STDIO (openFileFS s (emptyFile fs s) WriteMode 0)) -/
theorem openOut_STDIO_spec (p : ffi_proj φ) (s : mlstring) (sv : v) (fs : IO_fs) :
    FILENAME s sv ∧ hasFreeFD fs →
    app p TextIO_openOut_v [sv] (STDIO fs)
      (POSTv fun fdv =>
        &ₕ (OUTSTREAM (nextFD fs) fdv ∧
          validFileFD (nextFD fs) (openFileFS s (emptyFile fs s) WriteMode 0).infds) ⋆ₕ
        STDIO (openFileFS s (emptyFile fs s) WriteMode 0)) := by
  intro h
  apply useStd
  intro ll g
  apply valueWeaken (openOut_IOFS_spec p s sv {fs with numchars := ll} h)
  intro v t a
  obtain ⟨b,c⟩ := (pureL _ _ _).mp a
  rw [emptyFile_with_numchars,openFileFS_fupd_numchars] at b c
  exact (pureL _ _ _).mpr ⟨b,packStd (STD_streams_openFileFS _ _ _ _ ((STD_streams_emptyFile ..).mpr g)) c⟩

/- HOL4: ∀fdw fdv fs.
     INSTREAM fdw fdv ⇒
     app (p:'ffi ffi_proj) TextIO_raw_closeIn_v [fdv]
       (IOFS fs)
       (POSTve
          (\u. &(UNIT_TYPE () u /\ validFileFD fdw fs.infds) *
               IOFS (fs with infds updated_by ADELKEY fdw))
          (\e. &(InvalidFD_exn e /\ ¬ validFileFD fdw fs.infds) * IOFS fs)) -/
theorem raw_closeIn_spec (p : ffi_proj φ) :
    ∀ (fdw : Nat) (fdv : v) (fs : IO_fs),
      INSTREAM fdw fdv →
      app p TextIO_raw_closeIn_v [fdv] (IOFS fs)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fdw fs.infds) ⋆ₕ
            IOFS { fs with infds := ADELKEY fdw fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fdw fs.infds) ⋆ₕ IOFS fs)) := by
  rintro fd fdv fs ⟨⟨x,rfl,hx⟩,lt⟩
  rw [show x = Litv (ast.StrLit (implode (MAP (CHR ∘ w2n) (n2w8 fd)))) from hx]
  apply appCases
  intro t h
  obtain ⟨⟨a,b,d,io,xs,arr⟩,wf⟩ := (pureR _ _ _).mp h
  obtain ⟨u,sz⟩ := (pureR _ _ _).mp arr
  cases xs with
  | nil => simp [LENGTH] at sz
  | cons x xs =>
    refine ⟨_,⟨a,b,d,io,u⟩,run_raw_closeIn fs fd lt x xs (decodeFs encInj fs) ?_ ?_⟩
    · rintro valid s ⟨a,b,d,io,u⟩
      exact (pureL _ _ _).mpr ⟨⟨rfl,valid⟩,(pureR _ _ _).mpr
        ⟨⟨a,b,d,io,_,(pureR _ _ _).mpr ⟨u,sz⟩⟩,wfFS_ADELKEY fs fd wf⟩⟩
    · rintro invalid s ⟨a,b,d,io,u⟩
      exact (pureL _ _ _).mpr ⟨⟨rfl,invalid⟩,(pureR _ _ _).mpr
        ⟨⟨a,b,d,io,_,(pureR _ _ _).mpr ⟨u,sz⟩⟩,wf⟩⟩

/- HOL4: ∀fdw fdv fs.
     OUTSTREAM fdw fdv ⇒
     app (p:'ffi ffi_proj) TextIO_closeOut_v [fdv]
       (IOFS fs)
       (POSTve
         (\u. &(UNIT_TYPE () u /\ validFileFD fdw fs.infds) *
              IOFS (fs with infds updated_by ADELKEY fdw))
         (\e. &(InvalidFD_exn e /\ ¬ validFileFD fdw fs.infds) * IOFS fs)) -/
theorem closeOut_spec (p : ffi_proj φ) :
    ∀ (fdw : Nat) (fdv : v) (fs : IO_fs),
      OUTSTREAM fdw fdv →
      app p TextIO_closeOut_v [fdv] (IOFS fs)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fdw fs.infds) ⋆ₕ
            IOFS { fs with infds := ADELKEY fdw fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fdw fs.infds) ⋆ₕ IOFS fs)) := by
  rintro fd fdv fs ⟨⟨x,rfl,hx⟩,lt⟩
  rw [show x = Litv (ast.StrLit (implode (MAP (CHR ∘ w2n) (n2w8 fd)))) from hx]
  apply appCases
  intro t h
  obtain ⟨⟨a,b,d,io,xs,arr⟩,wf⟩ := (pureR _ _ _).mp h
  obtain ⟨u,sz⟩ := (pureR _ _ _).mp arr
  cases xs with
  | nil => simp [LENGTH] at sz
  | cons x xs =>
    refine ⟨_,⟨a,b,d,io,u⟩,run_closeOut fs fd lt x xs (decodeFs encInj fs) ?_ ?_⟩
    · rintro valid s ⟨a,b,d,io,u⟩
      exact (pureL _ _ _).mpr ⟨⟨rfl,valid⟩,(pureR _ _ _).mpr
        ⟨⟨a,b,d,io,_,(pureR _ _ _).mpr ⟨u,sz⟩⟩,wfFS_ADELKEY fs fd wf⟩⟩
    · rintro invalid s ⟨a,b,d,io,u⟩
      exact (pureL _ _ _).mpr ⟨⟨rfl,invalid⟩,(pureR _ _ _).mpr
        ⟨⟨a,b,d,io,_,(pureR _ _ _).mpr ⟨u,sz⟩⟩,wf⟩⟩

/- HOL4: ∀fd fs fdv.
     INSTREAM fd fdv ⇒
     app (p:'ffi ffi_proj) TextIO_raw_closeIn_v [fdv]
       (STDIO fs)
       (POSTve
          (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
               STDIO (fs with infds updated_by ADELKEY fd))
          (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * STDIO fs)) -/
theorem raw_closeIn_STDIO_spec (p : ffi_proj φ) :
    ∀ (fd : Nat) (fs : IO_fs) (fdv : v),
      INSTREAM fd fdv →
      app p TextIO_raw_closeIn_v [fdv] (STDIO fs)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
            STDIO { fs with infds := ADELKEY fd fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ STDIO fs)) := by
  intro fd fs fdv h
  apply useStd
  intro ll g
  apply veWeaken (raw_closeIn_spec p fd fdv {fs with numchars := ll} h)
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd (stdErase g b.2) c⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: ∀fd fs fdv.
     OUTSTREAM fd fdv ⇒
     app (p:'ffi ffi_proj) TextIO_closeOut_v [fdv]
       (STDIO fs)
       (POSTve
          (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
               STDIO (fs with infds updated_by ADELKEY fd))
          (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * STDIO fs)) -/
theorem closeOut_STDIO_spec (p : ffi_proj φ) :
    ∀ (fd : Nat) (fs : IO_fs) (fdv : v),
      OUTSTREAM fd fdv →
      app p TextIO_closeOut_v [fdv] (STDIO fs)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
            STDIO { fs with infds := ADELKEY fd fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ STDIO fs)) := by
  intro fd fs fdv h
  apply useStd
  intro ll g
  apply veWeaken (closeOut_spec p fd fdv {fs with numchars := ll} h)
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd (stdErase g b.2) c⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: wfFS fs ⇒ 0 < n ⇒
   MAX (i+n) 2048 <= LENGTH rest ⇒ i + n < 256**2 ⇒
  [HOL4 proof text removed]
  get_mode fs fd = SOME WriteMode ⇒
  FD fd fdv ⇒ NUM n nv ⇒ NUM i iv ⇒
  bc = h1 :: h2 :: h3 :: h4 :: rest ⇒
  app (p:'ffi ffi_proj) TextIO_writei_v [fdv;nv;iv]
  (IOx fs_ffi_part fs * W8ARRAY iobuff_loc bc)
  (POSTve
    (\nwv. SEP_EXISTS nw. &(NUM nw nwv) * &(nw > 0) * &(nw <= n) *
           W8ARRAY iobuff_loc (0w :: n2w2 nw ++ (n2w i :: rest)) *
           IOx fs_ffi_part
               (fsupdate fs fd (1 + Lnext_pos fs.numchars) (pos + nw)
                  (insert_atI (TAKE nw (MAP (CHR o w2n) (DROP i rest))) pos
                                    content)))
    (\e. &(InvalidFD_exn e) * W8ARRAY iobuff_loc (1w :: n2w n :: n2w2 i ++ rest) * &(F) *
         IOFS (fs with numchars:= THE(LDROP (1 + Lnext_pos fs.numchars) fs.numchars)))) -/
theorem writei_spec (p : ffi_proj φ) (fs : IO_fs) (n i fd pos : Nat) (content : List char)
    (h1 h2 h3 h4 : word8) (rest bc : List word8) (fdv nv iv : v) :
    wfFS fs → 0 < n →
    MAX (i + n) 2048 ≤ LENGTH rest → i + n < 256 ^ 2 →
    get_fd_content fs fd = some (content, pos) →
    get_mode fs fd = some WriteMode →
    FD fd fdv → NUM n nv → NUM i iv →
    bc = h1 :: h2 :: h3 :: h4 :: rest →
    app p TextIO_writei_v [fdv, nv, iv] (IOx fs_ffi_part fs ⋆ₕ W8ARRAY iobuff_loc bc)
      (POSTve
        (fun nwv => SEP_EXISTS fun nw : Nat =>
          &ₕ (NUM nw nwv) ⋆ₕ &ₕ (nw > 0) ⋆ₕ &ₕ (nw ≤ n) ⋆ₕ
          W8ARRAY iobuff_loc ((n2w 0 : word8) :: n2w2 nw ++ (n2w i :: rest)) ⋆ₕ
          IOx fs_ffi_part
            (fsupdate fs fd (1 + Lnext_pos fs.numchars) (pos + nw)
              (insert_atI (TAKE nw (MAP (CHR ∘ w2n) (DROP i rest))) pos content)))
        (fun e =>
          &ₕ (InvalidFD_exn e) ⋆ₕ
          W8ARRAY iobuff_loc ((n2w 1 : word8) :: n2w n :: n2w2 i ++ rest) ⋆ₕ &ₕ False ⋆ₕ
          IOFS { fs with numchars := THE (LDROP (1 + Lnext_pos fs.numchars) fs.numchars) })) := by
  rintro wf pn bd small hc hm ⟨hx,lt⟩ hn hi rfl
  rw [show fdv = ml_translator.STRING_v (descStr fd) from hx,
    show nv = ml_translator.NUM_v n from hn,show iv = ml_translator.NUM_v i from hi]
  obtain ⟨fuel,step⟩ := fuelFor fs wf
  apply retryLoop encInj fd n i pos content rest lt pn
    (by simp only [MAX,LENGTH] at bd; split at bd <;> omega) small fuel _ fs wf hc hm step h1 h2 h3 h4
  rintro m posM le t ⟨a,b,d,io,arr⟩
  refine ⟨m,b,a,swapSplit d,?_,io⟩
  exact ⟨EMPTY,b,(SPLIT_emp1 ..).mpr rfl,
    (pureR _ _ _).mpr ⟨(pureR _ _ _).mpr ⟨⟨rfl,rfl⟩,posM⟩,le⟩,arr⟩

/- HOL4: !n fs fd i pos h1 h2 h3 h4 rest bc fdv nv iv content.
   wfFS fs ⇒ MAX(i + n) 2048 <= LENGTH rest ⇒ i + n < 256 ** 2 ⇒
   [HOL4 proof text removed]
   get_mode fs fd = SOME WriteMode ⇒
   FD fd fdv ⇒ NUM n nv ⇒ NUM i iv ⇒
   bc = h1 :: h2 :: h3 :: h4 :: rest ⇒
   app (p:'ffi ffi_proj) TextIO_write_v [fdv;nv;iv]
   (IOx fs_ffi_part fs * W8ARRAY iobuff_loc bc)
   (POSTv nwv. SEP_EXISTS k.
      IOFS(fsupdate fs fd k (pos + n)
                    (insert_atI (TAKE n (MAP (CHR o w2n) (DROP i rest))) pos
                                     content))) -/
theorem write_spec (p : ffi_proj φ) :
    ∀ (n : Nat) (fs : IO_fs) (fd i pos : Nat) (h1 h2 h3 h4 : word8) (rest bc : List word8)
      (fdv nv iv : v) (content : List char),
      wfFS fs → MAX (i + n) 2048 ≤ LENGTH rest → i + n < 256 ^ 2 →
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some WriteMode →
      FD fd fdv → NUM n nv → NUM i iv →
      bc = h1 :: h2 :: h3 :: h4 :: rest →
      app p TextIO_write_v [fdv, nv, iv] (IOx fs_ffi_part fs ⋆ₕ W8ARRAY iobuff_loc bc)
        (POSTv fun _ => SEP_EXISTS fun k : Nat =>
          IOFS (fsupdate fs fd k (pos + n)
            (insert_atI (TAKE n (MAP (CHR ∘ w2n) (DROP i rest))) pos content))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro fs fd i pos h1 h2 h3 h4 rest bc fdv nv iv cs wf bd hi hc hm hd hn ho rfl
    rw [show nv = ml_translator.NUM_v n from hn,show iv = ml_translator.NUM_v i from ho]
    have sz : i+n ≤ rest.length ∧ 2048 ≤ rest.length := by
      simp only [MAX,LENGTH] at bd
      split at bd <;> omega
    apply stepWrite
    · rintro rfl s ⟨a,b,d,u,v⟩
      refine ⟨0,?_⟩
      dsimp only
      rw [Nat.add_zero,show TAKE 0 (MAP (CHR ∘ w2n) (DROP i rest)) = [] from rfl,misc.insert_atI_NIL,
        fsupdate_unchanged _ _ _ _ hc]
      exact (pureR _ _ _).mpr ⟨⟨a,b,d,u,_,(pureR _ _ _).mpr ⟨v,by simp [LENGTH]; omega⟩⟩,wf⟩
    intro pn
    have wr := writei_spec p fs n i fd pos cs h1 h2 h3 h4 rest _ fdv _ _ wf pn bd hi hc hm hd rfl rfl rfl
    have w := withoutError wr (by
      rintro e t ⟨a,b,d,h,g⟩
      exact ((pureR _ _ _).mp h).2)
    refine ⟨_,w,?_⟩
    rintro y t ⟨m,a,b,d,u,v⟩
    obtain ⟨a1,a2,d1,u,arr⟩ := u
    obtain ⟨u,le⟩ := (pureR _ _ _).mp u
    obtain ⟨emp1,pm⟩ := (pureR _ _ _).mp u
    obtain ⟨rfl,num⟩ := emp1
    rw [(SPLIT_emp1 ..).mp d1] at arr
    let k := 1 + Lnext_pos fs.numchars
    let out := TAKE m (MAP (CHR ∘ w2n) (DROP i rest))
    let data := insert_atI out pos cs
    let fs' := fsupdate fs fd k (pos+m) data
    have wf' : wfFS fs' := writeWf wf hc _ _ _
    have len : LENGTH out = m := by
      simp only [out,LENGTH,TAKE,MAP,DROP,List.length_take,List.length_map,List.length_drop]
      omega
    refine ⟨m,IOx fs_ffi_part fs' ⋆ₕ W8ARRAY iobuff_loc
      (n2w 0 :: n2w (m/256) :: n2w m :: n2w i :: rest),num,le,⟨b,a,swapSplit d,v,arr⟩,?_,?_⟩
    · intro lt
      have retry := ih (n-m) (by omega) fs' fd (i+m) (pos+m) (n2w 0) (n2w (m/256))
        (n2w m) (n2w i) rest _ fdv _ _ data wf'
        (by simp only [MAX,LENGTH]; split <;> omega) (by omega)
        (get_fd_content_fsupdate _ _ _ _ _ _ hc) (by unfold fs'; exact (get_mode_fsupdate ..).trans hm)
        hd rfl rfl rfl
      apply valueWeaken retry
      rintro x s ⟨l,h⟩
      refine ⟨k+l,?_⟩
      unfold fs' data at h
      rw [fsupdate_o _ _ _ _ _ _ _ _ wf.2.2,show pos+m+(n-m) = pos+n by omega,
        misc.insert_atI_insert_atI _ _ _ _ _ (by rw [len]),splitWrite rest i n m le] at h
      exact h
    · rintro rfl s ⟨a,b,d,v,arr⟩
      exact ⟨k,(pureR _ _ _).mpr ⟨⟨a,b,d,v,_,(pureR _ _ _).mpr ⟨arr,by simp [LENGTH]; omega⟩⟩,wf'⟩⟩

/- HOL4: !fd fdv c cv bc content pos.
    [HOL4 proof text removed]
    get_mode fs fd = SOME WriteMode ⇒
    CHAR c cv ⇒ OUTSTREAM fd fdv ⇒
    app (p:'ffi ffi_proj) TextIO_output1_v [fdv; cv]
    (IOFS fs)
    (POSTv uv.
      &UNIT_TYPE () uv * SEP_EXISTS k.
      IOFS (fsupdate fs fd k (pos+1) (insert_atI [c] pos content))) -/
theorem output1_spec {α : Type} (p : ffi_proj φ) (fs : IO_fs) :
    ∀ (fd : Nat) (fdv : v) (c : char) (cv : v) (_bc : α) (content : List char) (pos : Nat),
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some WriteMode →
      CHAR c cv → OUTSTREAM fd fdv →
      app p TextIO_output1_v [fdv, cv] (IOFS fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ SEP_EXISTS fun k : Nat =>
          IOFS (fsupdate fs fd k (pos + 1) (insert_atI [c] pos content))) := by
  rintro fd fdv c cv _ cs pos hc hm ch ⟨⟨x,rfl,hx⟩,bound⟩
  rw [show cv = Litv (ast.Char c) from ch]
  apply appCases
  intro t h
  obtain ⟨⟨a,b,d,io,xs,arr⟩,wf⟩ := (pureR _ _ _).mp h
  obtain ⟨u,sz⟩ := (pureR _ _ _).mp arr
  rcases xs with _|⟨h1,_|⟨h2,_|⟨h3,_|⟨h4,_|⟨z,zs⟩⟩⟩⟩⟩ <;> simp [LENGTH] at sz
  refine ⟨_,⟨a,b,d,io,u⟩,singleByte x c (h1::h2::h3::h4::z::zs) (by simp) (IOx fs_ffi_part fs)
    (write_spec p 1 fs fd 0 pos h1 h2 h3 h4 (n2w (ORD c)::zs) _ x _ _ cs wf
      (by simp [MAX,LENGTH]; omega) (by decide) hc hm ⟨hx,bound⟩ rfl rfl rfl) ?_⟩
  rintro y s ⟨k,h⟩
  have eq : TAKE 1 (MAP (CHR ∘ w2n) (DROP 0 (n2w (ORD c) :: zs))) = [c] := by
    exact congrArg (fun x => [x]) (byteChar c)
  rw [eq] at h
  exact (pureL _ _ _).mpr ⟨rfl,k,h⟩

/- HOL4: !fd. get_fd_content fs fd = SOME(content, pos) ∧
        get_mode fs fd = SOME WriteMode ∧
   CHAR c cv ∧ OUTSTREAM fd fdv ⇒
   app (p:'ffi ffi_proj) TextIO_output1_v [fdv; cv]
   (STDIO fs)
   (POSTv uv.
     &UNIT_TYPE () uv *
     STDIO (fsupdate fs fd 0 (pos+1) (insert_atI [c] pos content))) -/
theorem output1_STDIO_spec (p : ffi_proj φ) (fs : IO_fs) (content : List char) (pos : Nat)
    (c : char) (cv fdv : v) :
    ∀ fd : Nat,
      get_fd_content fs fd = some (content, pos) ∧ get_mode fs fd = some WriteMode ∧
      CHAR c cv ∧ OUTSTREAM fd fdv →
      app p TextIO_output1_v [fdv, cv] (STDIO fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ
          STDIO (fsupdate fs fd 0 (pos + 1) (insert_atI [c] pos content))) := by
  rintro fd ⟨e,m,a,b⟩
  apply useStd
  intro ll g
  apply valueWeaken (output1_spec p {fs with numchars := ll} fd fdv c cv () content pos e m a b)
  intro v t h
  obtain ⟨d,k,u⟩ := (pureL _ _ _).mp h
  exact (pureL _ _ _).mpr ⟨d,packUpdate g (stdLen g e [c]) u⟩

/- HOL4: CHAR c cv ⇒
  app (p:'ffi ffi_proj) TextIO_output1_v [stdout_v; cv]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv * STDIO (add_stdout fs (toString c))) -/
theorem output1_stdOut_spec (p : ffi_proj φ) (fs : IO_fs) (c : char) (cv : v) :
    CHAR c cv →
    app p TextIO_output1_v [stdout_v, cv] (STDIO fs)
      (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stdout fs (chr_to_str c))) := by
  intro h
  apply stdApp
  intro g
  obtain ⟨l,i,e⟩ := get_fd_content_stdout _ g
  rw [← fsupdate_add_stdout_str _ _ _ _ ⟨g,e⟩]
  exact output1_STDIO_spec _ _ _ _ _ _ _ 1 ⟨e,(STD_streams_get_mode _ g).2.1,h,OUTSTREAM_stdout⟩

/- HOL4: CHAR c cv ∧ fdv = stdout_v ==>
   app (p:'ffi ffi_proj) TextIO_output1_v
     [fdv; cv] (STDIO fs)
     (POSTv uv. &UNIT_TYPE () uv * STDIO (add_stdout fs (toString c))) -/
theorem output1_stdout_spec (p : ffi_proj φ) (fs : IO_fs) (c : char) (cv fdv : v) :
    CHAR c cv ∧ fdv = stdout_v →
    app p TextIO_output1_v [fdv, cv] (STDIO fs)
      (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stdout fs (chr_to_str c))) := by
  rintro ⟨h,rfl⟩
  exact output1_stdOut_spec p fs c cv h

/- HOL4: CHAR c cv ∧ fdv = stderr_v ==>
   app (p:'ffi ffi_proj) TextIO_output1_v
     [fdv; cv] (STDIO fs)
     (POSTv uv. &UNIT_TYPE () uv * STDIO (add_stderr fs (toString c))) -/
theorem output1_stderr_spec (p : ffi_proj φ) (fs : IO_fs) (c : char) (cv fdv : v) :
    CHAR c cv ∧ fdv = stderr_v →
    app p TextIO_output1_v [fdv, cv] (STDIO fs)
      (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stderr fs (chr_to_str c))) := by
  rintro ⟨h,rfl⟩
  apply stdApp
  intro g
  obtain ⟨l,i,e⟩ := get_fd_content_stderr _ g
  rw [← fsupdate_add_stderr _ _ _ _ ⟨g,e⟩,chr_to_str,explode_implode]
  exact output1_STDIO_spec _ _ _ _ _ _ _ 2 ⟨e,(STD_streams_get_mode _ g).2.2,h,OUTSTREAM_stderr⟩

/- HOL4: ∀len off z l.
    len + off ≤ z ∧ z ≤ LENGTH l
    ⇒
    SEG len off l ++ SEG (z − (off + len)) (off + len) l = SEG (z − off) off l -/
theorem SEG_APPEND3 {α : Type} :
    ∀ (len off z : Nat) (l : List α),
      len + off ≤ z ∧ z ≤ LENGTH l →
      SEG len off l ++ SEG (z - (off + len)) (off + len) l = SEG (z - off) off l := by
  rintro len off z l ⟨a,b⟩
  unfold LENGTH at b
  rw [segEq _ _ _ (by omega), segEq _ _ _ (by omega), segEq _ _ _ (by omega)]
  simpa [List.drop_drop, show len + (z - (off + len)) = z - off by omega] using
    (List.take_add (l := l.drop off) (i := len) (j := z - (off + len))).symm

/- HOL4: ∀fd fdv s sv i iv z zv fs content pos.
    OUTSTREAM fd fdv ∧ STRING_TYPE s sv ∧ NUM i iv ∧ NUM z zv ∧
    i ≤ z ∧ z ≤ strlen s ∧
    get_fd_content fs fd = SOME (content, pos) ∧
    get_mode fs fd = SOME WriteMode ⇒
    app (p:'ffi ffi_proj) TextIO_output_aux_v [fdv; sv; iv; zv]
      (IOFS fs)
      (POSTv uv.
         &(UNIT_TYPE () uv) *
         [HOL4 proof text removed]
           IOFS
             (fsupdate fs fd k (pos + (z - i))
                (insert_atI (explode (substring s i (z - i))) pos content))) -/
theorem output_aux_spec (p : ffi_proj φ) :
    ∀ (fd : Nat) (fdv : v) (s : mlstring) (sv : v) (i : Nat) (iv : v) (z : Nat) (zv : v)
      (fs : IO_fs) (content : List char) (pos : Nat),
      OUTSTREAM fd fdv ∧ STRING_TYPE s sv ∧ NUM i iv ∧ NUM z zv ∧
      i ≤ z ∧ z ≤ strlen s ∧
      get_fd_content fs fd = some (content, pos) ∧
      get_mode fs fd = some WriteMode →
      app p TextIO_output_aux_v [fdv, sv, iv, zv] (IOFS fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ SEP_EXISTS fun k : Nat =>
          IOFS (fsupdate fs fd k (pos + (z - i))
            (insert_atI (explode (substring s i (z - i))) pos content))) := by
  rintro fd fdv s sv i iv z zv fs cs pos ⟨⟨⟨x,rfl,hx⟩,bound⟩,hs,hi,hz,iz,sz,hc,hm⟩
  rw [show iv = ml_translator.NUM_v i from hi,show zv = ml_translator.NUM_v z from hz]
  clear hi hz
  have seg (j n : Nat) (h : j+n ≤ z) :
      explode (substring s j n) = ((explode s).drop j).take n := by
    cases s with
    | implode l =>
      change z ≤ l.length at sz
      simp only [substring,if_pos (Nat.le_trans h sz),segEq n j l (by omega)]
      simp [strlit,explode_implode]
  generalize nd : z-i = d
  induction d using Nat.strongRecOn generalizing i fs cs pos with
  | ind d ih =>
    apply appCases
    intro t h
    obtain ⟨⟨a,b,sp,io,xs,arr⟩,wf⟩ := (pureR _ _ _).mp h
    obtain ⟨u,bd⟩ := (pureR _ _ _).mp arr
    refine ⟨_,⟨a,b,sp,io,u⟩,chunkStep x s sv hs i z iz sz xs bd (IOx fs_ffi_part fs) ?_ ?_⟩
    · intro e t ht
      have dz : d = 0 := by omega
      rw [dz,seg i 0 (by omega),List.take_zero,misc.insert_atI_NIL,Nat.add_zero]
      refine (pureL _ _ _).mpr ⟨rfl,0,?_⟩
      change IOFS (fsupdate fs fd 0 pos cs) t
      rw [fsupdate_unchanged _ _ _ _ hc]
      obtain ⟨a,b,sp,io,u⟩ := ht
      exact (pureR _ _ _).mpr ⟨⟨a,b,sp,io,xs,(pureR _ _ _).mpr ⟨u,bd⟩⟩,wf⟩
    intro n pn lim nz
    let part := explode (substring s i n)
    have len : part.length = n := by
      have sl : z ≤ (explode s).length := by cases s; rw [explode_implode]; exact sz
      unfold part
      rw [seg i n nz,List.length_take,List.length_drop]
      omega
    rcases xs with _|⟨h1,_|⟨h2,_|⟨h3,_|⟨h4,rest⟩⟩⟩⟩ <;> simp [LENGTH] at bd
    let data : List word8 := MAP (n2w ∘ ORD) part ++ DROP n rest
    have ds : 2048 ≤ data.length := by
      simp only [data,MAP,DROP,List.length_append,List.length_map,List.length_drop,len]
      omega
    have wr := write_spec p n fs fd 0 pos h1 h2 h3 h4 data _ x _ _ cs wf
      (by unfold MAX; change _ ≤ data.length; split <;> omega) (by omega)
      hc hm ⟨hx,bound⟩ rfl rfl rfl
    have eq : TAKE n (MAP (CHR ∘ w2n) (DROP 0 data)) = part := by
      have e : (fun c : char => CHR (w2n (n2w (ORD c) : word8))) = id := funext byteChar
      simp only [data,TAKE,MAP,DROP,List.drop_zero,List.map_append,List.map_map,Function.comp_def,e,List.map_id]
      rw [← len,List.take_left]
    rw [eq] at wr
    rw [Nat.add_comm 4 n]
    refine ⟨_,wr,?_⟩
    intro y
    apply appCases
    rintro t ⟨k,h⟩
    let fs' := fsupdate fs fd k (pos+n) (insert_atI part pos cs)
    refine ⟨IOFS fs',h,?_⟩
    have call := ih (z-(i+n)) (by omega) (i+n) fs' (insert_atI part pos cs) (pos+n) nz
      (get_fd_content_fsupdate _ _ _ _ _ _ hc) ((get_mode_fsupdate ..).trans hm) rfl
    apply valueWeaken call
    intro y t h
    obtain ⟨unit,l,h⟩ := (pureL _ _ _).mp h
    refine (pureL _ _ _).mpr ⟨unit,k+l,?_⟩
    have join : part ++ explode (substring s (i+n) (z-(i+n))) = explode (substring s i d) := by
      unfold part
      rw [seg i n nz,seg (i+n) _ (by omega),seg i d (by omega)]
      have a := List.take_append_drop n (((explode s).drop i).take d)
      rw [List.take_take,Nat.min_eq_left (show n ≤ d by omega),List.drop_take,List.drop_drop,
        show d-n = z-(i+n) by omega] at a
      exact a
    unfold fs' at h
    rw [fsupdate_o _ _ _ _ _ _ _ _ wf.2.2,show pos+n+(z-(i+n)) = pos+d by omega,
      misc.insert_atI_insert_atI _ _ _ _ _ (by exact congrArg (pos + ·) len.symm),join] at h
    exact h

/- HOL4: !s fd fdv sv fs content pos.
    OUTSTREAM fd fdv ⇒ STRING_TYPE s sv ⇒
    (get_fd_content fs fd = SOME(content, pos)) ⇒
    (get_mode fs fd = SOME WriteMode) ⇒
    app (p:'ffi ffi_proj) TextIO_output_v [fdv; sv]
    (IOFS fs)
    [HOL4 proof text removed]
       SEP_EXISTS k. IOFS (fsupdate fs fd k (pos + (strlen s))
                                    (insert_atI (explode s) pos content))) -/
theorem output_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (fd : Nat) (fdv sv : v) (fs : IO_fs) (content : List char) (pos : Nat),
      OUTSTREAM fd fdv → STRING_TYPE s sv →
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some WriteMode →
      app p TextIO_output_v [fdv, sv] (IOFS fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ SEP_EXISTS fun k : Nat =>
          IOFS (fsupdate fs fd k (pos + strlen s)
            (insert_atI (explode s) pos content))) := by
  intro s fd fdv sv fs content pos o h d m
  apply outputStart fdv sv h
  have a := output_aux_spec p fd fdv s sv 0 _ (strlen s) _ fs content pos
    ⟨o,h,show NUM 0 (ml_translator.NUM_v 0) from rfl,
      show NUM (strlen s) (ml_translator.NUM_v (strlen s)) from rfl,Nat.zero_le _,Nat.le_refl _,d,m⟩
  have e : substring s 0 (strlen s) = s := by
    cases s with
    | implode l =>
      have seg : SEG (LENGTH l) 0 l = l := by
        clear a h
        induction l with
        | nil => rfl
        | cons x xs ih => simp [LENGTH,SEG] at ih ⊢; exact ih
      simpa [substring,strlen,LENGTH,strlit] using congrArg implode seg
  simpa only [Nat.sub_zero,e] using a

/- HOL4: !fd fdv fs content pos s.
   OUTSTREAM fd fdv ∧ get_fd_content fs fd = SOME (content,pos) ∧ get_mode fs fd = SOME WriteMode ∧ STRING_TYPE s sv ⇒
   app (p:'ffi ffi_proj) TextIO_output_v [fdv;sv]
   (STDIO fs)
   [HOL4 proof text removed]
      STDIO (fsupdate fs fd 0 (pos+strlen s) (insert_atI (explode s) pos content))) -/
theorem output_STDIO_spec (p : ffi_proj φ) (sv : v) :
    ∀ (fd : Nat) (fdv : v) (fs : IO_fs) (content : List char) (pos : Nat) (s : mlstring),
      OUTSTREAM fd fdv ∧ get_fd_content fs fd = some (content, pos) ∧
      get_mode fs fd = some WriteMode ∧ STRING_TYPE s sv →
      app p TextIO_output_v [fdv, sv] (STDIO fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ
          STDIO (fsupdate fs fd 0 (pos + strlen s) (insert_atI (explode s) pos content))) := by
  rintro fd fdv fs content pos s ⟨b,e,m,a⟩
  apply useStd
  intro ll g
  apply valueWeaken (output_spec p s fd fdv sv {fs with numchars := ll} content pos b a e m)
  intro v t h
  obtain ⟨d,k,u⟩ := (pureL _ _ _).mp h
  apply (pureL _ _ _).mpr
  refine ⟨d,packUpdate g ?_ u⟩
  cases s
  rw [explode_implode]
  exact stdLen g e _

/- HOL4: !fs sv s.
    STRING_TYPE s sv ⇒
    app (p:'ffi ffi_proj) TextIO_print_v [sv]
    (STDIO fs)
    (POSTv uv. &(UNIT_TYPE () uv) * STDIO (add_stdout fs s)) -/
theorem print_spec (p : ffi_proj φ) :
    ∀ (fs : IO_fs) (sv : v) (s : mlstring),
      STRING_TYPE s sv →
      app p TextIO_print_v [sv] (STDIO fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stdout fs s)) := by
  intro fs sv s h
  apply via_print
  apply stdApp
  intro g
  obtain ⟨l,i,e⟩ := get_fd_content_stdout _ g
  cases s with
  | implode s =>
    rw [← fsupdate_add_stdout_implode _ _ _ _ ⟨g,e⟩]
    simpa only [explode_implode,strlen, LENGTH] using output_STDIO_spec _ _ 1 _ _ _ _ (implode s)
      ⟨OUTSTREAM_stdout,e,(STD_streams_get_mode _ g).2.1,h⟩

/- HOL4: FILENAME name namev ∧
  STRING_TYPE content contentv ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) TextIO_outputFile_v
    [namev; contentv]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv * STDIO (write_file fs name (explode content))) -/
theorem outputFile_spec (p : ffi_proj φ) (name content : mlstring) (namev contentv : v)
    (fs : IO_fs) :
    FILENAME name namev ∧ STRING_TYPE content contentv ∧ hasFreeFD fs →
    app p TextIO_outputFile_v [namev, contentv] (STDIO fs)
      (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ
        STDIO (write_file fs name (explode content))) := by
  rintro ⟨hn,hc,hf⟩
  apply appIntro (b := consistentFS fs) (by
    intro t a
    rw [STDIO_consistentFS] at a
    exact ((pureR _ _ _).mp a).2)
  intro h
  have free : hasFreeFD (emptyFile fs name) := by
    unfold hasFreeFD
    rw [(emptyFile_IO_fs_eq ..).1,(emptyFile_IO_fs_eq ..).2.2]
    exact hf
  have ne := (nextFD_emptyFile fs name).symm
  have e := file_content_emptyFile fs name h
  have d := get_fd_content_openFileFS_nextFD _ _ _ _ WriteMode 0 ⟨e,free,ne⟩
  have m := get_mode_openFileFS_nextFD _ _ _ _ WriteMode 0 ⟨e,free,ne⟩
  apply outputCalls namev contentv (openOut_STDIO_spec p name namev fs ⟨hn,hf⟩)
  intro i
  refine ⟨fun y => &ₕ (UNIT_TYPE () y ∧ OUTSTREAM (nextFD fs) i ∧
      validFileFD (nextFD fs) (openFileFS name (emptyFile fs name) WriteMode 0).infds) ⋆ₕ
    STDIO (fsupdate (openFileFS name (emptyFile fs name) WriteMode 0) (nextFD fs) 0
      (0 + strlen content) (insert_atI (explode content) 0 [])),?_,?_⟩
  · apply appCases
    intro t a
    obtain ⟨⟨o,v⟩,io⟩ := (pureL _ _ _).mp a
    refine ⟨_,io,valueWeaken (output_STDIO_spec p contentv _ _ _ _ _ _ ⟨o,d,m,hc⟩) ?_⟩
    intro u t b
    obtain ⟨x,y⟩ := (pureL _ _ _).mp b
    exact (pureL _ _ _).mpr ⟨⟨x,o,v⟩,y⟩
  · intro y
    apply appCases
    intro t a
    obtain ⟨⟨_,o,v⟩,io⟩ := (pureL _ _ _).mp a
    refine ⟨_,io,?_⟩
    apply cfApp.app_weaken _ _ _ _ _ _ (closeOut_STDIO_spec p _ _ _ o)
    intro r t b
    cases r with
    | Val u =>
      obtain ⟨⟨x,_⟩,z⟩ := (pureL _ _ _).mp b
      rw [outputState _ _ _ _ hf h] at z
      exact (pureL _ _ _).mpr ⟨x,z⟩
    | Exn u => exact (((pureL _ _ _).mp b).1.2 ((validFileFD_fsupdate ..).mpr v)).elim
    | _ => exact b

/- HOL4: Eval env exp (STRING_TYPE x) /\
   (nsLookup env.v (Short «print») = SOME TextIO_print_v) ==>
    EvalM F env st (App Opapp [Var (Short «print»); exp])
      (MONAD UNIT_TYPE exc_ty (print x))
      (MONAD_IO,p:'ffi ffi_proj) -/
theorem EvalM_print {α : Type} (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : IO_fs) (exc_ty : α → v → Prop) :
    Eval env exp (STRING_TYPE x) ∧
    nsLookup env.v (Short (mlit "print")) = some TextIO_print_v →
    EvalM False env st (App Opapp [Var (Short (mlit "print")), exp])
      (MONAD UNIT_TYPE exc_ty (print x)) (MONAD_IO, p) := by
  intro h
  apply cfMonad.EvalM_from_app print p TextIO_print_v MONAD_IO UNIT_TYPE st env exp x _
    TextIO_print_v STRING_TYPE exc_ty _ h
  refine ⟨fun x s => ⟨(),_,rfl⟩,?_⟩
  intro y v s ret new_s d b
  cases b
  apply appCases
  intro t u
  obtain ⟨a,g⟩ := (pureR _ _ _).mp u
  refine ⟨_,a,valueWeaken (print_spec p s v y d) ?_⟩
  intro v t u
  obtain ⟨k,z⟩ := (pureL _ _ _).mp u
  apply (pureL _ _ _).mpr
  refine ⟨k,(pureR _ _ _).mpr ⟨z,?_⟩⟩
  unfold hasFreeFD add_stdout
  rw [add_stdo_MAP_FST_infds,add_stdo_maxFD]
  exact g

/- HOL4: !fs sv s fdv.
    STRING_TYPE s sv ∧ fdv = stderr_v ⇒
    app (p:'ffi ffi_proj) TextIO_output_v [fdv;sv]
    (STDIO fs)
    (POSTv uv. &(UNIT_TYPE () uv) * STDIO (add_stderr fs s)) -/
theorem output_stderr_spec (p : ffi_proj φ) :
    ∀ (fs : IO_fs) (sv : v) (s : mlstring) (fdv : v),
      STRING_TYPE s sv ∧ fdv = stderr_v →
      app p TextIO_output_v [fdv, sv] (STDIO fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stderr fs s)) := by
  rintro fs sv s fdv ⟨h,rfl⟩
  apply stdApp
  intro g
  obtain ⟨l,i,e⟩ := get_fd_content_stderr _ g
  rw [← fsupdate_add_stderr _ _ _ _ ⟨g,e⟩]
  exact output_STDIO_spec _ _ 2 _ _ _ _ _ ⟨OUTSTREAM_stderr,e,(STD_streams_get_mode _ g).2.2,h⟩

/- HOL4: !fs sv s.
    STRING_TYPE s sv ⇒
    app (p:'ffi ffi_proj) TextIO_print_err_v [sv]
    (STDIO fs)
    (POSTv uv. &(UNIT_TYPE () uv) * STDIO (add_stderr fs s)) -/
theorem print_err_spec (p : ffi_proj φ) :
    ∀ (fs : IO_fs) (sv : v) (s : mlstring),
      STRING_TYPE s sv →
      app p TextIO_print_err_v [sv] (STDIO fs)
        (POSTv fun uv => &ₕ (UNIT_TYPE () uv) ⋆ₕ STDIO (add_stderr fs s)) := by
  intro fs sv s h
  exact via_print_err sv (output_stderr_spec p fs sv s stderr_v ⟨h,rfl⟩)

/- HOL4: Eval env exp (STRING_TYPE x) /\
    (nsLookup env.v (Long «TextIO» (Short «print_err»)) =
      SOME TextIO_print_err_v) ==>
    EvalM F env st (App Opapp [Var (Long «TextIO» (Short «print_err»)); exp])
      (MONAD UNIT_TYPE exc_ty (print_err x))
      (MONAD_IO,p:'ffi ffi_proj) -/
theorem EvalM_print_err {α : Type} (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp)
    (x : mlstring) (st : IO_fs) (exc_ty : α → v → Prop) :
    Eval env exp (STRING_TYPE x) ∧
    nsLookup env.v (Long (mlit "TextIO") (Short (mlit "print_err"))) = some TextIO_print_err_v →
    EvalM False env st (App Opapp [Var (Long (mlit "TextIO") (Short (mlit "print_err"))), exp])
      (MONAD UNIT_TYPE exc_ty (print_err x)) (MONAD_IO, p) := by
  intro h
  apply cfMonad.EvalM_from_app print_err p TextIO_print_err_v MONAD_IO UNIT_TYPE st env exp x _
    TextIO_print_err_v STRING_TYPE exc_ty _ h
  refine ⟨fun x s => ⟨(),_,rfl⟩,?_⟩
  intro y v s ret new_s d b
  cases b
  apply appCases
  intro t u
  obtain ⟨a,g⟩ := (pureR _ _ _).mp u
  refine ⟨_,a,valueWeaken (print_err_spec p s v y d) ?_⟩
  intro v t u
  obtain ⟨k,z⟩ := (pureL _ _ _).mp u
  apply (pureL _ _ _).mpr
  refine ⟨k,(pureR _ _ _).mpr ⟨z,?_⟩⟩
  unfold hasFreeFD add_stderr
  rw [add_stdo_MAP_FST_infds,add_stdo_maxFD]
  exact g

/- HOL4: !fs fd fdv n nv. wfFS fs ⇒ FD fd fdv ⇒ NUM n nv ⇒
   n < 256**2 ⇒ MAX n 2048 <= LENGTH rest ⇒
   app (p:'ffi ffi_proj) TextIO_read_v [fdv;nv]
   (W8ARRAY iobuff_loc (h1::h2::h3::h4::rest) * IOx fs_ffi_part fs)
   (POSTve
     (\nrv. SEP_EXISTS (nr : num).
      &(NUM nr nrv) *
      SEP_EXISTS content pos.
        &(get_fd_content fs fd = SOME(content, pos) /\
          [HOL4 proof text removed]
          [HOL4 proof text removed]
          [HOL4 proof text removed]
      [HOL4 proof text removed]
      [HOL4 proof text removed]
        MAP (n2w o ORD) (TAKE nr (DROP pos content))++DROP nr rest))
     (\e. &InvalidFD_exn e * &(get_fd_content fs fd = NONE ∨ get_mode fs fd ≠ SOME ReadMode) * IOFS fs)) -/
theorem read_spec (p : ffi_proj φ) (h1 h2 h3 h4 : word8) (rest : List word8) :
    ∀ (fs : IO_fs) (fd : Nat) (fdv : v) (n : Nat) (nv : v),
      wfFS fs → FD fd fdv → NUM n nv →
      n < 256 ^ 2 → MAX n 2048 ≤ LENGTH rest →
      app p TextIO_read_v [fdv, nv]
        (W8ARRAY iobuff_loc (h1 :: h2 :: h3 :: h4 :: rest) ⋆ₕ IOx fs_ffi_part fs)
        (POSTve
          (fun nrv => SEP_EXISTS fun nr : Nat =>
            &ₕ (NUM nr nrv) ⋆ₕ
            SEP_EXISTS fun content : List char => SEP_EXISTS fun pos : Nat =>
              &ₕ (get_fd_content fs fd = some (content, pos) ∧
                get_mode fs fd = some ReadMode ∧
                nr ≤ MIN n (LENGTH content - pos) ∧
                (nr = 0 ↔ eof fd fs = some True ∨ n = 0)) ⋆ₕ
              IOx fs_ffi_part (bumpFD fd fs nr) ⋆ₕ
              W8ARRAY iobuff_loc ((n2w 0 : word8) :: n2w (nr / 256) :: n2w nr :: h4 ::
                MAP (n2w ∘ ORD) (TAKE nr (DROP pos content)) ++ DROP nr rest))
          (fun e => &ₕ (InvalidFD_exn e) ⋆ₕ
            &ₕ (get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode) ⋆ₕ IOFS fs)) := by
  rintro fs fd fdv n nv wf ⟨hx,lt⟩ hn small bd
  rw [show fdv = ml_translator.STRING_v (descStr fd) from hx,show nv = ml_translator.NUM_v n from hn,
    Aux.M6PartD.swapStar]
  have sz : n ≤ rest.length ∧ 2048 ≤ rest.length := by
    simp only [MAX,LENGTH] at bd
    split at bd <;> omega
  refine call_read fs fd n h1 h2 h3 h4 rest (decodeFs encInj fs) wf lt small sz.1 ?_ ?_
  · intro cs pos m hc hm le z y hy s h
    refine ⟨m,(pureL _ _ _).mpr ⟨hy,cs,pos,?_⟩⟩
    obtain ⟨i,j,d,io,arr⟩ := h
    exact ⟨i,j,d,(pureL _ _ _).mpr ⟨⟨hc,hm,le.1,z⟩,io⟩,arr⟩
  · rintro bad a c s ⟨i,j,d,io,arr⟩
    refine ⟨EMPTY,_,(SPLIT_emp1 ..).mpr rfl,(pureL _ _ _).mpr ⟨rfl,rfl,bad⟩,?_⟩
    exact (pureR _ _ _).mpr
      ⟨⟨i,j,d,io,_,(pureR _ _ _).mpr ⟨arr,by simp [LENGTH]; omega⟩⟩,wf⟩

/- HOL4: !fs fd fdv n nv buf. wfFS fs ⇒ FD fd fdv ⇒ NUM n nv ⇒
   n < 256**2 ⇒ MAX n 1024 <= LENGTH rest ⇒
   app (p:'ffi ffi_proj) TextIO_read_into_v [fdv;buf;nv]
   (W8ARRAY buf (h1::h2::h3::h4::rest) * IOx fs_ffi_part fs)
   (POSTve
     (\nrv. SEP_EXISTS (nr : num).
      &(NUM nr nrv) *
      SEP_EXISTS content pos.
        &(get_fd_content fs fd = SOME(content, pos) /\
          [HOL4 proof text removed]
          (nr <= MIN n (LENGTH content - pos) /\
           nr <= LENGTH content - pos) /\
          [HOL4 proof text removed]
      [HOL4 proof text removed]
      [HOL4 proof text removed]
        MAP (n2w o ORD) (TAKE nr (DROP pos content))++DROP nr rest))
     (\e. &InvalidFD_exn e * &(get_fd_content fs fd = NONE ∨ get_mode fs fd ≠ SOME ReadMode) * IOFS_WO_iobuff fs)) -/
theorem read_into_spec (p : ffi_proj φ) (h1 h2 h3 h4 : word8) (rest : List word8) :
    ∀ (fs : IO_fs) (fd : Nat) (fdv : v) (n : Nat) (nv buf : v),
      wfFS fs → FD fd fdv → NUM n nv →
      n < 256 ^ 2 → MAX n 1024 ≤ LENGTH rest →
      app p TextIO_read_into_v [fdv, buf, nv]
        (W8ARRAY buf (h1 :: h2 :: h3 :: h4 :: rest) ⋆ₕ IOx fs_ffi_part fs)
        (POSTve
          (fun nrv => SEP_EXISTS fun nr : Nat =>
            &ₕ (NUM nr nrv) ⋆ₕ
            SEP_EXISTS fun content : List char => SEP_EXISTS fun pos : Nat =>
              &ₕ (get_fd_content fs fd = some (content, pos) ∧
                get_mode fs fd = some ReadMode ∧
                (nr ≤ MIN n (LENGTH content - pos) ∧ nr ≤ LENGTH content - pos) ∧
                (nr = 0 ↔ eof fd fs = some True ∨ n = 0)) ⋆ₕ
              IOx fs_ffi_part (bumpFD fd fs nr) ⋆ₕ
              W8ARRAY buf ((n2w 0 : word8) :: n2w (nr / 256) :: n2w nr :: h4 ::
                MAP (n2w ∘ ORD) (TAKE nr (DROP pos content)) ++ DROP nr rest))
          (fun e => &ₕ (InvalidFD_exn e) ⋆ₕ
            &ₕ (get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode) ⋆ₕ
            IOFS_WO_iobuff fs)) := by
  rintro fs fd fdv n nv buf wf ⟨hx,lt⟩ hn small bd
  rw [show fdv = ml_translator.STRING_v (descStr fd) from hx,show nv = ml_translator.NUM_v n from hn,
    Aux.M6PartD.swapStar]
  have sz : n ≤ rest.length ∧ 1024 ≤ rest.length := by
    simp only [MAX,LENGTH] at bd
    split at bd <;> omega
  apply withGarbage
  refine call_read_into fs fd n buf h1 h2 h3 h4 rest (decodeFs encInj fs) wf lt small sz.1 ?_ ?_
  · intro cs pos m hc hm le z y hy s h
    apply addGC
    refine ⟨m,(pureL _ _ _).mpr ⟨hy,cs,pos,?_⟩⟩
    obtain ⟨i,j,d,io,arr⟩ := h
    exact ⟨i,j,d,(pureL _ _ _).mpr ⟨⟨hc,hm,le,z⟩,io⟩,arr⟩
  · rintro bad a c s ⟨i,j,d,io,arr⟩
    refine ⟨i,j,d,?_,W8ARRAY buf (n2w 1::a::c::h4::rest),arr⟩
    refine ⟨EMPTY,_,(SPLIT_emp1 ..).mpr rfl,(pureL _ _ _).mpr ⟨rfl,rfl,bad⟩,?_⟩
    exact (pureR _ _ _).mpr ⟨io,wf⟩

/- HOL4: !fd fdv fs content pos off offv.
    len + off <= LENGTH buf ∧
    INSTREAM fd fdv ∧ NUM off offv ∧ NUM len lenv ∧
    [HOL4 proof text removed]
    [HOL4 proof text removed]
    app (p:'ffi ffi_proj) TextIO_raw_input_v [fdv; bufv; offv; lenv]
    [HOL4 proof text removed]
    (POSTv nv. &(NUM (MIN len (LENGTH content - pos)) nv) *
       [HOL4 proof text removed]
                                 off buf) *
       SEP_EXISTS k. IOFS (fsupdate fs fd k (MIN (len + pos) (MAX pos (LENGTH content))) content)) -/
theorem raw_input_IOFS_spec (p : ffi_proj φ) (len : Nat) (lenv bufv : v) (buf : List word8) :
    ∀ (fd : Nat) (fdv : v) (fs : IO_fs) (content : List char) (pos off : Nat) (offv : v),
      len + off ≤ LENGTH buf ∧
      INSTREAM fd fdv ∧ NUM off offv ∧ NUM len lenv ∧
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_raw_input_v [fdv, bufv, offv, lenv] (IOFS fs ⋆ₕ W8ARRAY bufv buf)
        (POSTv fun nv => &ₕ (NUM (MIN len (LENGTH content - pos)) nv) ⋆ₕ
          W8ARRAY bufv (insert_atI (TAKE len (DROP pos (MAP (n2w ∘ ORD) content))) off buf) ⋆ₕ
          SEP_EXISTS fun k : Nat =>
            IOFS (fsupdate fs fd k (MIN (len + pos) (MAX pos (LENGTH content))) content)) := by
  rintro fd fdv fs cs pos off offv ⟨bd,⟨⟨x,rfl,hx⟩,lt⟩,ho,hn,hc⟩ hm
  rw [show offv = ml_translator.NUM_v off from ho,show lenv = ml_translator.NUM_v len from hn,
    show x = ml_translator.STRING_v (descStr fd) from hx]
  apply appCases
  rintro t ⟨i,j,d,a,u⟩
  obtain ⟨⟨l,r,sp,io,xs,h⟩,wf⟩ := (pureR _ _ _).mp a
  obtain ⟨arr,sz⟩ := (pureR _ _ _).mp h
  refine ⟨block fs xs bufv buf,?_,rawLaunch fd bufv off len ?_⟩
  · unfold block
    rw [← Aux.M5PartB.starAssoc]
    exact ⟨i,j,d,⟨l,r,sp,io,arr⟩,u⟩
  intro f step
  apply rawLoop p encInj fd bufv f cs lt step len off pos 0 fs buf xs _ bd sz wf hc hm
  intro k ys hy t h
  unfold block at h
  rw [← Aux.M5PartB.starAssoc] at h
  obtain ⟨i,j,d,⟨l,r,sp,io,arr⟩,u⟩ := h
  have eq : MIN (len+pos) (MAX pos (LENGTH cs)) = pos+min len (cs.length-pos) := by
    unfold MIN MAX LENGTH
    repeat' first | split | omega
  rw [eq]
  have hn : NUM (MIN len (LENGTH cs-pos)) (ml_translator.NUM_v (0+min len (cs.length-pos))) := by
    unfold MIN LENGTH
    rw [Nat.zero_add]
    split <;> simp [ml_translator.NUM,ml_translator.NUM_v] <;> omega
  exact ⟨j,i,swapSplit d,(pureL _ _ _).mpr ⟨hn,u⟩,k,
    (pureR _ _ _).mpr ⟨⟨l,r,sp,io,ys,(pureR _ _ _).mpr ⟨arr,hy⟩⟩,writeWf wf hc _ _ _⟩⟩

/- HOL4: !fd fdv fs content pos off offv len lenv buf bufv.
    len + off <= LENGTH buf ∧
    INSTREAM fd fdv ∧ NUM off offv ∧ NUM len lenv ∧
    [HOL4 proof text removed]
    [HOL4 proof text removed]
    app (p:'ffi ffi_proj) TextIO_raw_input_v [fdv; bufv; offv; lenv]
    (STDIO fs * W8ARRAY bufv buf)
    (POSTv nv. &(NUM (MIN len (LENGTH content - pos)) nv /\
       LENGTH buf = LENGTH (insert_atI (TAKE len (DROP pos (MAP (n2w o ORD) content)))
                                 off buf)) *
       [HOL4 proof text removed]
                                 off buf) *
        STDIO (fsupdate fs fd 0 (MIN (len + pos) (MAX pos (LENGTH content))) content)) -/
theorem raw_input_spec (p : ffi_proj φ) :
    ∀ (fd : Nat) (fdv : v) (fs : IO_fs) (content : List char) (pos off : Nat) (offv : v)
      (len : Nat) (lenv : v) (buf : List word8) (bufv : v),
      len + off ≤ LENGTH buf ∧
      INSTREAM fd fdv ∧ NUM off offv ∧ NUM len lenv ∧
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_raw_input_v [fdv, bufv, offv, lenv] (STDIO fs ⋆ₕ W8ARRAY bufv buf)
        (POSTv fun nv => &ₕ (NUM (MIN len (LENGTH content - pos)) nv ∧
            LENGTH buf =
              LENGTH (insert_atI (TAKE len (DROP pos (MAP (n2w ∘ ORD) content))) off buf)) ⋆ₕ
          W8ARRAY bufv (insert_atI (TAKE len (DROP pos (MAP (n2w ∘ ORD) content))) off buf) ⋆ₕ
          STDIO (fsupdate fs fd 0 (MIN (len + pos) (MAX pos (LENGTH content))) content)) := by
  intro fd fdv fs content pos off offv len lenv buf bufv h m
  apply useStdFrame
  intro ll g
  apply valueWeaken (raw_input_IOFS_spec p len lenv bufv buf fd fdv {fs with numchars := ll}
    content pos off offv h m)
  rintro nv t ⟨i,j,e,a,k,b⟩
  obtain ⟨u,v,d,x,y⟩ := a
  refine ⟨i,j,e,⟨u,v,d,?_,y⟩,packUpdate g (fun f => False.elim ?_) b⟩
  · obtain ⟨z,n⟩ := x
    refine ⟨z,n,?_⟩
    simp only [LENGTH,insert_atI,TAKE,DROP,List.length_append,List.length_take,
      List.length_drop,MAP,List.length_map] at *
    omega
  · obtain ⟨a,b⟩ := readNotWrite g m
    exact f.elim a b

/- HOL4: x < LENGTH l /\ y < LENGTH l /\ z < LENGTH l  /\ ~(y<x) ==>
   TAKE x (DROP z l) ++ TAKE (y - x) (DROP (x+z) l) =
   TAKE y (DROP z l) -/
theorem take_drop_append {α : Type} (x y z : Nat) (l : List α) :
    x < LENGTH l ∧ y < LENGTH l ∧ z < LENGTH l ∧ ¬ (y < x) →
    TAKE x (DROP z l) ++ TAKE (y - x) (DROP (x + z) l) = TAKE y (DROP z l) := by
  intro h
  simpa [TAKE, DROP, List.drop_drop, Nat.add_comm z x, show x + (y-x) = y by omega] using
    (List.take_add (l := l.drop z) (i := x) (j := y-x)).symm

/- HOL4: ∀fs bsize bsizev bactive.
     NUM bsize bsizev ⇒
     app (p:'ffi ffi_proj) TextIO_openStdInSetBufferSize_v [bsizev]
       (IOFS fs)
       (POSTv is. INSTREAM_BUFFERED_FD [] 0 is * IOFS fs) -/
theorem openStdInSetBufferSize_spec {α : Type} (p : ffi_proj φ) :
    ∀ (fs : IO_fs) (bsize : Nat) (bsizev : v) (_bactive : α),
      NUM bsize bsizev →
      app p TextIO_openStdInSetBufferSize_v [bsizev] (IOFS fs)
        (POSTv fun is => INSTREAM_BUFFERED_FD [] 0 is ⋆ₕ IOFS fs) := by
  intro fs n nv _ hn
  rw [show nv = ml_translator.NUM_v n from hn]
  apply valueWeaken (stdAlloc p n (IOFS fs))
  rintro i s ⟨rr,wr,b,xs,rfl,lo,hi,t,u,d,h,g⟩
  have inv : instream_buffered_inv 4 4 xs [] := by
    simp [instream_buffered_inv,LENGTH,TAKE]
    omega
  have st : INSTREAM 0 raw_stdin_v := ⟨⟨_,rfl,rfl⟩,by decide⟩
  exact ⟨t,u,d,⟨rr,4,wr,4,b,xs,_,unpackCells.mpr ⟨⟨rfl,st,inv⟩,h⟩⟩,g⟩

/- HOL4: ∀fs uv.
    UNIT_TYPE () uv ⇒
    app (p:'ffi ffi_proj) TextIO_openStdIn_v [uv]
       (IOFS fs)
       (POSTv is. INSTREAM_BUFFERED_FD [] 0 is * IOFS fs) -/
theorem openStdIn_spec (p : ffi_proj φ) :
    ∀ (fs : IO_fs) (uv : v),
      UNIT_TYPE () uv →
      app p TextIO_openStdIn_v [uv] (IOFS fs)
        (POSTv fun is => INSTREAM_BUFFERED_FD [] 0 is ⋆ₕ IOFS fs) := by
  intro fs uv h
  rw [show uv = Conv none [] from h]
  exact via_openStdIn (openStdInSetBufferSize_spec p fs 4096 _ () rfl)

/- HOL4: ∀bsize bsizev fs.
     NUM bsize bsizev ⇒
     app (p:'ffi ffi_proj) TextIO_openStdInSetBufferSize_v [bsizev]
       (STDIO fs)
       (POSTv is. INSTREAM_BUFFERED_FD [] 0 is * STDIO fs) -/
theorem openStdInSetBufferSize_STDIO_spec (p : ffi_proj φ) :
    ∀ (bsize : Nat) (bsizev : v) (fs : IO_fs),
      NUM bsize bsizev →
      app p TextIO_openStdInSetBufferSize_v [bsizev] (STDIO fs)
        (POSTv fun is => INSTREAM_BUFFERED_FD [] 0 is ⋆ₕ STDIO fs) := by
  intro n v fs h
  apply useStd
  intro ll g
  apply valueWeaken (openStdInSetBufferSize_spec p {fs with numchars := ll} n v () h)
  rintro is t ⟨i,j,e,a,b⟩
  exact ⟨i,j,e,a,packStd g b⟩

/- HOL4: ∀uv fs.
     UNIT_TYPE () uv ⇒
     app (p:'ffi ffi_proj) TextIO_openStdIn_v [uv]
       (STDIO fs)
       (POSTv is. INSTREAM_BUFFERED_FD [] 0 is * STDIO fs) -/
theorem openStdIn_STDIO_spec (p : ffi_proj φ) :
    ∀ (uv : v) (fs : IO_fs),
      UNIT_TYPE () uv →
      app p TextIO_openStdIn_v [uv] (STDIO fs)
        (POSTv fun is => INSTREAM_BUFFERED_FD [] 0 is ⋆ₕ STDIO fs) := by
  intro v fs h
  apply useStd
  intro ll g
  apply valueWeaken (openStdIn_spec p {fs with numchars := ll} v h)
  rintro is t ⟨i,j,e,a,b⟩
  exact ⟨i,j,e,a,packStd g b⟩

/- HOL4: ∀s sv fs bsize bsizev bactive.
     FILENAME s sv ∧
     NUM bsize bsizev /\
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_openInSetBufferSize_v [sv;bsizev]
       (IOFS fs)
       (POSTve
          (\is. &(
                  validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                INSTREAM_BUFFERED_FD [] (nextFD fs) is *
                IOFS (openFileFS s fs ReadMode 0))
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s)
                   * IOFS fs)) -/
theorem openInSetBufferSize_spec {α : Type} (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (fs : IO_fs) (bsize : Nat) (bsizev : v) (_bactive : α),
      FILENAME s sv ∧ NUM bsize bsizev ∧ hasFreeFD fs →
      app p TextIO_openInSetBufferSize_v [sv, bsizev] (IOFS fs)
        (POSTve
          (fun is => &ₕ (validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            INSTREAM_BUFFERED_FD [] (nextFD fs) is ⋆ₕ
            IOFS (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ IOFS fs)) := by
  rintro s sv fs n nv _ ⟨name,hn,free⟩
  rw [show nv = ml_translator.NUM_v n from hn]
  refine veWeaken (fileAlloc sv n (raw_openIn_spec p s sv fs ⟨name,free⟩)) ?_ (fun _ _ a => a)
  rintro i z ⟨f,rr,wr,b,xs,rfl,lo,hi,t,u,d,h,g⟩
  obtain ⟨⟨st,vf,ok⟩,io⟩ := (pureL _ _ _).mp g
  have inv : instream_buffered_inv 4 4 xs [] := by
    simp [instream_buffered_inv,LENGTH,TAKE]
    omega
  exact ⟨t,u,d,(pureL _ _ _).mpr ⟨⟨vf,ok⟩,rr,4,wr,4,b,xs,f,unpackCells.mpr ⟨⟨rfl,st,inv⟩,h⟩⟩,io⟩

/- HOL4: ∀s sv fs.
     FILENAME s sv ∧
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_openIn_v [sv]
       (IOFS fs)
       (POSTve
          (\is. &(
                  validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                INSTREAM_BUFFERED_FD [] (nextFD fs) is *
                IOFS (openFileFS s fs ReadMode 0))
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s)
                   * IOFS fs)) -/
theorem openIn_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (fs : IO_fs),
      FILENAME s sv ∧ hasFreeFD fs →
      app p TextIO_openIn_v [sv] (IOFS fs)
        (POSTve
          (fun is => &ₕ (validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            INSTREAM_BUFFERED_FD [] (nextFD fs) is ⋆ₕ
            IOFS (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ IOFS fs)) := by
  rintro s sv fs ⟨h,g⟩
  exact via_openIn sv (openInSetBufferSize_spec p s sv fs 4096 _ () ⟨h,rfl,g⟩)

/- HOL4: ∀s sv bsize bsizev fs.
     FILENAME s sv ∧
     NUM bsize bsizev ∧
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_openInSetBufferSize_v [sv;bsizev]
       (STDIO fs)
       (POSTve
          (\is. &(validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                INSTREAM_BUFFERED_FD [] (nextFD fs) is *
                [HOL4 proof text removed]
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s) * STDIO fs)) -/
theorem openInSetBufferSize_STDIO_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (bsize : Nat) (bsizev : v) (fs : IO_fs),
      FILENAME s sv ∧ NUM bsize bsizev ∧ hasFreeFD fs →
      app p TextIO_openInSetBufferSize_v [sv, bsizev] (STDIO fs)
        (POSTve
          (fun is => &ₕ (validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            INSTREAM_BUFFERED_FD [] (nextFD fs) is ⋆ₕ
            STDIO (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ STDIO fs)) := by
  intro s sv n v fs h
  apply useStd
  intro ll g
  apply veWeaken (openInSetBufferSize_spec p s sv {fs with numchars := ll} n v () h)
  · rintro v t ⟨i,j,e,a,b⟩
    simp only [nextFD_numchars,openFileFS_fupd_numchars,validFD_numchars] at a b
    exact ⟨i,j,e,a,packStd (STD_streams_openFileFS _ _ _ _ g) b⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: ∀s sv fs.
     FILENAME s sv ∧
     hasFreeFD fs ⇒
     app (p:'ffi ffi_proj) TextIO_openIn_v [sv]
       (STDIO fs)
       (POSTve
          (\is. &(validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧
                  inFS_fname fs s) *
                INSTREAM_BUFFERED_FD [] (nextFD fs) is *
                [HOL4 proof text removed]
          (\e. &(BadFileName_exn e ∧ ~inFS_fname fs s) * STDIO fs)) -/
theorem openIn_STDIO_spec (p : ffi_proj φ) :
    ∀ (s : mlstring) (sv : v) (fs : IO_fs),
      FILENAME s sv ∧ hasFreeFD fs →
      app p TextIO_openIn_v [sv] (STDIO fs)
        (POSTve
          (fun is => &ₕ (validFD (nextFD fs) (openFileFS s fs ReadMode 0) ∧ inFS_fname fs s) ⋆ₕ
            INSTREAM_BUFFERED_FD [] (nextFD fs) is ⋆ₕ
            STDIO (openFileFS s fs ReadMode 0))
          (fun e => &ₕ (BadFileName_exn e ∧ ¬ inFS_fname fs s) ⋆ₕ STDIO fs)) := by
  intro s sv fs h
  apply useStd
  intro ll g
  apply veWeaken (openIn_spec p s sv {fs with numchars := ll} h)
  · rintro v t ⟨i,j,e,a,b⟩
    simp only [nextFD_numchars,openFileFS_fupd_numchars,validFD_numchars] at a b
    exact ⟨i,j,e,a,packStd (STD_streams_openFileFS _ _ _ _ g) b⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: ∀fd fs.
     app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
       (IOFS fs * INSTREAM_BUFFERED_FD bactive fd is)
       (POSTve
          (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
               IOFS (fs with infds updated_by ADELKEY fd))
          (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * IOFS fs)) -/
theorem closeIn_spec (p : ffi_proj φ) (is : v) (bactive : List word8) :
    ∀ (fd : Nat) (fs : IO_fs),
      app p TextIO_closeIn_v [is] (IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
            IOFS { fs with infds := ADELKEY fd fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ IOFS fs)) := by
  intro fd fs
  apply appCases
  rintro t ⟨i,j,d,a,rr,r,wr,w,b,bc,fdv,k,l,_,⟨u,y,_,g,_⟩,_⟩
  obtain ⟨⟨rfl,h,_⟩,_⟩ := (pureL _ _ _).mp g
  refine ⟨STAR (IOFS fs) GC,⟨i,j,d,a,fun _ => True,trivial⟩,?_⟩
  apply via_closeIn
  apply cfApp.app_wgframe p _ _ _ _ GC _ _ (raw_closeIn_spec p fd fdv fs h)
  · exact fun _ => id
  · exact fun _ _ => id

/- HOL4: ∀fd fs.
     fd >= 3 /\ fd <= fs.maxFD ⇒
     app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
       (STDIO fs * INSTREAM_BUFFERED_FD bactive fd is)
       (POSTve
          (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
               STDIO (fs with infds updated_by ADELKEY fd))
          (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * STDIO fs)) -/
theorem closeIn_STDIO_spec (p : ffi_proj φ) (is : v) (bactive : List word8) :
    ∀ (fd : Nat) (fs : IO_fs),
      fd ≥ 3 ∧ fd ≤ fs.maxFD →
      app p TextIO_closeIn_v [is] (STDIO fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTve
          (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
            STDIO { fs with infds := ADELKEY fd fs.infds })
          (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ STDIO fs)) := by
  intro fd fs h
  apply useStdFrame
  intro ll g
  apply veWeaken (closeIn_spec p is bactive fd {fs with numchars := ll})
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd (stdErase g b.2) c⟩
  · intro v t a
    obtain ⟨b,c⟩ := (pureL _ _ _).mp a
    exact (pureL _ _ _).mpr ⟨b,packStd g c⟩

/- HOL4: (n <= LENGTH l - i ==> LENGTH (take_fromI n l i) = n) /\
  (LENGTH l - i <= n ==> LENGTH (take_fromI n l i) = LENGTH l - i) -/
theorem LENGTH_take_fromI {α : Type} (n i : Nat) (l : List α) :
    (n ≤ LENGTH l - i → LENGTH (take_fromI n l i) = n) ∧
    (LENGTH l - i ≤ n → LENGTH (take_fromI n l i) = LENGTH l - i) := by
  simp [take_fromI, LENGTH, TAKE, DROP]
  omega

/- HOL4: (n <= LENGTH l - i ==> LENGTH (explode_fromI n l i) = n) /\
  (LENGTH l - i <= n ==> LENGTH (explode_fromI n l i) = LENGTH l - i) -/
theorem LENGTH_explode_fromI (n i : Nat) (l : List char) :
    (n ≤ LENGTH l - i → LENGTH (explode_fromI n l i) = n) ∧
    (LENGTH l - i ≤ n → LENGTH (explode_fromI n l i) = LENGTH l - i) := by
  simpa [LENGTH, MAP, explode_fromI] using LENGTH_take_fromI n i (MAP ((n2w : Nat → word8) ∘ ORD) l)

/- HOL4: !fd fdv fs content pos.
  is = (Conv instreambuffered_con_stamp [fdv; rr; wr; isbuff]) /\
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_refillBuffer_with_read_v [is;]
  (IOFS fs * INSTREAM_BUFFERED_BL_FD bcontent bactive fd is )
  (POSTv wv. SEP_EXISTS (nr:num) h4 rest.
                 &(NUM nr wv /\
                   LENGTH bcontent =
                    LENGTH (0w::n2w (nr DIV 256)::n2w nr::h4::rest) /\
                   (nr = 0 ⇔ eof fd fs = SOME T) /\
                   (nr = 0 ⇔ ~(pos < STRLEN content)) /\
                   [HOL4 proof text removed]
                   [HOL4 proof text removed]
                 [HOL4 proof text removed]
                    [HOL4 proof text removed]
                    (explode_fromI nr content pos) fd is *
                 IOFS (bumpFD fd fs nr)) -/
theorem refillBuffer_with_read_spec (p : ffi_proj φ) (is rr wr isbuff : v)
    (bcontent bactive : List word8) :
    ∀ (fd : Nat) (fdv : v) (fs : IO_fs) (content : List char) (pos : Nat),
      is = Conv instreambuffered_con_stamp [fdv, rr, wr, isbuff] ∧
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_refillBuffer_with_read_v [is]
        (IOFS fs ⋆ₕ INSTREAM_BUFFERED_BL_FD bcontent bactive fd is)
        (POSTv fun wv => SEP_EXISTS fun nr : Nat => SEP_EXISTS fun h4 : word8 =>
          SEP_EXISTS fun rest : List word8 =>
            &ₕ (NUM nr wv ∧
              LENGTH bcontent =
                LENGTH ((n2w 0 : word8) :: n2w (nr / 256) :: n2w nr :: h4 :: rest) ∧
              (nr = 0 ↔ eof fd fs = some True) ∧
              (nr = 0 ↔ ¬ (pos < STRLEN content)) ∧
              nr = LENGTH (explode_fromI nr content pos) ∧
              nr ≤ STRLEN content - pos) ⋆ₕ
            INSTREAM_BUFFERED_BL_FD
              ((n2w 0 : word8) :: n2w (nr / 256) :: n2w nr :: h4 :: rest)
              (explode_fromI nr content pos) fd is ⋆ₕ
            IOFS (bumpFD fd fs nr)) := by
  rintro fd fdv fs cs pos ⟨he,hc⟩ hm
  apply appCases
  rintro t ⟨i,j,d,io,u,r,y,w,b,f,h⟩
  have wf := ((pureR _ _ _).mp io).2
  obtain ⟨⟨eq,st,inv⟩,z⟩ := unpackCells.mp h
  rw [he] at eq
  cases eq
  obtain ⟨⟨a,rfl,ha⟩,hb⟩ := st
  subst is
  have lo := inv.1
  have hi := inv.2.1
  rcases bcontent with _|⟨h1,_|⟨h2,_|⟨h3,_|⟨h4,rest⟩⟩⟩⟩ <;> try simp [LENGTH] at lo
  let xs := h1::h2::h3::h4::rest
  have len : xs.length = rest.length + 4 := rfl
  change xs.length < 256^2 at hi
  have lower : 1028 ≤ xs.length := by simpa [xs] using lo
  let data (n : Nat) := (n2w 0 : word8)::n2w (n/256)::n2w n::h4::
    (MAP (n2w ∘ ORD) (TAKE n (DROP pos cs)) ++ DROP n rest)
  let result (v : semanticPrimitives.v) : hprop := fun s => ∃ n, NUM n v ∧
    n ≤ rest.length ∧ n ≤ cs.length - pos ∧ (n = 0 ↔ eof fd fs = some True) ∧
    (IOFS (bumpFD fd fs n) ⋆ₕ cells rr wr isbuff r w (data n)) s
  refine ⟨_,⟨i,j,d,io,z⟩,refillStep p (IOFS fs) a rr wr isbuff r w xs (by omega) (R := result) ?_ ?_⟩
  · have g := read_into_spec p h1 h2 h3 h4 rest fs fd a (xs.length-4)
      (ml_translator.NUM_v (xs.length-4)) isbuff wf ⟨ha,hb⟩ rfl (by omega)
      (by unfold MAX; split <;> simp only [LENGTH] <;> omega)
    apply cfApp.app_wgframe _ _ _ _ _ (IOFS_iobuff ⋆ₕ
      (REF rr (ml_translator.NUM_v r) ⋆ₕ REF wr (ml_translator.NUM_v w))) _ _ g
    · rw [refillFrame _ _ _ _ _ _ _ wf]
      exact fun _ h => h
    rintro x s ⟨l,q,sp,g,k⟩
    cases x with
    | Val v =>
      obtain ⟨n,m⟩ := g
      obtain ⟨hn,ct,pt,a1,b1,dd,c1,b2⟩ := (pureL _ _ _).mp m
      obtain ⟨⟨hct,_,⟨mn,sz⟩,nz⟩,a2⟩ := (pureL _ _ _).mp c1
      rw [hc] at hct
      cases hct
      have mx : n ≤ xs.length-4 := by unfold MIN at mn; split at mn <;> omega
      refine addGC _ s ?_
      refine ⟨n,hn,by omega,sz,by simpa [show xs.length-4 ≠ 0 by omega] using nz,?_⟩
      rw [refillFrame _ _ _ _ _ _ _ (wfFS_bumpFD fs fd n wf)]
      exact ⟨l,q,sp,⟨b1,a1,swapSplit dd,b2,a2⟩,k⟩
    | Exn e =>
      obtain ⟨_,_,_,m,_⟩ := g
      obtain ⟨_,ex⟩ := (pureL _ _ _).mp m
      simp [hc,hm] at ex
      exact ex.2.elim
    | _ => exact False.elim g.2
  · rintro v t ⟨n,hn,mx,sz,nz,u⟩
    refine ⟨n,IOFS (bumpFD fd fs n),data n,hn,u,?_⟩
    rintro s ⟨i,j,d,io,z⟩
    have lenD : (data n).length = xs.length := by
      simp [data,TAKE,DROP,MAP,len,List.length_take,Nat.min_eq_left sz]
      omega
    have slice : explode_fromI n cs pos = MAP (n2w ∘ ORD) (TAKE n (DROP pos cs)) := by
      simp [explode_fromI,take_fromI,MAP,TAKE,DROP,List.map_take,List.map_drop]
    have size : LENGTH (explode_fromI n cs pos) = n := (LENGTH_explode_fromI ..).1 sz
    have inv' : instream_buffered_inv 4 (4+n) (data n) (explode_fromI n cs pos) := by
      apply (instream_buffered_inv_alt ..).mpr
      refine ⟨[n2w 0,n2w (n/256),n2w n,h4],DROP n rest,by rw [slice]; rfl,
        by rw [LENGTH,lenD]; exact lower,by rw [LENGTH,lenD]; exact hi,by simp [LENGTH],?_,rfl⟩
      simp only [LENGTH,List.length_append,List.length_cons,List.length_nil] at size ⊢
      omega
    refine ⟨n,h4,_,j,i,swapSplit d,(pureL _ _ _).mpr
      ⟨⟨rfl,lenD.symm,nz,?_,size.symm,sz⟩,rr,4,wr,4+n,isbuff,inVal a,unpackCells.mpr
        ⟨⟨rfl,⟨⟨a,rfl,ha⟩,hb⟩,inv'⟩,z⟩⟩,io⟩
    rw [nz,get_fd_content_eof fs fd cs pos hc]
    simp [STRLEN]

/- HOL4: app (p:'ffi ffi_proj) TextIO_input1_aux_v [is]
  (INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
  (POSTv chv. SEP_EXISTS cs.
    case bactive of
      [] =>
        &(OPTION_TYPE CHAR NONE chv) *
        INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
      |(c::cs) =>
        &OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv *
        INSTREAM_BUFFERED_BL_FD_RW bcontent cs fd (r + 1) w is) -/
theorem input1_aux_spec {α : Type} [Nonempty α] (p : ffi_proj φ) (is : v)
    (bcontent bactive : List word8) (fd r w : Nat) :
    app p TextIO_input1_aux_v [is] (INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
      (POSTv fun chv => SEP_EXISTS fun _cs : α =>
        match bactive with
        | [] =>
          &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
          INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
        | c :: cs =>
          &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
          INSTREAM_BUFFERED_BL_FD_RW bcontent cs fd (r + 1) w is) := by
  apply appCases
  rintro t ⟨rr,wr,b,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  have ⟨lo,hi,hw,hr,rb,wb,le,len,lt,eq⟩ := inv
  refine ⟨_,z,valueWeaken (byte_input1 p f rr wr b r w bcontent le wb) ?_⟩
  intro y u hu
  refine ⟨Classical.choice (inferInstance : Nonempty α),?_⟩
  cases bactive with
  | nil =>
    change 0 = w - r at len
    rw [if_pos (show w = r by omega)] at hu
    exact (pureL _ _ _).mpr ⟨hu.1,rr,wr,b,f,unpackCells.mpr ⟨⟨rfl,st,inv⟩,hu.2⟩⟩
  | cons c cs =>
    change cs.length + 1 = w - r at len
    rw [if_neg (show w ≠ r by omega)] at hu
    have hd (l : List word8) (i : Nat) (h : i < l.length) :
        l.drop i = EL i l :: l.drop (i+1) := by
      induction i generalizing l with
      | zero => cases l <;> simp [EL,HD] at h ⊢
      | succ j ih =>
        cases l with
        | nil => simp at h
        | cons x t => simpa [EL,TL] using ih t (by simpa using h)
    have head := eq
    rw [← len,TAKE,DROP,hd bcontent r (Nat.lt_of_lt_of_le (by omega) wb),List.take_succ_cons] at head
    have ec := (List.cons.inj head).1
    have inv' : instream_buffered_inv (r+1) w bcontent cs := by
      change cs.length+1 < LENGTH bcontent at lt
      refine ⟨lo,hi,hw,by omega,by omega,wb,by omega,show cs.length = _ by omega,by change cs.length < _; omega,?_⟩
      rw [show w-(r+1) = cs.length by omega]
      exact (List.cons.inj head).2
    exact (pureL _ _ _).mpr ⟨by rw [ec]; exact hu.1,rr,wr,b,f,unpackCells.mpr ⟨⟨rfl,st,inv'⟩,hu.2⟩⟩

/- HOL4: app (p:'ffi ffi_proj) TextIO_peekChar_aux_v [is]
  (INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
  (POSTv chv. SEP_EXISTS cs.
    case bactive of
      [] =>
        &(OPTION_TYPE CHAR NONE chv) *
        INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
      |(c::cs) =>
        &OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv *
        INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is) -/
theorem peekChar_aux_spec {α : Type} [Nonempty α] (p : ffi_proj φ) (is : v)
    (bcontent bactive : List word8) (fd r w : Nat) :
    app p TextIO_peekChar_aux_v [is] (INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
      (POSTv fun chv => SEP_EXISTS fun _cs : α =>
        match bactive with
        | [] =>
          &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
          INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
        | c :: _ =>
          &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
          INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is) := by
  apply appCases
  rintro t ⟨rr,wr,b,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  have ⟨lo,hi,hw,hr,rb,wb,le,len,lt,eq⟩ := inv
  refine ⟨_,z,valueWeaken (byte_peekChar p f rr wr b r w bcontent le wb) ?_⟩
  intro y u hu
  refine ⟨Classical.choice (inferInstance : Nonempty α),?_⟩
  cases bactive with
  | nil =>
    change 0 = w - r at len
    rw [if_pos (show w = r by omega)] at hu
    exact (pureL _ _ _).mpr ⟨hu.1,rr,wr,b,f,unpackCells.mpr ⟨⟨rfl,st,inv⟩,hu.2⟩⟩
  | cons c cs =>
    change cs.length + 1 = w - r at len
    rw [if_neg (show w ≠ r by omega)] at hu
    have hd (l : List word8) (i : Nat) (h : i < l.length) :
        l.drop i = EL i l :: l.drop (i+1) := by
      induction i generalizing l with
      | zero => cases l <;> simp [EL,HD] at h ⊢
      | succ j ih =>
        cases l with
        | nil => simp at h
        | cons x t => simpa [EL,TL] using ih t (by simpa using h)
    have head := eq
    rw [← len,TAKE,DROP,hd bcontent r (Nat.lt_of_lt_of_le (by omega) wb),List.take_succ_cons] at head
    have ec := (List.cons.inj head).1
    exact (pureL _ _ _).mpr ⟨by rw [ec]; exact hu.1,rr,wr,b,f,unpackCells.mpr ⟨⟨rfl,st,inv⟩,hu.2⟩⟩

/- HOL4: !xs k n. DROP k (TAKE n xs) = TAKE (n - k) (DROP k xs) -/
theorem DROP_TAKE {α : Type} :
    ∀ (xs : List α) (k n : Nat), DROP k (TAKE n xs) = TAKE (n - k) (DROP k xs) := by
  intros
  exact List.drop_take

/- HOL4: !n pos xs y ys.
    TAKE n (DROP pos xs) = y::ys ==>
    TAKE (n-1) (DROP (pos+1) xs) = ys -/
theorem TAKE_DROP_EQ_CONS_IMP {α : Type} :
    ∀ (n pos : Nat) (xs : List α) (y : α) (ys : List α),
      TAKE n (DROP pos xs) = y :: ys → TAKE (n - 1) (DROP (pos + 1) xs) = ys := by
  intro n pos xs y ys h
  simpa [TAKE,DROP,List.drop_take,List.drop_drop] using congrArg (List.drop 1) h

/- HOL4: !fd fdv fs content pos bactive.
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_input1_v [is]
     (IOFS fs * INSTREAM_BUFFERED_FD bactive fd is)
     (POSTv chv.
       case bactive of
       | (c::cs) => &(OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv) *
                    IOFS fs * INSTREAM_BUFFERED_FD cs fd is
       | [] =>
           if LENGTH content <= pos then
             &(OPTION_TYPE CHAR NONE chv) *
             IOFS (bumpFD fd fs 0) * INSTREAM_BUFFERED_FD [] fd is
           else
             SEP_EXISTS leftover.
               &(OPTION_TYPE CHAR (SOME (EL pos content)) chv) *
               IOFS (bumpFD fd fs (LENGTH leftover + 1)) *
               INSTREAM_BUFFERED_FD leftover fd is *
               &(leftover = explode_fromI (LENGTH leftover) content (pos + 1) /\
                (pos + LENGTH leftover + 1 <= STRLEN content))) -/
theorem input1_IOFS_spec {α : Type} (p : ffi_proj φ) (is : v) :
    ∀ (fd : Nat) (_fdv : α) (fs : IO_fs) (content : List char) (pos : Nat) (bactive : List word8),
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_input1_v [is] (IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTv fun chv =>
          match bactive with
          | c :: cs => &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
              IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD cs fd is
          | [] =>
            if LENGTH content ≤ pos then
              &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
              IOFS (bumpFD fd fs 0) ⋆ₕ INSTREAM_BUFFERED_FD [] fd is
            else
              SEP_EXISTS fun leftover : List word8 =>
                &ₕ (OPTION_TYPE CHAR (some (EL pos content)) chv) ⋆ₕ
                IOFS (bumpFD fd fs (LENGTH leftover + 1)) ⋆ₕ
                INSTREAM_BUFFERED_FD leftover fd is ⋆ₕ
                &ₕ (leftover = explode_fromI (LENGTH leftover) content (pos + 1) ∧
                  pos + LENGTH leftover + 1 ≤ STRLEN content)) := by
  intro fd _ fs cs pos ys hc hm
  apply appCases
  rintro t ⟨i,j,d,io,rr,r,wr,w,b,xs,f,hb⟩
  obtain ⟨⟨eq,st,inv⟩,z⟩ := unpackCells.mp hb
  have ⟨_,_,_,_,_,_,le,len,_⟩ := inv
  refine ⟨_,⟨i,j,d,io,z⟩,step_input1 is f rr wr b r w xs (IOFS fs) eq ?_ ?_⟩
  · intro e
    have ey : ys = [] := List.length_eq_zero_iff.mp (by simpa [e] using len)
    subst ys
    refine ⟨_,_,?_,refillBuffer_with_read_spec p is rr wr b xs [] fd f fs cs pos ⟨eq,hc⟩ hm,?_⟩
    · rintro t ⟨i,j,d,io,z⟩
      exact ⟨i,j,d,io,rr,r,wr,w,b,f,unpackCells.mpr ⟨⟨eq,st,inv⟩,z⟩⟩
    intro x
    apply appCases
    rintro t ⟨nr,h4,rest,i,j,d,a,io⟩
    obtain ⟨⟨_,_,_,nz,sz,bd⟩,u,v,y,w',buff,f',buf⟩ := (pureL _ _ _).mp a
    let data : List word8 := n2w 0 :: n2w (nr / 256) :: n2w nr :: h4 :: rest
    refine ⟨INSTREAM_BUFFERED_BL_FD_RW data (explode_fromI nr cs pos) fd v w' is ⋆ₕ
      IOFS (bumpFD fd fs nr),⟨i,j,d,⟨u,y,buff,f',buf⟩,io⟩,?_⟩
    cases nr with
    | zero =>
      have h : LENGTH cs ≤ pos := Nat.le_of_not_gt (nz.mp rfl)
      have empty : explode_fromI 0 cs pos = [] := by simp [explode_fromI,take_fromI,TAKE]
      rw [empty]
      apply frameChar (input1_aux_spec (α := Unit) p is data [] fd v w') (fs := bumpFD fd fs 0)
        (fun _ a => a)
      rintro y hy t ⟨a,b,d,io,z⟩
      simp only [if_pos h]
      exact ⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩
    | succ n =>
      have h : pos < cs.length := Nat.lt_of_not_ge (fun u =>
        Nat.succ_ne_zero _ (nz.mpr (Nat.not_lt.mpr u)))
      have hd := readHead n cs pos h
      rw [hd] at sz ⊢
      have tl : LENGTH (explode_fromI n cs (pos+1)) = n := Nat.succ.inj sz.symm
      apply frameChar (input1_aux_spec (α := Unit) p is data
        (n2w (ORD (EL pos cs)) :: explode_fromI n cs (pos+1)) fd v w') (fs := bumpFD fd fs (n+1))
        (fun _ a => a)
      rintro y hy t ⟨a,b,d,io,z⟩
      simp only [Function.comp_apply,byteChar] at hy
      simp only [if_neg (Nat.not_le.mpr h)]
      refine ⟨explode_fromI n cs (pos+1),?_⟩
      simp only [tl]
      refine (pureR _ _ _).mpr ⟨⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩,trivial,?_⟩
      simp only [STRLEN] at bd ⊢
      omega
  · intro ne
    cases ys with
    | nil =>
      simp only [LENGTH,List.length_nil] at len
      omega
    | cons c tail =>
      apply frameChar (input1_aux_spec (α := Unit) p is xs (c::tail) fd r w) (fs := fs)
      · rintro t ⟨i,j,d,io,z⟩
        exact ⟨j,i,swapSplit d,⟨rr,wr,b,f,unpackCells.mpr ⟨⟨eq,st,inv⟩,z⟩⟩,io⟩
      · rintro y hy t ⟨a,b,d,io,z⟩
        exact ⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩

/- HOL4: !fd fdv fs content pos bactive.
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_peekChar_v [is]
     (IOFS fs * INSTREAM_BUFFERED_FD bactive fd is)
     (POSTv chv.
       case bactive of
       | (c::cs) => &(OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv) *
                    IOFS fs * INSTREAM_BUFFERED_FD bactive fd is
       | [] =>
           if LENGTH content <= pos then
             &(OPTION_TYPE CHAR NONE chv) *
             IOFS (bumpFD fd fs 0) * INSTREAM_BUFFERED_FD bactive fd is
           else
             SEP_EXISTS leftover.
               &(OPTION_TYPE CHAR (SOME (EL pos content)) chv) *
               IOFS (bumpFD fd fs (LENGTH leftover)) *
               INSTREAM_BUFFERED_FD leftover fd is *
               &(leftover = explode_fromI (LENGTH leftover) content pos /\
                (pos + LENGTH leftover <= STRLEN content))) -/
theorem peekChar_IOFS_spec {α : Type} (p : ffi_proj φ) (is : v) :
    ∀ (fd : Nat) (_fdv : α) (fs : IO_fs) (content : List char) (pos : Nat) (bactive : List word8),
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_peekChar_v [is] (IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTv fun chv =>
          match bactive with
          | c :: _ => &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
              IOFS fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is
          | [] =>
            if LENGTH content ≤ pos then
              &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
              IOFS (bumpFD fd fs 0) ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is
            else
              SEP_EXISTS fun leftover : List word8 =>
                &ₕ (OPTION_TYPE CHAR (some (EL pos content)) chv) ⋆ₕ
                IOFS (bumpFD fd fs (LENGTH leftover)) ⋆ₕ
                INSTREAM_BUFFERED_FD leftover fd is ⋆ₕ
                &ₕ (leftover = explode_fromI (LENGTH leftover) content pos ∧
                  pos + LENGTH leftover ≤ STRLEN content)) := by
  intro fd _ fs cs pos ys hc hm
  apply appCases
  rintro t ⟨i,j,d,io,rr,r,wr,w,b,xs,f,hb⟩
  obtain ⟨⟨eq,st,inv⟩,z⟩ := unpackCells.mp hb
  have ⟨_,_,_,_,_,_,le,len,_⟩ := inv
  refine ⟨_,⟨i,j,d,io,z⟩,step_peekChar is f rr wr b r w xs (IOFS fs) eq ?_ ?_⟩
  · intro e
    have ey : ys = [] := List.length_eq_zero_iff.mp (by simpa [e] using len)
    subst ys
    refine ⟨_,_,?_,refillBuffer_with_read_spec p is rr wr b xs [] fd f fs cs pos ⟨eq,hc⟩ hm,?_⟩
    · rintro t ⟨i,j,d,io,z⟩
      exact ⟨i,j,d,io,rr,r,wr,w,b,f,unpackCells.mpr ⟨⟨eq,st,inv⟩,z⟩⟩
    intro x
    apply appCases
    rintro t ⟨nr,h4,rest,i,j,d,a,io⟩
    obtain ⟨⟨_,_,_,nz,sz,bd⟩,u,v,y,w',buff,f',buf⟩ := (pureL _ _ _).mp a
    let data : List word8 := n2w 0 :: n2w (nr / 256) :: n2w nr :: h4 :: rest
    refine ⟨INSTREAM_BUFFERED_BL_FD_RW data (explode_fromI nr cs pos) fd v w' is ⋆ₕ
      IOFS (bumpFD fd fs nr),⟨i,j,d,⟨u,y,buff,f',buf⟩,io⟩,?_⟩
    cases nr with
    | zero =>
      have h : LENGTH cs ≤ pos := Nat.le_of_not_gt (nz.mp rfl)
      have empty : explode_fromI 0 cs pos = [] := by simp [explode_fromI,take_fromI,TAKE]
      rw [empty]
      apply frameChar (peekChar_aux_spec (α := Unit) p is data [] fd v w') (fs := bumpFD fd fs 0)
        (fun _ a => a)
      rintro y hy t ⟨a,b,d,io,z⟩
      simp only [if_pos h]
      exact ⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩
    | succ n =>
      have h : pos < cs.length := Nat.lt_of_not_ge (fun u =>
        Nat.succ_ne_zero _ (nz.mpr (Nat.not_lt.mpr u)))
      have hd := readHead n cs pos h
      rw [hd] at sz ⊢
      have tl : LENGTH (explode_fromI n cs (pos+1)) = n := Nat.succ.inj sz.symm
      apply frameChar (peekChar_aux_spec (α := Unit) p is data
        (n2w (ORD (EL pos cs)) :: explode_fromI n cs (pos+1)) fd v w') (fs := bumpFD fd fs (n+1))
        (fun _ a => a)
      rintro y hy t ⟨a,b,d,io,z⟩
      simp only [Function.comp_apply,byteChar] at hy
      simp only [if_neg (Nat.not_le.mpr h)]
      refine ⟨explode_fromI (n+1) cs pos,?_⟩
      rw [hd]
      simp only [LENGTH,List.length_cons] at tl ⊢
      rw [tl]
      refine (pureR _ _ _).mpr ⟨⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩,hd.symm,?_⟩
      simp only [STRLEN] at bd ⊢
      omega
  · intro ne
    cases ys with
    | nil =>
      simp only [LENGTH,List.length_nil] at len
      omega
    | cons c tail =>
      apply frameChar (peekChar_aux_spec (α := Unit) p is xs (c::tail) fd r w) (fs := fs)
      · rintro t ⟨i,j,d,io,z⟩
        exact ⟨j,i,swapSplit d,⟨rr,wr,b,f,unpackCells.mpr ⟨⟨eq,st,inv⟩,z⟩⟩,io⟩
      · rintro y hy t ⟨a,b,d,io,z⟩
        exact ⟨a,b,d,(pureL _ _ _).mpr ⟨hy,io⟩,z⟩

/- HOL4: !fd fdv fs content pos bactive.
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_input1_v [is]
     (STDIO fs * INSTREAM_BUFFERED_FD bactive fd is)
     (POSTv chv.
       case bactive of
       | (c:word8::cs) => &(OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv) *
                    STDIO fs * INSTREAM_BUFFERED_FD cs fd is
       | [] =>
           if LENGTH content <= pos then
             &(OPTION_TYPE CHAR NONE chv) *
             STDIO (bumpFD fd fs 0) * INSTREAM_BUFFERED_FD [] fd is
           else
             SEP_EXISTS leftover.
               &(OPTION_TYPE CHAR (SOME (EL pos content)) chv) *
               STDIO (bumpFD fd fs (LENGTH leftover + 1)) *
               INSTREAM_BUFFERED_FD leftover fd is *
               &(leftover = explode_fromI (LENGTH leftover) content (pos + 1) /\
                pos + LENGTH leftover + 1 <= STRLEN content)) -/
theorem input1_spec {α : Type} (p : ffi_proj φ) (is : v) :
    ∀ (fd : Nat) (_fdv : α) (fs : IO_fs) (content : List char) (pos : Nat) (bactive : List word8),
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_input1_v [is] (STDIO fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTv fun chv =>
          match bactive with
          | c :: cs => &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
              STDIO fs ⋆ₕ INSTREAM_BUFFERED_FD cs fd is
          | [] =>
            if LENGTH content ≤ pos then
              &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
              STDIO (bumpFD fd fs 0) ⋆ₕ INSTREAM_BUFFERED_FD [] fd is
            else
              SEP_EXISTS fun leftover : List word8 =>
                &ₕ (OPTION_TYPE CHAR (some (EL pos content)) chv) ⋆ₕ
                STDIO (bumpFD fd fs (LENGTH leftover + 1)) ⋆ₕ
                INSTREAM_BUFFERED_FD leftover fd is ⋆ₕ
                &ₕ (leftover = explode_fromI (LENGTH leftover) content (pos + 1) ∧
                  pos + LENGTH leftover + 1 ≤ STRLEN content)) := by
  intro fd v fs content pos b h m
  apply useStdFrame
  intro ll g
  apply valueWeaken (input1_IOFS_spec p is fd v {fs with numchars := ll} content pos b h m)
  intro ch t u
  cases b with
  | cons x xs =>
    obtain ⟨i,j,e,a,r⟩ := u
    obtain ⟨d,f⟩ := (pureL _ _ _).mp a
    exact ⟨i,j,e,(pureL _ _ _).mpr ⟨d,packStd g f⟩,r⟩
  | nil =>
    simp only at u ⊢
    split at u <;> rename_i b
    · rw [if_pos b]
      obtain ⟨i,j,e,a,r⟩ := u
      obtain ⟨d,f⟩ := (pureL _ _ _).mp a
      exact ⟨i,j,e,(pureL _ _ _).mpr ⟨d,packBump g m f⟩,r⟩
    · rw [if_neg b]
      obtain ⟨l,z⟩ := u
      obtain ⟨⟨i,j,e,a,r⟩,k⟩ := (pureR _ _ _).mp z
      obtain ⟨d,f⟩ := (pureL _ _ _).mp a
      exact ⟨l,(pureR _ _ _).mpr ⟨⟨i,j,e,(pureL _ _ _).mpr ⟨d,packBump g m f⟩,r⟩,k⟩⟩

/- HOL4: !fd fdv fs content pos bactive.
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_peekChar_v [is]
     (STDIO fs * INSTREAM_BUFFERED_FD bactive fd is)
     (POSTv chv.
       case bactive of
       | (c:word8::cs) => &(OPTION_TYPE CHAR (SOME ((CHR o w2n) c)) chv) *
                          STDIO fs * INSTREAM_BUFFERED_FD bactive fd is
       | [] =>
           if LENGTH content <= pos then
             &(OPTION_TYPE CHAR NONE chv) *
             STDIO (bumpFD fd fs 0) * INSTREAM_BUFFERED_FD [] fd is
           else
             SEP_EXISTS leftover.
               &(OPTION_TYPE CHAR (SOME (EL pos content)) chv) *
               STDIO (bumpFD fd fs (LENGTH leftover)) *
               INSTREAM_BUFFERED_FD leftover fd is *
               &(leftover = explode_fromI (LENGTH leftover) content pos /\
                pos + LENGTH leftover <= STRLEN content)) -/
theorem peekChar_spec {α : Type} (p : ffi_proj φ) (is : v) :
    ∀ (fd : Nat) (_fdv : α) (fs : IO_fs) (content : List char) (pos : Nat) (bactive : List word8),
      get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_peekChar_v [is] (STDIO fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTv fun chv =>
          match bactive with
          | c :: _ => &ₕ (OPTION_TYPE CHAR (some ((CHR ∘ w2n) c)) chv) ⋆ₕ
              STDIO fs ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is
          | [] =>
            if LENGTH content ≤ pos then
              &ₕ (OPTION_TYPE CHAR none chv) ⋆ₕ
              STDIO (bumpFD fd fs 0) ⋆ₕ INSTREAM_BUFFERED_FD [] fd is
            else
              SEP_EXISTS fun leftover : List word8 =>
                &ₕ (OPTION_TYPE CHAR (some (EL pos content)) chv) ⋆ₕ
                STDIO (bumpFD fd fs (LENGTH leftover)) ⋆ₕ
                INSTREAM_BUFFERED_FD leftover fd is ⋆ₕ
                &ₕ (leftover = explode_fromI (LENGTH leftover) content pos ∧
                  pos + LENGTH leftover ≤ STRLEN content)) := by
  intro fd v fs content pos b h m
  apply useStdFrame
  intro ll g
  apply valueWeaken (peekChar_IOFS_spec p is fd v {fs with numchars := ll} content pos b h m)
  intro ch t u
  cases b with
  | cons x xs =>
    obtain ⟨i,j,e,a,r⟩ := u
    obtain ⟨d,f⟩ := (pureL _ _ _).mp a
    exact ⟨i,j,e,(pureL _ _ _).mpr ⟨d,packStd g f⟩,r⟩
  | nil =>
    simp only at u ⊢
    split at u <;> rename_i b
    · rw [if_pos b]
      obtain ⟨i,j,e,a,r⟩ := u
      obtain ⟨d,f⟩ := (pureL _ _ _).mp a
      exact ⟨i,j,e,(pureL _ _ _).mpr ⟨d,packBump g m f⟩,r⟩
    · rw [if_neg b]
      obtain ⟨l,z⟩ := u
      obtain ⟨⟨i,j,e,a,r⟩,k⟩ := (pureR _ _ _).mp z
      obtain ⟨d,f⟩ := (pureL _ _ _).mp a
      exact ⟨l,(pureR _ _ _).mpr ⟨⟨i,j,e,(pureL _ _ _).mpr ⟨d,packBump g m f⟩,r⟩,k⟩⟩

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        dropUntil P l = dropUntil P (DROP x l) -/
theorem dropUntil_drop_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) → dropUntil P l = dropUntil P (DROP x l) := by
  intro P l x h
  have a := (before P (TAKE x l) (DROP x l) ((noHit _ _).mp h)).2.2
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  exact a

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        dropUntilIncl P l = dropUntilIncl P (DROP x l) -/
theorem dropUntilIncl_drop_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) → dropUntilIncl P l = dropUntilIncl P (DROP x l) := by
  intro P l x h
  unfold dropUntilIncl
  rw [dropUntil_drop_drop P l x h]

/- HOL4: !P  l x.
      ($~ o P) h ==>
        LENGTH (takeUntil P (h::t)) = SUC (LENGTH (takeUntil P t)) -/
theorem takeUntil_length_cons {α β γ : Type} (h : α) (t : List α) :
    ∀ (P : α → Prop) (_l : β) (_x : γ),
      (Not ∘ P) h → LENGTH (takeUntil P (h :: t)) = LENGTH (takeUntil P t) + 1 := by
  intro P _ _ e
  change ¬ P h at e
  simp [takeUntil, e, LENGTH]

/- HOL4: !P  l x.
      ($~ o P) h ==>
        LENGTH (takeUntilIncl P (h::t)) = SUC (LENGTH (takeUntilIncl P t)) -/
theorem takeUntilIncl_length_cons {α β γ : Type} (h : α) (t : List α) :
    ∀ (P : α → Prop) (_l : β) (_x : γ),
      (Not ∘ P) h → LENGTH (takeUntilIncl P (h :: t)) = LENGTH (takeUntilIncl P t) + 1 := by
  intro P _ _ e
  change ¬ P h at e
  simp [takeUntilIncl, e, LENGTH]

/- HOL4: !P  l x.
      ($~ o P) h ==>
        takeUntil P (h::t) = h :: takeUntil P t -/
theorem takeUntil_cons {α β γ : Type} (h : α) (t : List α) :
    ∀ (P : α → Prop) (_l : β) (_x : γ),
      (Not ∘ P) h → takeUntil P (h :: t) = h :: takeUntil P t := by
  intro P _ _ e
  change ¬ P h at e
  simp [takeUntil, e, LENGTH]

/- HOL4: !P  l x.
      ($~ o P) h ==>
        takeUntilIncl P (h::t) = h :: takeUntilIncl P t -/
theorem takeUntilIncl_cons {α β γ : Type} (h : α) (t : List α) :
    ∀ (P : α → Prop) (_l : β) (_x : γ),
      (Not ∘ P) h → takeUntilIncl P (h :: t) = h :: takeUntilIncl P t := by
  intro P _ _ e
  change ¬ P h at e
  simp [takeUntilIncl, e, LENGTH]

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        LENGTH (takeUntil P l) = LENGTH (TAKE x l) + LENGTH (takeUntil P (DROP x l)) -/
theorem takeUntil_length_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) →
      LENGTH (takeUntil P l) = LENGTH (TAKE x l) + LENGTH (takeUntil P (DROP x l)) := by
  intro P l x h
  have a := (before P (TAKE x l) (DROP x l) ((noHit _ _).mp h)).1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  rw [a]; exact List.length_append

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        LENGTH (takeUntilIncl P l) = LENGTH (TAKE x l) + LENGTH (takeUntilIncl P (DROP x l)) -/
theorem takeUntilIncl_length_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) →
      LENGTH (takeUntilIncl P l) =
        LENGTH (TAKE x l) + LENGTH (takeUntilIncl P (DROP x l)) := by
  intro P l x h
  have a := (before P (TAKE x l) (DROP x l) ((noHit _ _).mp h)).2.1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  rw [a]; exact List.length_append

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        takeUntil P l = TAKE x l ++ takeUntil P (DROP x l) -/
theorem takeUntil_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) →
      takeUntil P l = TAKE x l ++ takeUntil P (DROP x l) := by
  intro P l x h
  have a := (before P (TAKE x l) (DROP x l) ((noHit _ _).mp h)).1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  exact a

/- HOL4: !P  l x.
      EVERY ($~ o P) (TAKE x l) ==>
        takeUntilIncl P l = TAKE x l ++ takeUntilIncl P (DROP x l) -/
theorem takeUntilIncl_drop {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EVERY (Not ∘ P) (TAKE x l) →
      takeUntilIncl P l = TAKE x l ++ takeUntilIncl P (DROP x l) := by
  intro P l x h
  have a := (before P (TAKE x l) (DROP x l) ((noHit _ _).mp h)).2.1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  exact a

/- HOL4: !P  l x.
      EXISTS P (TAKE x l) ==>
        takeUntil P l = takeUntil P (TAKE x l) -/
theorem takeUntil_exists_in_prefix {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EXISTS P (TAKE x l) → takeUntil P l = takeUntil P (TAKE x l) := by
  intro P l x h
  have a := (afterHit P (TAKE x l) (DROP x l) h).1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  exact a

/- HOL4: !P  l x.
      EXISTS P (TAKE x l) ==>
        takeUntilIncl P l = takeUntilIncl P (TAKE x l) -/
theorem takeUntilIncl_exists_in_prefix {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      EXISTS P (TAKE x l) → takeUntilIncl P l = takeUntilIncl P (TAKE x l) := by
  intro P l x h
  have a := (afterHit P (TAKE x l) (DROP x l) h).2.1
  rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
  exact a

/- HOL4: !P l x.
      dropUntil P (TAKE x l) ≼ dropUntil P l -/
theorem dropUntil_take_isPrefix {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      isPREFIX (dropUntil P (TAKE x l)) (dropUntil P l) := by
  intro P l x
  rw [pref]
  by_cases e : EXISTS P (TAKE x l)
  · have a := (afterHit P (TAKE x l) (DROP x l) e).2.2.1
    rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
    exact ⟨_, a⟩
  · have a := (before P (TAKE x l) [] e).2.2
    simp [dropUntil] at a
    simp [a]

/- HOL4: !P l x.
      dropUntilIncl P (TAKE x l) ≼ dropUntilIncl P l -/
theorem dropUntilIncl_take_isPrefix {α : Type} :
    ∀ (P : α → Prop) (l : List α) (x : Nat),
      isPREFIX (dropUntilIncl P (TAKE x l)) (dropUntilIncl P l) := by
  intro P l x
  rw [pref]
  by_cases e : EXISTS P (TAKE x l)
  · have a := (afterHit P (TAKE x l) (DROP x l) e).2.2.2
    rw [show TAKE x l ++ DROP x l = l from List.take_append_drop _ _] at a
    exact ⟨_, a⟩
  · have a := (before P (TAKE x l) [] e).2.2
    simp [dropUntil] at a
    simp [dropUntilIncl, DROP, a]

/- HOL4: !P l x.
      EXISTS P l ==>
        0 < LENGTH (dropUntil P l) -/
theorem dropUntil_length_gt_0 {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → 0 < LENGTH (dropUntil P l) := by
  intro P l x h
  exact (splitSizes P l h).1

/- HOL4: !P l x.
      EXISTS P l ==>
        LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntil P l) -/
theorem LENGTH_dropUntil_takeUntil {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntil P l) := by
  intro P l _ _
  exact sizeParts P l

/- HOL4: !P l.
      EXISTS P l ==>
        SUC (LENGTH (takeUntil P l)) = LENGTH (takeUntilIncl P l) -/
theorem LENGTH_takeUntil_takeUntilIncl {α : Type} :
    ∀ (P : α → Prop) (l : List α),
      EXISTS P l → LENGTH (takeUntil P l) + 1 = LENGTH (takeUntilIncl P l) := by
  intro P l h
  exact (splitSizes P l h).2

/- HOL4: !P l x.
      EXISTS P l ==>
        LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l) - 1 -/
theorem LENGTH_dropUntil_takeUntilIncl {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l →
      LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l) - 1 := by
  intro P l x h
  have := sizeParts P l
  have := LENGTH_takeUntil_takeUntilIncl P l h
  omega

/- HOL4: !P l.
    LENGTH (dropUntil P l) <= LENGTH l -/
theorem LENGTH_dropUntil_leq {α : Type} :
    ∀ (P : α → Prop) (l : List α), LENGTH (dropUntil P l) ≤ LENGTH l := by
  intro P l
  have := sizeParts P l
  omega

/- HOL4: !P l.
      EXISTS P l <=>
        LENGTH (takeUntil P l) < LENGTH l -/
theorem LENGTH_takeUntil_exists {α : Type} :
    ∀ (P : α → Prop) (l : List α), EXISTS P l ↔ LENGTH (takeUntil P l) < LENGTH l := by
  intro P l
  have a := sizeParts P l
  constructor
  · intro h
    have := (splitSizes P l h).1
    omega
  · intro h
    apply Classical.byContradiction
    intro e
    have b := (before P l [] e).2.2
    simp [dropUntil] at b
    simp [b, LENGTH] at a h
    omega

/- HOL4: !P l.
      ~EXISTS P l <=>
        takeUntil P l = l -/
theorem takeUntil_not_exists {α : Type} :
    ∀ (P : α → Prop) (l : List α), ¬ EXISTS P l ↔ takeUntil P l = l := by
  intro P l
  constructor
  · intro h
    simpa [takeUntil] using (before P l [] h).1
  · intro h e
    have := (LENGTH_takeUntil_exists P l).mp e
    rw [h] at this
    omega

/- HOL4: !P l.
      EXISTS P l ==>
        1 <= LENGTH (takeUntilIncl P l) -/
theorem LENGTH_takeUntilIncl_exists_geq_1 {α : Type} :
    ∀ (P : α → Prop) (l : List α), EXISTS P l → 1 ≤ LENGTH (takeUntilIncl P l) := by
  intro P l h
  rw [← LENGTH_takeUntil_takeUntilIncl _ _ h]
  omega

/- HOL4: !P l.
      ~EXISTS P l ==>
         takeUntilIncl P l = l -/
theorem takeUntilIncl_not_exists {α : Type} :
    ∀ (P : α → Prop) (l : List α), ¬ EXISTS P l → takeUntilIncl P l = l := by
  intro P l h
  simpa [takeUntilIncl] using (before P l [] h).2.1

/- HOL4: !P l.
      ~EXISTS P l ==>
        dropUntilIncl P l = [] -/
theorem dropUntilIncl_not_exists {α : Type} :
    ∀ (P : α → Prop) (l : List α), ¬ EXISTS P l → dropUntilIncl P l = [] := by
  intro P l h
  have := (before P l [] h).2.2
  simp [dropUntil] at this
  simp [dropUntilIncl, this, DROP]

/- HOL4: !P l.
      (EXISTS P l ==>
        LENGTH (dropUntilIncl P l) < LENGTH l) /\
      (~(EXISTS P l) ==>
        LENGTH (dropUntilIncl P l) = 0) /\
      (LENGTH (dropUntilIncl P l) <= LENGTH l) -/
theorem LENGTH_dropUntilIncl {α : Type} :
    ∀ (P : α → Prop) (l : List α),
      (EXISTS P l → LENGTH (dropUntilIncl P l) < LENGTH l) ∧
      (¬ EXISTS P l → LENGTH (dropUntilIncl P l) = 0) ∧
      LENGTH (dropUntilIncl P l) ≤ LENGTH l := by
  intro P l
  have := sizeIncl P l
  exact ⟨fun h => by have := LENGTH_takeUntilIncl_exists_geq_1 P l h; omega,
    fun h => by rw [dropUntilIncl_not_exists _ _ h]; rfl, by omega⟩

/- HOL4: !t x y.
      y < LENGTH l ==>
        (HD (DROP y l)::TAKE x (DROP (y + 1) l)) = TAKE (x + 1) (DROP y l) -/
theorem take_drop_eq_hd_cons {α β : Type} [Nonempty α] (l : List α) :
    ∀ (_t : β) (x y : Nat),
      y < LENGTH l →
      HD (DROP y l) :: TAKE x (DROP (y + 1) l) = TAKE (x + 1) (DROP y l) := by
  intro _ x y h
  unfold TAKE DROP
  rw [← List.drop_drop]
  have : 0 < (l.drop y).length := by simp [LENGTH] at *; omega
  generalize l.drop y = t at *
  cases t <;> simp_all [HD]

/- HOL4: a <> b ==> (n2w:num->word8 o ORD) a <> (n2w:num->word8 o ORD) b -/
theorem chr_neq_ord_o_w8_neq (a b : char) :
    a ≠ b → ((n2w : Nat → word8) ∘ ORD) a ≠ ((n2w : Nat → word8) ∘ ORD) b := by
  intro h e
  apply h
  simpa only [Function.comp_apply,byteChar] using congrArg (fun w : word8 => CHR (w2n w)) e

/- HOL4: a = b ==> (n2w:num->word8 o ORD) a = (n2w:num->word8 o ORD) b -/
theorem chr_eq_ord_o_w8_eq (a b : char) :
    a = b → ((n2w : Nat → word8) ∘ ORD) a = ((n2w : Nat → word8) ∘ ORD) b := by
  rintro rfl
  rfl

/- HOL4: !P l x.
      EXISTS P l ==>
        0 < LENGTH (takeUntilIncl P l) -/
theorem takeUntilIncl_length_gt_0 {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → 0 < LENGTH (takeUntilIncl P l) := by
  intro P l _ h
  exact LENGTH_takeUntilIncl_exists_geq_1 _ _ h

/- HOL4: !P l.
        LENGTH (takeUntilIncl P l) <= LENGTH l -/
theorem takeUntilIncl_length_leq {α : Type} :
    ∀ (P : α → Prop) (l : List α), LENGTH (takeUntilIncl P l) ≤ LENGTH l := by
  intro P l
  have := sizeIncl P l
  omega

/- HOL4: !P l x.
      EXISTS P l ==>
        P (LAST (takeUntilIncl P l)) -/
theorem takeUntilIncl_exists_last {α β : Type} [Nonempty α] :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → P (LAST (takeUntilIncl P l)) := by
  intro P l _ h
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : P x
    · simpa [takeUntilIncl,e,LAST]
    · simp [EXISTS,e] at h
      have a := ih h
      have b := LENGTH_takeUntilIncl_exists_geq_1 P xs h
      rw [takeUntilIncl, if_neg e]
      generalize takeUntilIncl P xs = t at *
      cases t <;> simp_all [LAST,LENGTH]

/- HOL4: !P l.
      EXISTS ($= c) l ==>
        (isSuffix (toString c) (implode (takeUntilIncl ($= c) l)) <=>
          ($= c) (LAST (takeUntilIncl ($= c) l))) -/
theorem exists_chr_isSuffix {α : Type} (c : char) :
    ∀ (_P : α) (l : List char),
      EXISTS (c = ·) l →
      (isSuffix (chr_to_str c) (implode (takeUntilIncl (c = ·) l)) ↔
        c = LAST (takeUntilIncl (c = ·) l)) := by
  intro a l h
  apply suffixLast
  intro e
  have b := LENGTH_takeUntilIncl_exists_geq_1 _ _ h
  simp [e,LENGTH] at b

/- HOL4: !l.
      0 < LENGTH l /\
      ~(EXISTS ($= c) l) ==>
        ~(isSuffix (toString c) (implode l)) -/
theorem not_exists_chr_not_isSuffix (c : char) :
    ∀ l : List char,
      0 < LENGTH l ∧ ¬ EXISTS (c = ·) l → ¬ isSuffix (chr_to_str c) (implode l) := by
  rintro l ⟨a,h⟩
  have ne : l ≠ [] := by rintro rfl; contradiction
  rw [suffixLast _ _ ne]
  intro e
  apply h
  rw [← frontLast _ ne,hitsAppend]
  exact .inr (.inl e)

/- HOL4: !P l.
        isSuffix (toString (c: char)) (implode l) ==> 0 < STRLEN l -/
theorem isSuffix_char_strlen_gt_0 {α : Type} (c : char) :
    ∀ (_P : α) (l : List char),
      isSuffix (chr_to_str c) (implode l) → 0 < STRLEN l := by
  intro _ l h
  cases l with
  | nil => simp [isSuffix,chr_to_str,strlen,LENGTH] at h
  | cons => exact Nat.succ_pos _

/- HOL4: STRCAT l r = MAP (CHR o w2n:word8->num) (MAP (n2w o ORD) l ++ MAP (n2w o ORD) r) -/
theorem STRCAT_eq_MAP_n2w_o_ORD_append (l r : List char) :
    l ++ r =
    MAP (CHR ∘ (w2n : word8 → Nat)) (MAP (n2w ∘ ORD) l ++ MAP (n2w ∘ ORD) r) := by
  rw [← show MAP ((n2w : Nat → word8) ∘ ORD) (l ++ r) = _ from List.map_append]
  exact (MAP_MAP_n2w_ORD.2 _).symm

/- HOL4: !l.
        EL (STRLEN r - 1) r = EL (STRLEN r - 1 + STRLEN l) (STRCAT l r) -/
theorem EL_STRCAT (r : List char) :
    ∀ l : List char, EL (STRLEN r - 1) r = EL (STRLEN r - 1 + STRLEN l) (l ++ r) := by
  intro l
  exact (elAppend ..).symm

/- HOL4: !l r (c: char).
        0 < STRLEN r ==>
          (isSuffix (toString c) (implode r) <=> isSuffix (toString c) (implode (STRCAT l r))) -/
theorem isSuffix_char_implode_strcat :
    ∀ (l r : List char) (c : char),
      0 < STRLEN r →
      (isSuffix (chr_to_str c) (implode r) ↔ isSuffix (chr_to_str c) (implode (l ++ r))) := by
  intro l r c h
  have ne : r ≠ [] := by rintro rfl; contradiction
  rw [suffixLast _ _ ne,suffixLast _ _ (by simp [ne]),lastApp _ _ ne]

/- HOL4: !P l.
      EXISTS ($= ((n2w ∘ ORD) x)) l <=>
        EXISTS ($= x) (MAP (CHR o w2n) (l:word8 list)) -/
theorem exists_eq_o_map {α : Type} (x : char) :
    ∀ (_P : α) (l : List word8),
      EXISTS ((n2w ∘ ORD) x = ·) l ↔ EXISTS (x = ·) (MAP (CHR ∘ w2n) l) := by
  intro _ l
  induction l <;> simp_all [EXISTS,MAP,byteEq]

/- HOL4: !P l.
      EXISTS ($= ((n2w ∘ ORD) x)) (MAP (n2w:num->word8 o ORD) l) <=>
        EXISTS ($= x) (l:string) -/
theorem exists_eq_o_map2 {α : Type} (x : char) :
    ∀ (_P : α) (l : List char),
      EXISTS (((n2w : Nat → word8) ∘ ORD) x = ·) (MAP ((n2w : Nat → word8) ∘ ORD) l) ↔
      EXISTS (x = ·) l := by
  intro a l
  rw [exists_eq_o_map x a,MAP_MAP_n2w_ORD.2]

/- HOL4: !P l.
      takeUntilIncl ($= c) (MAP (CHR ∘ w2n) (l:word8 list)) =
        MAP (CHR o w2n:word8->num) (takeUntilIncl ($= ((n2w:num->word8 o ORD) c)) (l:word8 list)) -/
theorem map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8 {α : Type} (c : char) :
    ∀ (_P : α) (l : List word8),
      takeUntilIncl (c = ·) (MAP (CHR ∘ w2n) l) =
      MAP (CHR ∘ w2n) (takeUntilIncl (((n2w : Nat → word8) ∘ ORD) c = ·) l) := by
  intro _ l
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [MAP,List.map_cons,takeUntilIncl,Function.comp_apply,byteEq] at *
    split <;> simp_all

/- HOL4: !P l.
      takeUntilIncl ($= c) (l:string) =
        MAP (CHR o w2n:word8->num)
          (takeUntilIncl ($= ((n2w:num->word8 o ORD) c)) (MAP (n2w:num->word8 o ORD) l)) -/
theorem map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8_2 {α : Type} (c : char) :
    ∀ (_P : α) (l : List char),
      takeUntilIncl (c = ·) l =
      MAP (CHR ∘ (w2n : word8 → Nat))
        (takeUntilIncl (((n2w : Nat → word8) ∘ ORD) c = ·) (MAP ((n2w : Nat → word8) ∘ ORD) l)) := by
  intro a l
  simpa only [MAP_MAP_n2w_ORD.2] using map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8 c a (MAP (n2w ∘ ORD) l)

/- HOL4: !P l.
      dropUntilIncl ($= c) (MAP (CHR ∘ w2n) (l:word8 list)) =
        MAP (CHR o w2n:word8->num) (dropUntilIncl ($= ((n2w:num->word8 o ORD) c)) (l:word8 list)) -/
theorem map_w82c_dropUntilIncl_eq_dropUntilIncl_map_c2w8 {α : Type} (c : char) :
    ∀ (_P : α) (l : List word8),
      dropUntilIncl (c = ·) (MAP (CHR ∘ w2n) l) =
      MAP (CHR ∘ w2n) (dropUntilIncl (((n2w : Nat → word8) ∘ ORD) c = ·) l) := by
  intro _ l
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [MAP,List.map_cons,dropCons,Function.comp_apply,byteEq] at *
    split <;> simp_all

/- HOL4: !P l.
      dropUntilIncl ($= c) (l:string) =
        MAP (CHR o w2n:word8->num)
          (dropUntilIncl ($= ((n2w:num->word8 o ORD) c)) (MAP (n2w:num->word8 o ORD) l)) -/
theorem map_w82c_dropUntilIncl_eq_dropUntilIncl_map_c2w8_2 {α : Type} (c : char) :
    ∀ (_P : α) (l : List char),
      dropUntilIncl (c = ·) l =
      MAP (CHR ∘ (w2n : word8 → Nat))
        (dropUntilIncl (((n2w : Nat → word8) ∘ ORD) c = ·) (MAP ((n2w : Nat → word8) ∘ ORD) l)) := by
  intro a l
  simpa only [MAP_MAP_n2w_ORD.2] using map_w82c_dropUntilIncl_eq_dropUntilIncl_map_c2w8 c a (MAP (n2w ∘ ORD) l)

/- HOL4: !P l x.
      EXISTS P l ==>
        EXISTS P (takeUntilIncl P l) -/
theorem takeUntilIncl_exists {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → EXISTS P (takeUntilIncl P l) := by
  intro P l _ h
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : P x <;> simp_all [EXISTS, takeUntilIncl]

/- HOL4: !P l x.
      EXISTS P l ==>
        takeUntilIncl P (l ++ r) = takeUntilIncl P l -/
theorem takeUntilIncl_append_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → takeUntilIncl P (l ++ r) = takeUntilIncl P l := by
  intro P l _ h
  exact (afterHit P l r h).2.1

/- HOL4: !P l x.
      EXISTS P l ==>
        takeUntil P (l ++ r) = takeUntil P l -/
theorem takeUntil_append_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → takeUntil P (l ++ r) = takeUntil P l := by
  intro P l _ h
  exact (afterHit P l r h).1

/- HOL4: !P l x.
      ~(EXISTS P l)  ==>
        takeUntil P (l ++ r) = l ++ takeUntil P r -/
theorem takeUntil_append_not_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      ¬ EXISTS P l → takeUntil P (l ++ r) = l ++ takeUntil P r := by
  intro P l _ h
  exact (before P l r h).1

/- HOL4: !P l x.
      ~(EXISTS P l) ==>
        takeUntilIncl P (l ++ r) = l ++ takeUntilIncl P r -/
theorem takeUntilIncl_append_not_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      ¬ EXISTS P l → takeUntilIncl P (l ++ r) = l ++ takeUntilIncl P r := by
  intro P l _ h
  exact (before P l r h).2.1

/- HOL4: !P l x.
      EXISTS P l ==>
        dropUntilIncl P (l ++ r) = dropUntilIncl P l ++ r -/
theorem dropUntilIncl_append_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l → dropUntilIncl P (l ++ r) = dropUntilIncl P l ++ r := by
  intro P l _ h
  exact (afterHit P l r h).2.2.2

/- HOL4: !P l x.
      ~(EXISTS P l)  ==>
        dropUntilIncl P (l ++ r) = dropUntilIncl P r -/
theorem dropUntilIncl_append_not_exists_l {α β : Type} (r : List α) :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      ¬ EXISTS P l → dropUntilIncl P (l ++ r) = dropUntilIncl P r := by
  intro P l _ h
  unfold dropUntilIncl
  rw [(before P l r h).2.2]

/- HOL4: !P l x.
      EXISTS P l ==>
        SUC (LENGTH l) = LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l) -/
theorem LENGTH_dropUntil_takeUntilIncl2 {α β : Type} :
    ∀ (P : α → Prop) (l : List α) (_x : β),
      EXISTS P l →
      LENGTH l + 1 = LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l) := by
  intro P l _ h
  have := sizeParts P l
  have := (splitSizes P l h).2
  omega

/- HOL4: !P l.
    LENGTH l = LENGTH (dropUntilIncl P l) + LENGTH (takeUntilIncl P l) -/
theorem LENGTH_dropUntilIncl_takeUntilIncl {α : Type} :
    ∀ (P : α → Prop) (l : List α),
      LENGTH l = LENGTH (dropUntilIncl P l) + LENGTH (takeUntilIncl P l) := by
  exact sizeIncl

/- HOL4: !P ls.
      LENGTH (dropUntilIncl P ls) = LENGTH (dropUntil P ls) - 1 -/
theorem LENGTH_dropUntilIncl_dropUntil {α : Type} :
    ∀ (P : α → Prop) (ls : List α),
      LENGTH (dropUntilIncl P ls) = LENGTH (dropUntil P ls) - 1 := by
  intro P ls
  exact List.length_drop

/- HOL4: !P ls.
    SPLITP P ls = (takeUntil P ls, dropUntil P ls) -/
theorem SPLITP_takeUntil_dropUntil {α : Type} :
    ∀ (P : α → Prop) (ls : List α), SPLITP P ls = (takeUntil P ls, dropUntil P ls) := by
  intro P ls
  induction ls with
  | nil => rfl
  | cons x xs ih => by_cases e : P x <;> simp [SPLITP,takeUntil,dropUntil,e,ih]

/- HOL4: !P ls.
    (EXISTS P ls ==> 0 < LENGTH (dropUntil P ls)) /\
    (~EXISTS P ls ==> LENGTH (dropUntil P ls) = 0) /\
    LENGTH (dropUntil P ls) <= LENGTH ls -/
theorem LENGTH_dropUntil {α : Type} :
    ∀ (P : α → Prop) (ls : List α),
      (EXISTS P ls → 0 < LENGTH (dropUntil P ls)) ∧
      (¬ EXISTS P ls → LENGTH (dropUntil P ls) = 0) ∧
      LENGTH (dropUntil P ls) ≤ LENGTH ls := by
  intro P l
  exact ⟨fun h => (splitSizes P l h).1, fun h => by
    simpa [LENGTH,dropUntil] using (before P l [] h).2.2, LENGTH_dropUntil_leq _ _⟩

/- HOL4: !ls.
    LENGTH (takeUntilIncl ($= (10w:word8)) (MAP (n2w ∘ ORD) (DROP pos content))) =
      LENGTH (takeUntilIncl ($= #"\n") (DROP pos content)) -/
theorem LENGTH_takeUntilIncl_w8_takeUntilIncl_chr {α : Type} (pos : Nat) (content : List char) :
    ∀ _ls : α,
      LENGTH (takeUntilIncl ((n2w 10 : word8) = ·) (MAP (n2w ∘ ORD) (DROP pos content))) =
      LENGTH (takeUntilIncl (chr '\n' = ·) (DROP pos content)) := by
  intro a
  have e := congrArg List.length (map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8_2 (chr '\n') a (DROP pos content))
  rw [show ∀ l : List word8, List.length (MAP (CHR ∘ w2n) l) = l.length from fun _ => List.length_map _] at e
  exact e.symm

/- HOL4: !h t.
      h <> #"\n" ==>
        takeLine (STRING h t) = h :: takeLine t -/
theorem takeLine_hd_not_newline :
    ∀ (h : char) (t : List char), h ≠ chr '\n' → takeLine (h :: t) = h :: takeLine t := by
  intro h t e
  simp [takeLine, takeUntilIncl, Ne.symm e]

/- HOL4: !h t.
      h = #"\n" ==>
        takeLine (STRING h t) = STRING #"\n" "" -/
theorem takeLine_hd_newline :
    ∀ (h : char) (t : List char), h = chr '\n' → takeLine (h :: t) = [chr '\n'] := by
  rintro h t rfl
  simp [takeLine,takeUntilIncl]

/- HOL4: !t.
        FIELDS ($= #"\n") (STRING #"\n" t) = "":: FIELDS ($= #"\n") t -/
theorem FIELDS_hd_newline :
    ∀ t : List char,
      FIELDS (chr '\n' = ·) (chr '\n' :: t) = [] :: FIELDS (chr '\n' = ·) t := by
  intro t
  rw [FIELDS]
  simp [SPLITP,TL]

/- HOL4: !l.
        SPLITP ($= #"\n") l =
          (takeUntil ($= #"\n") l, DROP (LENGTH (takeUntil ($= #"\n") l)) l) -/
theorem SPLITP_takeUntil :
    ∀ l : List char,
      SPLITP (chr '\n' = ·) l =
      (takeUntil (chr '\n' = ·) l, DROP (LENGTH (takeUntil (chr '\n' = ·) l)) l) := by
  intro l
  rw [SPLITP_takeUntil_dropUntil,dropParts]

/- HOL4: !P l.
      LENGTH (takeUntil P l) <= LENGTH l -/
theorem LENGTH_takeUntil {α : Type} :
    ∀ (P : α → Prop) (l : List α), LENGTH (takeUntil P l) ≤ LENGTH l := by
  intro P l
  have := sizeParts P l
  omega

/- HOL4: !l.
      LENGTH (takeUntil ($= #"\n") l) < LENGTH l ==>
      FIELDS ($= #"\n") l =
          takeUntil ($= #"\n") l ::
            FIELDS ($= #"\n") (TL (DROP (LENGTH (takeUntil ($= #"\n") l)) l)) -/
theorem FIELDS_takeUntil :
    ∀ l : List char,
      LENGTH (takeUntil (chr '\n' = ·) l) < LENGTH l →
      FIELDS (chr '\n' = ·) l =
        takeUntil (chr '\n' = ·) l ::
          FIELDS (chr '\n' = ·) (TL (DROP (LENGTH (takeUntil (chr '\n' = ·) l)) l)) := by
  intro l h
  rw [fieldsHit _ _ ((LENGTH_takeUntil_exists _ _).mpr h),dropParts,tlEq]
  rfl

/- HOL4: !t.
        splitlines (STRING #"\n" t) = "" :: splitlines t -/
theorem splitlines_hd_newline :
    ∀ t : List char, splitlines (chr '\n' :: t) = [] :: splitlines t := by
  intro t
  simpa [takeUntil,dropCons] using (show splitlines (chr '\n' :: t) =
    takeUntil (chr '\n' = ·) (chr '\n' :: t) :: splitlines (dropUntilIncl (chr '\n' = ·) (chr '\n' :: t))
    from linesHit (chr '\n') (chr '\n' :: t) (Or.inl rfl))

/- HOL4: !l.
        EXISTS ($= #"\n") l ==>
        splitlines l =
          (takeUntil ($= #"\n") l ::
            splitlines (TL (DROP (LENGTH (takeUntil ($= #"\n") l)) l))) -/
theorem splitlines_takeUntil_exists :
    ∀ l : List char,
      EXISTS (chr '\n' = ·) l →
      splitlines l =
        takeUntil (chr '\n' = ·) l ::
          splitlines (TL (DROP (LENGTH (takeUntil (chr '\n' = ·) l)) l)) := by
  intro l h
  rw [dropParts,tlEq]
  exact linesHit _ _ h

/- HOL4: !l.
        EXISTS ($= #"\n") l ==>
        splitlines l =
          (takeUntil ($= #"\n") l ::
            splitlines (DROP (SUC (LENGTH (takeUntil ($= #"\n") l))) l)) -/
theorem splitlines_takeUntil_exists2 :
    ∀ l : List char,
      EXISTS (chr '\n' = ·) l →
      splitlines l =
        takeUntil (chr '\n' = ·) l ::
          splitlines (DROP (LENGTH (takeUntil (chr '\n' = ·) l) + 1) l) := by
  intro l h
  rw [nextDrop]
  exact linesHit _ _ h

/- HOL4: !l.
        ~EXISTS ($= #"\n") l /\
        ~NULL l ==>
        splitlines l = [l] -/
theorem splitlines_not_exists :
    ∀ l : List char, ¬ EXISTS (chr '\n' = ·) l ∧ ¬ NULL l → splitlines l = [l] := by
  rintro l ⟨h,g⟩
  have a := linesMiss _ _ h
  cases l <;> simp [NULL] at g a
  exact a

/- HOL4: !l r.
       0 < LENGTH l ==>
       TL (l ++ r) = (TL l ++ r) -/
theorem TL_APPEND {α : Type} :
    ∀ l r : List α, 0 < LENGTH l → TL (l ++ r) = TL l ++ r := by
  intro l r h
  cases l <;> simp_all [TL,LENGTH]

/- HOL4: !l.
      EXISTS ($= #"\n") (l:string) ==>
        splitlines (l ++ r) =
          (takeUntil ($= #"\n") l ::
            splitlines (TL (DROP (LENGTH (takeUntil ($= #"\n") l)) l) ++ r)) -/
theorem splitlines_append_exists_l (r : List char) :
    ∀ l : List char,
      EXISTS (chr '\n' = ·) l →
      splitlines (l ++ r) =
        takeUntil (chr '\n' = ·) l ::
          splitlines (TL (DROP (LENGTH (takeUntil (chr '\n' = ·) l)) l) ++ r) := by
  intro l h
  have a := linesHit (chr '\n') (l ++ r) ((hitsAppend ..).mpr (.inl h))
  rw [(afterHit _ _ r h).1,(afterHit _ _ r h).2.2.2] at a
  rw [dropParts,tlEq]
  exact a

/- HOL4: !l.
      ~(EXISTS ($= #"\n") (l:string)) /\
      EXISTS ($= #"\n") (r:string) ==>
        splitlines (l ++ r) =
          ((l ++ (takeUntil ($= #"\n") r)) ::
            splitlines (TL (DROP (LENGTH (takeUntil ($= #"\n") r)) r))) -/
theorem splitlines_append_exists_r (r : List char) :
    ∀ l : List char,
      ¬ EXISTS (chr '\n' = ·) l ∧ EXISTS (chr '\n' = ·) r →
      splitlines (l ++ r) =
        (l ++ takeUntil (chr '\n' = ·) r) ::
          splitlines (TL (DROP (LENGTH (takeUntil (chr '\n' = ·) r)) r)) := by
  rintro l ⟨h,g⟩
  have a := linesHit (chr '\n') (l ++ r) ((hitsAppend ..).mpr (.inr g))
  rw [(before _ _ r h).1,dropUntilIncl,(before _ _ r h).2.2] at a
  rw [dropParts,tlEq]
  exact a

/- HOL4: !l.
        ~(EXISTS ($= #"\n") l) ==>
        splitlines l = if l = "" then [] else [l] -/
theorem splitlines_not_exists2 :
    ∀ l : List char,
      ¬ EXISTS (chr '\n' = ·) l → splitlines l = if l = [] then [] else [l] := by
  exact linesMiss _

/- HOL4: !l.
      ~(EXISTS ($= #"\n") (l:string)) /\ ~NULL (l ++ r) ==>
        splitlines (l ++ r) =
          ((l ++ (takeUntil ($= #"\n") r)) ::
            splitlines (DROP (SUC (LENGTH (takeUntil ($= #"\n") r))) r)) -/
theorem splitlines_append_not_exists_l (r : List char) :
    ∀ l : List char,
      ¬ EXISTS (chr '\n' = ·) l ∧ ¬ NULL (l ++ r) →
      splitlines (l ++ r) =
        (l ++ takeUntil (chr '\n' = ·) r) ::
          splitlines (DROP (LENGTH (takeUntil (chr '\n' = ·) r) + 1) r) := by
  rintro l ⟨h,g⟩
  by_cases e : EXISTS (chr '\n' = ·) r
  · rw [splitlines_append_exists_r _ _ ⟨h,e⟩,tlEq,dropParts,nextDrop]
    rfl
  · have ne : l ++ r ≠ [] := by intro f; rw [f] at g; exact g trivial
    rw [splitlines_not_exists2 _ (by rw [hitsAppend]; simp [h,e]),if_neg ne,nextDrop,
      dropUntilIncl_not_exists _ _ e,(miss _ _ e).1]
    rw [splitlines_not_exists2 [] (by simp [EXISTS])]
    simp

/- HOL4: ¬MEM #"\n" l ⇒
  splitlines (l ++ "\n" ++ r) = l :: splitlines r -/
theorem splitlines_line (l r : List char) :
    ¬ MEM (chr '\n') l → splitlines (l ++ lit "\n" ++ r) = l :: splitlines r := by
  intro h
  have e : ¬ EXISTS (chr '\n' = ·) l := by
    induction l <;> simp_all [EXISTS,MEM]
  rw [List.append_assoc]
  change splitlines (l ++ (chr '\n' :: r)) = _
  rw [splitlines_append_exists_r (chr '\n' :: r) l ⟨e, Or.inl rfl⟩]
  simp [takeUntil,LENGTH,TL,DROP]

/- HOL4: ∀ls.
    EVERY (λl. ∃t. l = t ^ «\n» ∧ ¬MEM #"\n" (explode t)) ls ⇒
    lines_of (concat ls) = ls -/
theorem lines_of_concat :
    ∀ ls : List mlstring,
      EVERY (fun l => ∃ t, l = strcat t (mlit "\n") ∧ ¬ MEM (chr '\n') (explode t)) ls →
      lines_of (mlstring.concat ls) = ls := by
  intro l h
  induction l with
  | nil =>
    change lines_of (implode []) = []
    rw [lines_of,explode_implode,splitlines_not_exists2 _ (by simp [EXISTS])]
    rfl
  | cons x xs ih =>
    obtain ⟨⟨t,rfl,g⟩,b⟩ := h
    have a : concat (strcat t (mlit "\n") :: xs) = strcat (strcat t (mlit "\n")) (concat xs) := by
      cases t
      simp [strcat,concat,MAP,FLAT,strlit]
    rw [a,lines_of,explode_strcat,explode_strcat,show explode (mlit "\n") = lit "\n" from explode_implode _,splitlines_line _ _ g]
    unfold lines_of at ih
    simp only [MAP,List.map_cons,implode_explode] at *
    rw [ih b]
    rfl

/- HOL4: !ls. (NULL (LAST (FIELDS ($= #"\n") ls)) ==>
    LENGTH (splitlines ls) = STRLEN (FILTER ($= #"\n") ls)) /\
     (~(NULL (LAST (FIELDS ($= #"\n") ls))) ==>
    LENGTH (splitlines ls) = STRLEN (FILTER ($= #"\n") ls) + 1) -/
theorem LENGTH_splitlines :
    ∀ ls : List char,
      (NULL (LAST (FIELDS (chr '\n' = ·) ls)) →
        LENGTH (splitlines ls) = STRLEN (FILTER (chr '\n' = ·) ls)) ∧
      (¬ NULL (LAST (FIELDS (chr '\n' = ·) ls)) →
        LENGTH (splitlines ls) = STRLEN (FILTER (chr '\n' = ·) ls) + 1) := by
  intro l
  have a := countFields (chr '\n' = ·) l
  have b := congrArg List.length (frontLast _ (fieldsNe (chr '\n' = ·) l))
  simp only [List.length_append,List.length_singleton] at b
  unfold splitlines STRLEN LENGTH
  dsimp only
  constructor <;> intro h <;> simp only [h,↓reduceIte] <;> omega

/- HOL4: !ls. (EXISTS P ls ==> FILTER P (dropUntilIncl P ls) = TL (FILTER P ls)) /\
        (~(EXISTS P ls) ==> FILTER P (dropUntilIncl P ls) = []) -/
theorem FILTER_dropUntilIncl {α : Type} (P : α → Prop) :
    ∀ ls : List α,
      (EXISTS P ls → FILTER P (dropUntilIncl P ls) = TL (FILTER P ls)) ∧
      (¬ EXISTS P ls → FILTER P (dropUntilIncl P ls) = []) := by
  intro l
  induction l with
  | nil => simp [EXISTS,dropUntilIncl,DROP,dropUntil,FILTER]
  | cons x xs ih => by_cases e : P x <;> simp_all [EXISTS,dropCons,FILTER,e,TL]

/- HOL4: !ls bs. ls ≼ bs ==> FILTER P ls ≼ FILTER P bs -/
theorem isPREFIX_FILTER {α : Type} (P : α → Prop) :
    ∀ ls bs : List α, isPREFIX ls bs → isPREFIX (FILTER P ls) (FILTER P bs) := by
  intro l r h
  obtain ⟨t,rfl⟩ := (pref _ _).mp h
  exact (pref _ _).mpr ⟨_,filtAppend ..⟩

/- HOL4: !ls.
    (EXISTS P ls ==> 0 < LENGTH (FILTER P ls)) /\
    (~(EXISTS P ls) ==> LENGTH (FILTER P ls) = 0) -/
theorem LENGTH_FILTER_EXISTS {α : Type} (P : α → Prop) :
    ∀ ls : List α,
      (EXISTS P ls → 0 < LENGTH (FILTER P ls)) ∧
      (¬ EXISTS P ls → LENGTH (FILTER P ls) = 0) := by
  intro l
  induction l with
  | nil => simp [FILTER, EXISTS, LENGTH]
  | cons x xs ih => by_cases e : P x <;> simp_all [FILTER,EXISTS,LENGTH]

/- HOL4: !ls bs. ls ≼ bs ==> LENGTH ls <= LENGTH bs -/
theorem LENGTH_isPREFIX {α : Type} :
    ∀ ls bs : List α, isPREFIX ls bs → LENGTH ls ≤ LENGTH bs := by
  intro l r h
  obtain ⟨t,rfl⟩ := (pref _ _).mp h
  simp [LENGTH]

/- HOL4: !ls bs.
    ls ≼ dropUntilIncl P bs ==>
    (EXISTS P bs ==>
    LENGTH (FILTER P ls) < LENGTH (FILTER P bs)) /\
    (~(EXISTS P bs) ==>
      LENGTH (FILTER P ls) = 0) -/
theorem isPREFIX_dropUntilIncl_LENGTH_FILTER {α : Type} (P : α → Prop) :
    ∀ ls bs : List α,
      isPREFIX ls (dropUntilIncl P bs) →
      (EXISTS P bs → LENGTH (FILTER P ls) < LENGTH (FILTER P bs)) ∧
      (¬ EXISTS P bs → LENGTH (FILTER P ls) = 0) := by
  intro l b h
  have a := LENGTH_isPREFIX _ _ (isPREFIX_FILTER P _ _ h)
  obtain ⟨e,f⟩ := FILTER_dropUntilIncl P b
  constructor
  · intro g
    rw [e g,tlEq] at a
    have := (LENGTH_FILTER_EXISTS P b).1 g
    simp only [LENGTH,DROP,List.length_drop] at *
    omega
  · intro g
    rw [f g] at a
    exact Nat.eq_zero_of_le_zero a

/- HOL4: !ls rs.
    (LENGTH ls = LENGTH rs  /\ ls ≼ rs) <=>
      ls = rs -/
theorem isPREFIX_EQ_LENGTH {α : Type} :
    ∀ ls rs : List α, (LENGTH ls = LENGTH rs ∧ isPREFIX ls rs) ↔ ls = rs := by
  intro l r
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨t,rfl⟩ := (pref _ _).mp h
    simp [LENGTH] at e
    simp [e]
  · rintro rfl
    exact ⟨rfl,(pref _ _).mpr ⟨[],by simp⟩⟩

/- HOL4: !ls.
    ls <> [] ==> (NULL (LAST (FIELDS P ls)) ==> P (LAST ls)) -/
theorem NULL_LAST_FIELDS_IMPL_P_LAST (P : char → Prop) :
    ∀ ls : List char, ls ≠ [] → NULL (LAST (FIELDS P ls)) → P (LAST ls) := by
  intro l ne
  exact (endFields _ _ ne).mpr

/- HOL4: !ls.
    ls <> [] ==> (P (LAST ls)  ==> NULL (LAST (FIELDS P ls))) -/
theorem P_LAST_IMPL_NULL_LAST_FIELDS (P : char → Prop) :
    ∀ ls : List char, ls ≠ [] → P (LAST ls) → NULL (LAST (FIELDS P ls)) := by
  intro l ne
  exact (endFields _ _ ne).mp

/- HOL4: !P ls.
    ls <> [] ==> (P (LAST ls)  <=> NULL (LAST (FIELDS P ls))) -/
theorem NULL_LAST_FIELDS_THM :
    ∀ (P : char → Prop) (ls : List char),
      ls ≠ [] → (P (LAST ls) ↔ NULL (LAST (FIELDS P ls))) := by
  exact endFields

/- HOL4: !P ls.
    EXISTS P ls /\ ~P (LAST ls) ==> dropUntilIncl P ls <> [] -/
theorem EXISTS_dropUntilIncl_right {α : Type} [Nonempty α] :
    ∀ (P : α → Prop) (ls : List α),
      EXISTS P ls ∧ ¬ P (LAST ls) → dropUntilIncl P ls ≠ [] := by
  rintro P l ⟨h,e⟩ g
  have a := takeUntilIncl_exists_last P l () h
  have b := joinIncl P l
  rw [g,List.append_nil] at b
  exact e (b ▸ a)

/- HOL4: !P ls.
    ls <> [] /\ dropUntilIncl P ls <> [] ==> EXISTS P ls -/
theorem EXISTS_dropUntilIncl_left {α : Type} :
    ∀ (P : α → Prop) (ls : List α),
      ls ≠ [] ∧ dropUntilIncl P ls ≠ [] → EXISTS P ls := by
  rintro P l ⟨_,g⟩
  exact Classical.byContradiction fun h => g (dropUntilIncl_not_exists _ _ h)

/- HOL4: !ls.
    EXISTS P ls /\ ~EXISTS P (FRONT ls) ==> P (LAST ls) -/
theorem NOT_EXISTS_FRONT {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ ls : List α, EXISTS P ls ∧ ¬ EXISTS P (FRONT ls) → P (LAST ls) := by
  rintro l ⟨h,g⟩
  exact Classical.byContradiction fun e => g ((frontHit ..).mpr (EXISTS_dropUntilIncl_right _ _ ⟨h,e⟩))

/- HOL4: !ls.
    ls <> [] /\ EXISTS P (FRONT ls) ==> dropUntilIncl P ls <> [] -/
theorem EXISTS_FRONT_dropUntilIncl_neq_nil {α : Type} (P : α → Prop) :
    ∀ ls : List α, ls ≠ [] ∧ EXISTS P (FRONT ls) → dropUntilIncl P ls ≠ [] := by
  intro l h
  exact (frontHit ..).mp h.2

/- HOL4: !ls.
    ls <> [] /\ ~EXISTS P (FRONT ls) ==> dropUntilIncl P ls = [] -/
theorem NOT_EXISTS_FRONT_dropUntilIncl_eq_nil {α : Type} (P : α → Prop) :
    ∀ ls : List α, ls ≠ [] ∧ ¬ EXISTS P (FRONT ls) → dropUntilIncl P ls = [] := by
  intro l h
  exact Classical.byContradiction fun e => h.2 ((frontHit ..).mpr e)

/- HOL4: !ls.
    EXISTS P ls /\ ~EXISTS P (FRONT ls) ==> takeUntil P ls = FRONT ls -/
theorem NOT_EXISTS_FRONT_takeUntil_eq_FRONT {α : Type} (P : α → Prop) :
    ∀ ls : List α, EXISTS P ls ∧ ¬ EXISTS P (FRONT ls) → takeUntil P ls = FRONT ls := by
  rintro l ⟨h,g⟩
  cases l with
  | nil => contradiction
  | cons x xs =>
    letI : Nonempty α := ⟨x⟩
    have a := NOT_EXISTS_FRONT _ _ ⟨h,g⟩
    have b := (before _ _ [LAST (x :: xs)] g).1
    rw [frontLast _ (by simp),show takeUntil P [LAST (x::xs)] = [] by simp [takeUntil,a],List.append_nil] at b
    exact b

/- HOL4: !ls.
    EXISTS P ls /\ ~EXISTS P (FRONT ls) ==>
    takeUntilIncl P ls = FRONT ls ++ [LAST ls] -/
theorem NOT_EXISTS_FRONT_takeUntilIncl_eq_FRONT_LAST {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ ls : List α,
      EXISTS P ls ∧ ¬ EXISTS P (FRONT ls) →
      takeUntilIncl P ls = FRONT ls ++ [LAST ls] := by
  rintro l ⟨h,g⟩
  have ne : l ≠ [] := by rintro rfl; contradiction
  rw [frontLast _ ne]
  have a := joinIncl P l
  rw [NOT_EXISTS_FRONT_dropUntilIncl_eq_nil _ _ ⟨ne,g⟩,List.append_nil] at a
  exact a

/- HOL4: !ls.
    EXISTS P ls ==>
    (takeUntilIncl P ls = takeUntil P ls ++ [EL (LENGTH (takeUntil P ls)) ls] /\
    P (EL (LENGTH (takeUntil P ls)) ls)) -/
theorem EXISTS_takeUntilIncl_APPEND_takeUntil_EL {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ ls : List α,
      EXISTS P ls →
      takeUntilIncl P ls = takeUntil P ls ++ [EL (LENGTH (takeUntil P ls)) ls] ∧
      P (EL (LENGTH (takeUntil P ls)) ls) := by
  intro l h
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : P x
    · simp [takeUntilIncl,takeUntil,e,LENGTH,EL,HD]
    · simp [EXISTS,e] at h
      simpa [takeUntilIncl,takeUntil,e,LENGTH,EL,TL] using ih h

/- HOL4: !P ls.
    ls <> [] ==>
     (EXISTS P (FRONT ls) <=> dropUntilIncl P ls <> []) -/
theorem EXISTS_FRONT_dropUntilIncl_thm {α : Type} :
    ∀ (P : α → Prop) (ls : List α),
      ls ≠ [] → (EXISTS P (FRONT ls) ↔ dropUntilIncl P ls ≠ []) := by
  intro P l _
  exact frontHit ..

/- HOL4: !P ls.
    ls <> [] /\ EXISTS P (FRONT ls) ==> LAST (dropUntilIncl P ls) = LAST ls -/
theorem EXISTS_FRONT_LAST_dropUntilIncl_eq {α : Type} [Nonempty α] :
    ∀ (P : α → Prop) (ls : List α),
      ls ≠ [] ∧ EXISTS P (FRONT ls) → LAST (dropUntilIncl P ls) = LAST ls := by
  intro P l h
  have a := lastApp (takeUntilIncl P l) _ ((frontHit ..).mp h.2)
  rw [joinIncl] at a
  exact a.symm

/- HOL4: !ls.
    ls <> [] /\ EXISTS P (FRONT ls) ==>
      LENGTH (FILTER P (dropUntilIncl P ls)) = LENGTH (FILTER P ls) - 1 -/
theorem LENGTH_FILTER_dropUntilIncl_one_less {α : Type} (P : α → Prop) :
    ∀ ls : List α,
      ls ≠ [] ∧ EXISTS P (FRONT ls) →
      LENGTH (FILTER P (dropUntilIncl P ls)) = LENGTH (FILTER P ls) - 1 := by
  intro l h
  have e := EXISTS_dropUntilIncl_left P l ⟨h.1,(frontHit ..).mp h.2⟩
  rw [(FILTER_dropUntilIncl P l).1 e, tlEq]
  exact List.length_drop

/- HOL4: !ls.
    ls <> [] /\ EXISTS P (FRONT ls) ==>
      LENGTH (FILTER P (dropUntilIncl P ls)) < LENGTH (FILTER P ls) -/
theorem LENGTH_FILTER_dropUntilIncl {α : Type} (P : α → Prop) :
    ∀ ls : List α,
      ls ≠ [] ∧ EXISTS P (FRONT ls) →
      LENGTH (FILTER P (dropUntilIncl P ls)) < LENGTH (FILTER P ls) := by
  intro l h
  rw [LENGTH_FILTER_dropUntilIncl_one_less P l h]
  have := (LENGTH_FILTER_EXISTS P l).1 (EXISTS_dropUntilIncl_left _ _ ⟨h.1,(frontHit ..).mp h.2⟩)
  omega

/- HOL4: !ls.
    ls <> [] /\ ~EXISTS P (FRONT ls) /\ EXISTS P ls  ==>
      FILTER P ls = [LAST ls] -/
theorem NOT_EXISTS_FRONT_FILTER {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ ls : List α,
      ls ≠ [] ∧ ¬ EXISTS P (FRONT ls) ∧ EXISTS P ls → FILTER P ls = [LAST ls] := by
  rintro l ⟨ne,g,h⟩
  have a := NOT_EXISTS_FRONT _ _ ⟨h,g⟩
  have b : FILTER P (FRONT l) = [] := List.eq_nil_of_length_eq_zero ((LENGTH_FILTER_EXISTS _ _).2 g)
  have d := filtAppend P (FRONT l) [LAST l]
  rw [frontLast _ ne,b] at d
  simpa [FILTER,a] using d

/- HOL4: !ls n.
      EXISTS ($= #"\n") ls ==>
      LENGTH (splitlines (dropUntilIncl ($= #"\n") ls)) < LENGTH (splitlines ls) -/
theorem LENGTH_splitlines_dropUntilIncl {α : Type} :
    ∀ (ls : List char) (_n : α),
      EXISTS (chr '\n' = ·) ls →
      LENGTH (splitlines (dropUntilIncl (chr '\n' = ·) ls)) < LENGTH (splitlines ls) := by
  intro l _ h
  rw [splitlines_takeUntil_exists2 l h,nextDrop]
  simp [LENGTH]

/- HOL4: !ls n.
      EXISTS ($= #"\n") ls ==>
      LENGTH (splitlines (dropUntilIncl ($= #"\n") ls)) = LENGTH (splitlines ls) - 1 -/
theorem LENGTH_splitlines_dropUntilIncl_one_less {α : Type} :
    ∀ (ls : List char) (_n : α),
      EXISTS (chr '\n' = ·) ls →
      LENGTH (splitlines (dropUntilIncl (chr '\n' = ·) ls)) = LENGTH (splitlines ls) - 1 := by
  intro l _ h
  rw [splitlines_takeUntil_exists2 l h,nextDrop]
  simp [LENGTH]

/- HOL4: !ls.
     DROP (LENGTH (takeUntil P ls)) ls = dropUntil P ls -/
theorem DROP_LENGTH_takeUntil_eq_dropUntil {α : Type} (P : α → Prop) :
    ∀ ls : List α, DROP (LENGTH (takeUntil P ls)) ls = dropUntil P ls := by
  exact dropParts P

/- HOL4: !ls rs.
      ~EXISTS ($= #"\n") ls /\ EXISTS ($= #"\n") rs ==>
        LENGTH (splitlines (STRCAT ls rs)) = LENGTH (splitlines rs) -/
theorem LENGTH_splitlines_append_exists_r :
    ∀ ls rs : List char,
      ¬ EXISTS (chr '\n' = ·) ls ∧ EXISTS (chr '\n' = ·) rs →
      LENGTH (splitlines (ls ++ rs)) = LENGTH (splitlines rs) := by
  rintro l r ⟨h,g⟩
  rw [splitlines_append_exists_r _ _ ⟨h,g⟩,splitlines_takeUntil_exists _ g]
  rfl

/- HOL4: !ls rs.
    ls <> [] /\ LAST ls = LAST rs /\
    LENGTH (splitlines ls) < LENGTH (splitlines rs) ==>
        LENGTH (splitlines (ls ++ xs)) < LENGTH (splitlines (rs ++ xs)) -/
theorem LENGTH_splitlines_append_same (xs : List char) :
    ∀ ls rs : List char,
      ls ≠ [] ∧ LAST ls = LAST rs ∧ LENGTH (splitlines ls) < LENGTH (splitlines rs) →
      LENGTH (splitlines (ls ++ xs)) < LENGTH (splitlines (rs ++ xs)) := by
  rintro l r ⟨ne,e,h⟩
  have nr : r ≠ [] := by
    rintro rfl
    rw [splitlines_not_exists2 [] (by simp [EXISTS])] at h
    contradiction
  let c := chr '\n'
  change (splitlines_at c l).length < (splitlines_at c r).length at h
  change (splitlines_at c (l ++ xs)).length < (splitlines_at c (r ++ xs)).length
  rw [lineCount _ _ ne,lineCount _ _ nr,e] at h
  by_cases b : xs = []
  · simpa [b,lineCount c l ne,lineCount c r nr,e] using h
  rw [lineCount _ _ (by simp [b]),lineCount _ _ (by simp [b]),lastApp _ _ b,lastApp _ _ b,
    filtAppend,filtAppend,List.length_append,List.length_append]
  omega

/- HOL4: !ls.
    dropUntil P ls <> [] ==>
    dropUntilIncl P ls = TL (dropUntil P ls) -/
theorem dropUntilIncl_eq_TL_dropUntil {α : Type} (P : α → Prop) :
    ∀ ls : List α, dropUntil P ls ≠ [] → dropUntilIncl P ls = TL (dropUntil P ls) := by
  intro l _
  exact (tlEq _).symm

/- HOL4: !ls n.
    DROP (SUC n) ls = DROP 1 (DROP n ls) -/
theorem DROP_SUC_DROP_1_DROP {α : Type} :
    ∀ (ls : List α) (n : Nat), DROP (n + 1) ls = DROP 1 (DROP n ls) := by
  intros
  exact List.drop_drop.symm

/- HOL4: !ls rs.
    ls ≼ rs <=> (ls = TAKE (LENGTH ls) rs /\ LENGTH ls <= LENGTH rs) -/
theorem isPREFIX_TAKE_LENGTH {α : Type} :
    ∀ ls rs : List α,
      isPREFIX ls rs ↔ (ls = TAKE (LENGTH ls) rs ∧ LENGTH ls ≤ LENGTH rs) := by
  intro l r
  rw [pref]
  constructor
  · rintro ⟨t,rfl⟩
    simp [LENGTH,TAKE]
  · rintro ⟨e,_⟩
    refine ⟨r.drop l.length, ?_⟩
    exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ r.drop l.length) e.symm)

/- HOL4: !ls rs.
    ls ≼ rs ==> LENGTH ls <= LENGTH rs -/
theorem isPREFIX_LENGTH_LEQ {α : Type} :
    ∀ ls rs : List α, isPREFIX ls rs → LENGTH ls ≤ LENGTH rs := by
  exact LENGTH_isPREFIX

/- HOL4: !ls rs.
    ls ≼ rs <=>
      ls = SEG (LENGTH ls) 0 rs /\ LENGTH ls <= LENGTH rs -/
theorem isPREFIX_SEG {α : Type} :
    ∀ ls rs : List α,
      isPREFIX ls rs ↔ ls = SEG (LENGTH ls) 0 rs ∧ LENGTH ls ≤ LENGTH rs := by
  intro l r
  rw [isPREFIX_TAKE_LENGTH]
  by_cases h : LENGTH l ≤ LENGTH r
  · rw [segEq _ _ _ h]
    simp [TAKE]
  · simp [h]

/- HOL4: !ls.
     SEG n 0 (dropUntilIncl P ls) = SEG n (LENGTH (takeUntilIncl P ls)) ls -/
theorem SEG_dropUntilIncl_SEG_takeUntilIncl {α : Type} (n : Nat) (P : α → Prop) :
    ∀ ls : List α,
      SEG n 0 (dropUntilIncl P ls) = SEG n (LENGTH (takeUntilIncl P ls)) ls := by
  intro l
  have a : ∀ x y : List α, SEG n (LENGTH x) (x ++ y) = SEG n 0 y := by
    intro x y
    induction x with
    | nil => rfl
    | cons x xs ih => cases n <;> simp_all [LENGTH,SEG]
  rw [← a (takeUntilIncl P l),joinIncl]

/- HOL4: !ls rs.
    ls ≼ dropUntilIncl P rs ==>
      ls = SEG (LENGTH ls) (LENGTH (takeUntilIncl P rs)) rs -/
theorem isPREFIX_dropUntilIncl_eq_SEG_LENGTH_takeUntilIncl {α : Type} (P : α → Prop) :
    ∀ ls rs : List α,
      isPREFIX ls (dropUntilIncl P rs) →
      ls = SEG (LENGTH ls) (LENGTH (takeUntilIncl P rs)) rs := by
  intro l r h
  rw [← SEG_dropUntilIncl_SEG_takeUntilIncl]
  exact ((isPREFIX_SEG ..).mp h).1

/- HOL4: !ls.
    dropUntilIncl P ls = DROP (LENGTH (takeUntilIncl P ls)) ls -/
theorem dropUntilIncl_takeUntilIncl {α : Type} (P : α → Prop) :
    ∀ ls : List α, dropUntilIncl P ls = DROP (LENGTH (takeUntilIncl P ls)) ls := by
  intro l
  have a := List.drop_left (l₁ := takeUntilIncl P l) (l₂ := dropUntilIncl P l)
  rw [joinIncl] at a
  exact a.symm

/- HOL4: !ls n k.
    ls <> [] /\ n + k <= LENGTH ls ==>
      SEG n k ls ++ (DROP (n + k) ls) = DROP k ls -/
theorem SEG_APPEND_part_of_DROP {α : Type} :
    ∀ (ls : List α) (n k : Nat),
      ls ≠ [] ∧ n + k ≤ LENGTH ls → SEG n k ls ++ DROP (n + k) ls = DROP k ls := by
  rintro l n k ⟨_,h⟩
  rw [segEq _ _ _ h,Nat.add_comm n k]
  unfold DROP
  rw [← List.drop_drop,List.take_append_drop]

/- HOL4: !ls rs.
    ls ≼ rs ==> MAP f ls ≼ MAP f rs -/
theorem isPREFIX_MAP {α β : Type} (f : α → β) :
    ∀ ls rs : List α, isPREFIX ls rs → isPREFIX (MAP f ls) (MAP f rs) := by
  intro l r h
  obtain ⟨t,rfl⟩ := (pref _ _).mp h
  exact (pref _ _).mpr ⟨_, List.map_append⟩

/- HOL4: !ls xs.
    ~EXISTS P xs /\ xs ≼ ls ==>
      LENGTH (takeUntilIncl P (DROP (LENGTH xs) ls)) =
      LENGTH (DROP (LENGTH xs) (takeUntilIncl P ls)) -/
theorem LENGTH_takeUntilIncl_DROP_PREFIX {α : Type} (P : α → Prop) :
    ∀ ls xs : List α,
      ¬ EXISTS P xs ∧ isPREFIX xs ls →
      LENGTH (takeUntilIncl P (DROP (LENGTH xs) ls)) =
      LENGTH (DROP (LENGTH xs) (takeUntilIncl P ls)) := by
  rintro l xs ⟨e,h⟩
  obtain ⟨t,rfl⟩ := (pref _ _).mp h
  rw [(before _ _ _ e).2.1]
  simp [DROP,LENGTH]

/- HOL4: !ls c.
    EXISTS ($= c) ls /\ ($= c) a ==>
      takeUntilIncl ($= c) ls = takeUntil ($= c) ls ++ [a] -/
theorem takeUntilIncl_eq_takeUntil_append {α : Type} (a : α) :
    ∀ (ls : List α) (c : α),
      EXISTS (c = ·) ls ∧ c = a →
      takeUntilIncl (c = ·) ls = takeUntil (c = ·) ls ++ [a] := by
  rintro l c ⟨h,rfl⟩
  letI : Nonempty α := ⟨c⟩
  obtain ⟨e,g⟩ := EXISTS_takeUntilIncl_APPEND_takeUntil_EL _ _ h
  rw [e]
  exact congrArg (fun x => _ ++ [x]) g.symm

/- HOL4: !buff fs fd extra.
    get_fd_content fs fd = SOME (content, pos) /\
    (extra ≼ dropUntilIncl ($= (10w:word8)) (MAP (n2w:num->word8 o ORD) (DROP pos content)) \/
     extra = []) /\
    ~EXISTS ($= (10w:word8)) buff ==>
      (forwardFD fs fd (LENGTH extra + LENGTH (takeUntilIncl ($= #"\n") (DROP pos content))) =
        lineForwardFD buff fs fd extra) -/
theorem forwardFD_lineForwardFD_not_in_buffer (content : List char) (pos : Nat) :
    ∀ (buff : List word8) (fs : IO_fs) (fd : Nat) (extra : List word8),
      get_fd_content fs fd = some (content, pos) ∧
      (isPREFIX extra
          (dropUntilIncl ((n2w 10 : word8) = ·) (MAP (n2w ∘ ORD) (DROP pos content))) ∨
        extra = []) ∧
      ¬ EXISTS ((n2w 10 : word8) = ·) buff →
      forwardFD fs fd (LENGTH extra + LENGTH (takeUntilIncl (chr '\n' = ·) (DROP pos content))) =
      TextIOProof.lineForwardFD buff fs fd extra := by
  rintro buff fs fd extra ⟨h,g,e⟩
  rw [TextIOProof.lineForwardFD,h]
  simp only [if_neg e]
  by_cases a : pos < LENGTH content
  · rw [if_pos a,splitEq]
    dsimp only
    by_cases b : EXISTS (chr '\n' = ·) (DROP pos content)
    · have ne : ¬ NULL (dropUntil (chr '\n' = ·) (DROP pos content)) := by
        have d := (splitSizes _ _ b).1
        generalize dropUntil _ _ = l at *
        cases l <;> simp_all [NULL,LENGTH]
      rw [if_neg ne, ← (splitSizes _ _ b).2,Nat.add_assoc]
    · rw [(miss _ _ b).1,(miss _ _ b).2,takeUntilIncl_not_exists _ _ b,if_pos (by trivial)]
      simp
  · have d : DROP pos content = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt a)
    rw [if_neg a,d]
    have z : extra = [] := by
      rcases g with g|g
      · rw [d] at g
        have := LENGTH_isPREFIX _ _ g
        simpa [LENGTH,dropUntilIncl,MAP,DROP,dropUntil] using this
      exact g
    rw [z]
    exact forwardZero _ _

/- HOL4: !len lenv outbuf is.
  NUM len lenv /\ NUM off offv  /\ len + off <= LENGTH outcont /\
  len <= LENGTH bactive ==>
  app (p:'ffi ffi_proj) TextIO_input_aux_v [is;outbuf;offv;lenv]
  (W8ARRAY outbuf outcont * INSTREAM_BUFFERED_BL_FD bcontent bactive fd is)
  (POSTv nReadv. &(NUM len nReadv) *
                  W8ARRAY outbuf
                    (insert_atI (TAKE len bactive) off outcont) *
                  INSTREAM_BUFFERED_BL_FD bcontent (DROP len bactive) fd is) -/
theorem input_aux_w_content_spec (p : ffi_proj φ) (off : Nat) (offv : v)
    (outcont bcontent bactive : List word8) (fd : Nat) :
    ∀ (len : Nat) (lenv outbuf is : v),
      NUM len lenv ∧ NUM off offv ∧ len + off ≤ LENGTH outcont ∧ len ≤ LENGTH bactive →
      app p TextIO_input_aux_v [is, outbuf, offv, lenv]
        (W8ARRAY outbuf outcont ⋆ₕ INSTREAM_BUFFERED_BL_FD bcontent bactive fd is)
        (POSTv fun nReadv => &ₕ (NUM len nReadv) ⋆ₕ
          W8ARRAY outbuf (insert_atI (TAKE len bactive) off outcont) ⋆ₕ
          INSTREAM_BUFFERED_BL_FD bcontent (DROP len bactive) fd is) := by
  rintro n nv d is ⟨hn,ho,bd,le⟩
  rw [show nv = ml_translator.NUM_v n from hn,show offv = ml_translator.NUM_v off from ho]
  apply appCases
  rintro t ⟨i,j,sp,a,rr,r,wr,w,b,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  obtain ⟨lo,hi,hw,hr,rb,wb,rw',len,lt,eq⟩ := inv
  have nr : r + n ≤ w := by omega
  refine ⟨_,⟨i,j,sp,a,z⟩,valueWeaken (copyStep p f rr wr b d r w off n bcontent outcont
    (Nat.le_trans nr wb) (by rw [Nat.add_comm]; exact bd)) ?_⟩
  intro y u hu
  obtain ⟨v,i,j,sp,a,z⟩ := (pureL _ _ _).mp hu
  have slice : TAKE n bactive = TAKE n (DROP r bcontent) := by
    rw [eq]
    simp only [TAKE,List.take_take,Nat.min_eq_left (show n ≤ w-r by omega)]
  have hx : LENGTH (TAKE n bactive) = n := by
    simp only [LENGTH,TAKE,List.length_take,Nat.min_eq_left le]
  have inv' : instream_buffered_inv (r+n) w bcontent (DROP n bactive) := by
    have sz : LENGTH (DROP n bactive) = LENGTH bactive - n := List.length_drop
    refine ⟨lo,hi,hw,by omega,by omega,wb,nr,by omega,by omega,?_⟩
    rw [eq,DROP_TAKE,show w-(r+n) = w-r-n by omega]
    simp only [DROP,List.drop_drop]
  unfold insert_atI
  rw [hx,slice]
  exact ⟨i,j,sp,(pureL _ _ _).mpr ⟨v,a⟩,rr,_,wr,w,b,f,unpackCells.mpr ⟨⟨rfl,st,inv'⟩,z⟩⟩

/- HOL4: !len lenv outbuf is.
  NUM len lenv /\ NUM off offv  /\ len + off <= LENGTH outcont /\
  len <= LENGTH bactive ==>
  app (p:'ffi ffi_proj) TextIO_input_aux_v [is;outbuf;offv;lenv]
  (W8ARRAY outbuf outcont * INSTREAM_BUFFERED_FD bactive fd is)
  (POSTv nReadv. &(NUM len nReadv) *
                  W8ARRAY outbuf
                    (insert_atI (TAKE len bactive) off outcont) *
                  INSTREAM_BUFFERED_FD (DROP len bactive) fd is) -/
theorem input_aux_spec (p : ffi_proj φ) (off : Nat) (offv : v)
    (outcont bactive : List word8) (fd : Nat) :
    ∀ (len : Nat) (lenv outbuf is : v),
      NUM len lenv ∧ NUM off offv ∧ len + off ≤ LENGTH outcont ∧ len ≤ LENGTH bactive →
      app p TextIO_input_aux_v [is, outbuf, offv, lenv]
        (W8ARRAY outbuf outcont ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTv fun nReadv => &ₕ (NUM len nReadv) ⋆ₕ
          W8ARRAY outbuf (insert_atI (TAKE len bactive) off outcont) ⋆ₕ
          INSTREAM_BUFFERED_FD (DROP len bactive) fd is) := by
  intro len lenv outbuf is h
  apply appCases
  rintro t ⟨i,j,e,a,rr,r,wr,w,buff,b,v,u⟩
  refine ⟨_,⟨i,j,e,a,rr,r,wr,w,buff,v,u⟩,
    valueWeaken (input_aux_w_content_spec p off offv outcont b bactive fd len lenv outbuf is h) ?_⟩
  rintro nv t ⟨i,j,e,g,z⟩
  exact ⟨i,j,e,g,packBL _ z⟩

/- HOL4: !fd fdv fs content pos off offv req reqv buf bufv bactive pbactive.
  NUM off offv ∧ NUM req reqv ∧
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  app (p:'ffi ffi_proj) TextIO_input_v [is; bufv; offv; reqv]
  (STDIO fs * W8ARRAY bufv buf * INSTREAM_BUFFERED_FD bactive fd is)
  (POSTve
    (\nv. SEP_EXISTS pbactive.
      &(NUM (MIN req ((LENGTH content - pos) + LENGTH bactive)) nv /\
        req + off <= LENGTH buf) *
      INSTREAM_BUFFERED_FD pbactive fd is *
      W8ARRAY bufv (insert_atI (TAKE req bactive ++ TAKE (req - LENGTH bactive)
                                             (DROP pos (MAP (n2w o ORD) content)))
                                 off buf) *
      STDIO (fsupdate fs fd 0 (MIN (req + LENGTH pbactive - LENGTH bactive + pos)
                                  (MAX pos (LENGTH content))) content))
    (\e. &(IllegalArgument_exn e /\ LENGTH buf < req + off) *
          STDIO fs * W8ARRAY bufv buf * INSTREAM_BUFFERED_FD bactive fd is)) -/
theorem input_spec {α β : Type} (p : ffi_proj φ) (is : v) :
    ∀ (fd : Nat) (_fdv : α) (fs : IO_fs) (content : List char) (pos off : Nat) (offv : v)
      (req : Nat) (reqv : v) (buf : List word8) (bufv : v) (bactive : List word8) (_pbactive : β),
      NUM off offv ∧ NUM req reqv ∧ get_fd_content fs fd = some (content, pos) →
      get_mode fs fd = some ReadMode →
      app p TextIO_input_v [is, bufv, offv, reqv]
        (STDIO fs ⋆ₕ W8ARRAY bufv buf ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)
        (POSTve
          (fun nv => SEP_EXISTS fun pbactive : List word8 =>
            &ₕ (NUM (MIN req ((LENGTH content - pos) + LENGTH bactive)) nv ∧
              req + off ≤ LENGTH buf) ⋆ₕ
            INSTREAM_BUFFERED_FD pbactive fd is ⋆ₕ
            W8ARRAY bufv
              (insert_atI
                (TAKE req bactive ++
                  TAKE (req - LENGTH bactive) (DROP pos (MAP (n2w ∘ ORD) content)))
                off buf) ⋆ₕ
            STDIO (fsupdate fs fd 0
              (MIN (req + LENGTH pbactive - LENGTH bactive + pos) (MAX pos (LENGTH content)))
              content))
          (fun e => &ₕ (IllegalArgument_exn e ∧ LENGTH buf < req + off) ⋆ₕ
            STDIO fs ⋆ₕ W8ARRAY bufv buf ⋆ₕ INSTREAM_BUFFERED_FD bactive fd is)) := by
  rintro fd _ fs cs pos off offv n nv out b ys _ ⟨ho,hn,hc⟩ hm
  rw [show offv = ml_translator.NUM_v off from ho,show nv = ml_translator.NUM_v n from hn]
  apply appCases
  rintro t ⟨i,j,d,⟨l,q,sp,io,u⟩,rr,r,wr,w,a,xs,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  have ⟨lo,hi,hw,hr,rb,wb,le,len,lt,eq⟩ := inv
  let G := fun n => STDIO (fsupdate fs fd 0 (MIN (n+pos) (MAX pos (LENGTH cs))) cs)
  have read : fetch p f (STDIO fs) G cs pos := by
    intro b out off n bd
    apply valueWeaken (raw_input_spec p fd f fs cs pos off _ n _ out b ⟨bd,st,rfl,rfl,hc⟩ hm)
    rintro y t ⟨i,j,d,h,g⟩
    obtain ⟨⟨hn,_⟩,arr⟩ := (pureL _ _ _).mp h
    have e : MIN n (LENGTH cs-pos) = min n (cs.length-pos) := by unfold MIN LENGTH; split <;> omega
    rw [e] at hn
    exact (pureL _ _ _).mpr ⟨hn,j,i,swapSplit d,g,arr⟩
  refine ⟨memInput (STDIO fs) b rr wr a out r w xs,?_,inputRun p _ G cs pos f b rr wr a out r w xs off n
    le wb hr read ?_ ?_ ?_ ?_⟩
  · unfold memInput
    rw [← Aux.M5PartB.starAssoc]
    exact ⟨i,j,d,⟨l,q,sp,io,u⟩,z⟩
  · intro bad s h
    unfold memInput at h
    rw [← Aux.M5PartB.starAssoc] at h
    obtain ⟨i,j,d,⟨l,q,sp,io,u⟩,z⟩ := h
    exact ⟨i,j,d,⟨l,q,sp,(pureL _ _ _).mpr ⟨⟨rfl,bad⟩,io⟩,u⟩,
      rr,r,wr,w,a,xs,f,unpackCells.mpr ⟨⟨rfl,st,inv⟩,z⟩⟩
  · rintro bd small s ⟨i,j,d,io,q,l,e,arr,cells'⟩
    refine ⟨DROP n ys,?_⟩
    have newlen : LENGTH (DROP n ys) = LENGTH ys - n := List.length_drop
    have valid : instream_buffered_inv (r+n) w xs (DROP n ys) := by
      refine ⟨lo,hi,hw,by omega,by omega,wb,by omega,by omega,by omega,?_⟩
      rw [eq,DROP_TAKE,show w-(r+n) = w-r-n by omega]
      simp only [DROP,List.drop_drop]
    have ep : MIN (n+LENGTH (DROP n ys)-LENGTH ys+pos) (MAX pos (LENGTH cs)) = pos := by
      unfold MIN MAX; repeat' first | split | omega
    have num : MIN n (LENGTH cs-pos+LENGTH ys) = n := by unfold MIN; split <;> omega
    have sl : TAKE n ys = TAKE n (DROP r xs) := by
      rw [eq]; simp only [TAKE,List.take_take,Nat.min_eq_left small]
    dsimp only
    rw [ep,num,fsupdate_unchanged _ _ _ _ hc,sl,show n-LENGTH ys = 0 by omega]
    simp only [TAKE,List.take_zero,List.append_nil]
    exact ⟨j,i,swapSplit d,⟨l,q,swapSplit e,(pureL _ _ _).mpr ⟨⟨rfl,bd⟩,
      rr,_,wr,w,a,xs,f,unpackCells.mpr ⟨⟨rfl,st,valid⟩,cells'⟩⟩,arr⟩,io⟩
  · intro bd big
    dsimp only
    rintro s ⟨i,j,d,io,q,l,e,arr,cells'⟩
    have enough : ys.length ≤ n := by change ys.length = _ at len; change w ≤ xs.length at wb; omega
    have valid : instream_buffered_inv (r+(w-r)) w xs [] := by
      rw [show r+(w-r) = w by omega]
      exact ⟨lo,hi,hw,hw,wb,wb,Nat.le_refl w,by simp [LENGTH],by change 0 < _; omega,by simp [TAKE]⟩
    rw [← eq,misc.insert_atI_insert_atI _ _ _ _ _ (by rw [len])] at arr
    refine ⟨[],?_⟩
    dsimp only
    have num : MIN n (LENGTH cs-pos+LENGTH ys) = min (n-(w-r)) (cs.length-pos)+(w-r) := by
      change ys.length = _ at len
      rw [show LENGTH ys = _ from len]; unfold MIN LENGTH; split <;> omega
    rw [num,show TAKE n ys = ys from List.take_of_length_le enough,len]
    exact ⟨j,i,swapSplit d,⟨l,q,swapSplit e,(pureL _ _ _).mpr ⟨⟨rfl,bd⟩,
      rr,_,wr,w,a,xs,f,unpackCells.mpr ⟨⟨rfl,st,valid⟩,cells'⟩⟩,arr⟩,io⟩
  · intro bd more small
    let m := w-r
    let cap := xs.length-4
    let fresh := payload cs pos cap
    let y := insert_atI fresh 4 xs
    let k := min cap (cs.length-pos)
    let j := min k (n-m)
    have fk : fresh.length = k := by simp [fresh,k,payload,TAKE,DROP,MAP]
    have ly : y.length = xs.length := by
      simp only [y,insert_atI,LENGTH,TAKE,DROP,List.length_append,List.length_take,List.length_drop,fk]
      unfold k cap; omega
    have full : TAKE k (DROP 4 y) = fresh := by
      have four : (TAKE 4 xs).length = 4 := by simp [TAKE]; omega
      have step : DROP 4 y = fresh ++ DROP (4+LENGTH fresh) xs := by
        unfold y insert_atI
        rw [List.append_assoc]
        change List.drop 4 _ = _
        simpa only [four] using List.drop_left (l₁ := TAKE 4 xs) (l₂ := fresh ++ DROP (4+LENGTH fresh) xs)
      rw [step,← fk]
      exact List.take_left
    have sz : (DROP j fresh).length = k-j := by simp only [DROP,List.length_drop,fk]
    have valid : instream_buffered_inv (4+j) (4+k) y (DROP j fresh) := by
      have bk : k ≤ cap := Nat.min_le_left .. 
      have bj : j ≤ k := Nat.min_le_left ..
      unfold cap at bk
      unfold instream_buffered_inv
      simp only [LENGTH] at lo hi ⊢
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
      rw [← full,DROP_TAKE,show 4+k-(4+j) = k-j by omega]
      simp only [DROP,List.drop_drop]
    have cut : TAKE j (DROP 4 y) = payload cs pos (n-m) := by
      have sub : TAKE j (DROP 4 y) = TAKE j fresh := by
        rw [← full]
        simp only [TAKE,List.take_take,Nat.min_eq_left (show j ≤ k from Nat.min_le_left ..)]
      rw [sub]
      have l : n-m ≤ cap := by unfold cap; omega
      have eqj : j = min (n-m) (cs.length-pos) := by unfold j k; omega
      simp only [fresh,payload,TAKE,DROP,MAP,List.take_take,eqj]
      rw [Nat.min_eq_left (show min (n-m) (cs.length-pos) ≤ cap by omega)]
      have ht := List.take_of_length_le (l := (List.map (n2w ∘ ORD) cs : List word8).drop pos)
        (Nat.le_refl ((List.map (n2w ∘ ORD) cs : List word8).drop pos).length)
      rw [List.length_drop,List.length_map] at ht
      rw [← List.take_take,ht]
    dsimp only
    rintro s ⟨i,t,d,io,q,l,e,arr,cell⟩
    change W8ARRAY b (insert_atI (TAKE j (DROP 4 y)) (off+m)
      (insert_atI (TAKE m (DROP r xs)) off out)) q at arr
    change ys = TAKE m (DROP r xs) at eq
    change LENGTH ys = m at len
    rw [cut,← eq,misc.insert_atI_insert_atI _ _ _ _ _ (by rw [len])] at arr
    refine ⟨DROP j fresh,?_⟩
    dsimp only
    have enough : ys.length ≤ n := Nat.le_trans (Nat.le_of_eq len) (by exact Nat.le_of_lt more)
    have num : MIN n (LENGTH cs-pos+LENGTH ys) = j+m := by
      rw [len]; unfold MIN LENGTH j k cap m; split <;> omega
    have ep : MIN (n+LENGTH (DROP j fresh)-LENGTH ys+pos) (MAX pos (LENGTH cs)) =
        MIN (cap+pos) (MAX pos (LENGTH cs)) := by
      rw [len]; simp only [LENGTH,sz]
      unfold MIN MAX j k cap m
      repeat' first | split | omega
    rw [num,ep,show TAKE n ys = ys from List.take_of_length_le enough,len]
    exact ⟨t,i,swapSplit d,⟨l,q,swapSplit e,(pureL _ _ _).mpr ⟨⟨rfl,bd⟩,
      rr,_,wr,_,a,y,f,unpackCells.mpr ⟨⟨rfl,st,valid⟩,cell⟩⟩,arr⟩,io⟩

/- HOL4: ∀ls lv fs out. LIST_TYPE STRING_TYPE ls lv ⇒
   app (p:'ffi ffi_proj) TextIO_print_list_v [lv]
     (STDIO fs)
     (POSTv v. &UNIT_TYPE () v * STDIO (add_stdout fs (concat ls))) -/
theorem print_list_spec {α : Type} (p : ffi_proj φ) :
    ∀ (ls : List mlstring) (lv : v) (fs : IO_fs) (_out : α),
      LIST_TYPE STRING_TYPE ls lv →
      app p TextIO_print_list_v [lv] (STDIO fs)
        (POSTv fun v => &ₕ (UNIT_TYPE () v) ⋆ₕ
          STDIO (add_stdout fs (mlstring.concat ls))) := by
  intro ls
  induction ls with
  | nil =>
    intro lv fs _ h
    rw [show lv = nilV from h]
    apply stdApp
    intro g
    rw [show mlstring.concat [] = mlit "" from rfl,add_stdout_nil _ g]
    exact printNil (fun _ a => (pureL _ _ _).mpr ⟨rfl,a⟩)
  | cons x xs ih =>
    rintro lv fs o ⟨y,z,rfl,b,c⟩
    apply stdApp
    intro g
    obtain ⟨out,e⟩ := STD_streams_stdout fs g
    have d : mlstring.concat (x :: xs) = strcat x (mlstring.concat xs) := by
      simp [strcat,concat,MAP,FLAT,strlit]
    rw [d,add_stdout,← add_stdo_o _ _ _ _ _ _ e]
    apply printCons y z (print_spec p fs y x b)
    intro u
    apply appCases
    intro t a
    exact ⟨_,((pureL _ _ _).mp a).2,ih z (add_stdout fs x) o c⟩

/- HOL4: STD_streams fs ⇒
  INSTREAM_STR fd is s fs =
  INSTREAM_STR fd is s fs * &(fd ≠ 1 ∧ fd ≠ 2) -/
theorem INSTREAM_STR_fd_neq (fd : Nat) (is : v) (s : List char) (fs : IO_fs) :
    STD_streams fs →
    INSTREAM_STR fd is s fs = INSTREAM_STR fd is s fs ⋆ₕ &ₕ (fd ≠ 1 ∧ fd ≠ 2) := by
  intro h
  apply attachPure
  rintro t ⟨r,a,l,g⟩
  exact readNotWrite h ((pureR _ _ _).mp g).2.2.2

/- HOL4: STD_streams fs ⇒
  INSTREAM_STR fd is rest (add_stdout fs s) =
  INSTREAM_STR fd is rest fs -/
theorem INSTREAM_STR_add_stdout (fd : Nat) (is : v) (rest : List char) (fs : IO_fs)
    (s : mlstring) :
    STD_streams fs →
    INSTREAM_STR fd is rest (add_stdout fs s) = INSTREAM_STR fd is rest fs := by
  intro h
  unfold INSTREAM_STR
  by_cases e : fd = 1
  · subst fd
    have a := (modes fs h).1
    simp [get_mode_add_stdo, add_stdout, a]
  · simp only [get_fd_content_add_stdout _ _ _ ⟨h,e⟩,add_stdout,get_mode_add_stdo]

/- HOL4: INSTREAM_STR' fd is input fs F F = INSTREAM_STR fd is input fs -/
theorem INSTREAM_STR'_F_F (fd : Nat) (is : v) (input : List char) (fs : IO_fs) :
    INSTREAM_STR' fd is input fs False False = INSTREAM_STR fd is input fs := by
  simp [INSTREAM_STR',INSTREAM_STR]

/- HOL4: INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie =
  INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie *
  &(∃content pos.
      get_fd_content fs fd = SOME (content,pos) ∧ pos + k ≤ STRLEN content) -/
theorem INSTREAM_STR'_get_fd_content (fd k : Nat) (is : v) (s : List char) (fs : IO_fs)
    (ne ie : Prop) :
    INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie =
    INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie ⋆ₕ
    &ₕ (∃ content pos,
      get_fd_content fs fd = some (content, pos) ∧ pos + k ≤ STRLEN content) := by
  apply attachPure
  rintro t ⟨r,a,l,g⟩
  obtain ⟨_,e,_,_,b,_⟩ := (pureR _ _ _).mp g
  rw [advance] at b
  cases d : get_fd_content fs fd with
  | none => simp [d,OPTION_MAP] at b
  | some u =>
    obtain ⟨c,p⟩ := u
    simp [d,OPTION_MAP,PAIR_MAP,I] at b
    obtain ⟨rfl,b⟩ := b
    refine ⟨_,_,rfl,?_⟩
    simp [e,STRLEN,LENGTH] at *
    omega

/- HOL4: INSTREAM_STR fd is s (forwardFD fs fd k) =
  [HOL4 proof text removed]
  &(∃content pos.
      get_fd_content fs fd = SOME (content,pos) ∧ pos + k ≤ STRLEN content) -/
theorem INSTREAM_STR_get_fd_content (fd k : Nat) (is : v) (s : List char) (fs : IO_fs) :
    INSTREAM_STR fd is s (forwardFD fs fd k) =
    INSTREAM_STR fd is s (forwardFD fs fd k) ⋆ₕ
    &ₕ (∃ content pos,
      get_fd_content fs fd = some (content, pos) ∧ pos + k ≤ STRLEN content) := by
  rw [← INSTREAM_STR'_F_F]
  exact INSTREAM_STR'_get_fd_content ..

/- HOL4: splitlines_at #"\n" s = splitlines s -/
theorem splitlines_at_splitlines (s : List char) :
    splitlines_at (chr '\n') s = splitlines s := by
  rfl

/- HOL4: lines_of_gen #"\n" s = lines_of s -/
theorem lines_of_gen_lines_of (s : mlstring) : lines_of_gen (chr '\n') s = lines_of s := by
  rfl

/- HOL4: INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) =
  INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) *
  &(∃content pos.
      get_fd_content fs fd = SOME (content,pos) ∧ pos + k ≤ STRLEN content) -/
theorem INSTREAM_LINES_get_fd_content (c0 : char) (fd k : Nat) (is : v) (lines : List mlstring)
    (fs : IO_fs) :
    INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) =
    INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) ⋆ₕ
    &ₕ (∃ content pos,
      get_fd_content fs fd = some (content, pos) ∧ pos + k ≤ STRLEN content) := by
  apply attachPure
  rintro t ⟨r,g⟩
  have a := ((pureR _ _ _).mp g).1
  rw [INSTREAM_STR_get_fd_content] at a
  exact ((pureR _ _ _).mp a).2

/- HOL4: STD_streams fs ⇒
  INSTREAM_LINES c0 fd is s fs =
  INSTREAM_LINES c0 fd is s fs * &(fd ≠ 1 ∧ fd ≠ 2) -/
theorem INSTREAM_LINES_fd_neq (c0 : char) (fd : Nat) (is : v) (s : List mlstring) (fs : IO_fs) :
    STD_streams fs →
    INSTREAM_LINES c0 fd is s fs =
    INSTREAM_LINES c0 fd is s fs ⋆ₕ &ₕ (fd ≠ 1 ∧ fd ≠ 2) := by
  intro h
  apply attachPure
  rintro t ⟨r,g⟩
  have a := ((pureR _ _ _).mp g).1
  rw [INSTREAM_STR_fd_neq _ _ _ _ h] at a
  exact ((pureR _ _ _).mp a).2

/- HOL4: STD_streams fs ⇒
  INSTREAM_LINES c0 fd is rest (add_stdout fs s) =
  INSTREAM_LINES c0 fd is rest fs -/
theorem INSTREAM_LINES_add_stdout (c0 : char) (fd : Nat) (is : v) (rest : List mlstring)
    (fs : IO_fs) (s : mlstring) :
    STD_streams fs →
    INSTREAM_LINES c0 fd is rest (add_stdout fs s) = INSTREAM_LINES c0 fd is rest fs := by
  intro h
  simp only [INSTREAM_LINES,INSTREAM_STR_add_stdout _ _ _ _ _ h]

/- HOL4: splitlines_at c0 ls = ln::lns ⇒
   splitlines_at c0 (DROP (SUC (LENGTH ln)) ls) = lns ∧
   ln ≼ ls ∧ (LENGTH ln < LENGTH ls ⇒ ln ++ [c0] ≼ ls) -/
theorem splitlines_at_next (c0 : char) (ls ln : List char) (lns : List (List char)) :
    splitlines_at c0 ls = ln :: lns →
    splitlines_at c0 (DROP (LENGTH ln + 1) ls) = lns ∧
    isPREFIX ln ls ∧ (LENGTH ln < LENGTH ls → isPREFIX (ln ++ [c0]) ls) := by
  intro e
  by_cases h : EXISTS (c0 = ·) ls
  · rw [linesHit _ _ h] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rw [nextDrop,pref]
    refine ⟨rfl,⟨_,(joinParts _ _).symm⟩,fun _ => ?_⟩
    rw [pref,← takeUntilIncl_eq_takeUntil_append c0 ls c0 ⟨h,rfl⟩]
    exact ⟨_,(joinIncl ..).symm⟩
  · rw [linesMiss _ _ h] at e
    split at e
    · contradiction
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rw [show DROP (LENGTH ls + 1) ls = [] from List.drop_eq_nil_of_le (by simp [LENGTH])]
    exact ⟨linesMiss _ [] (by simp [EXISTS]), (pref ..).mpr ⟨[],by simp⟩,fun g => False.elim (Nat.lt_irrefl _ g)⟩

/- HOL4: splitlines_at c0 "" = [] -/
theorem splitlines_at_nil (c0 : char) : splitlines_at c0 [] = [] := by
  exact linesMiss c0 [] (by simp [EXISTS])

/- HOL4: splitlines_at c0 ls = [] ⇔ (ls = []) -/
theorem splitlines_at_eq_nil (c0 : char) (ls : List char) :
    splitlines_at c0 ls = [] ↔ ls = [] := by
  by_cases h : EXISTS (c0 = ·) ls
  · have ne : ls ≠ [] := by rintro rfl; contradiction
    rw [linesHit _ _ h]
    simp [ne]
  · rw [linesMiss _ _ h]
    split <;> simp_all

/- HOL4: lines_of_gen c0 s = [] ⇔ s = «» -/
theorem lines_of_gen_nil (c0 : char) (s : mlstring) :
    lines_of_gen c0 s = [] ↔ s = mlit "" := by
  cases s
  simp [lines_of_gen,MAP,explode_implode,splitlines_at_eq_nil,mlit,lit]

/- HOL4: splitlines_at c0 ls = ln::lns ⇒ FST (SPLITP ($= c0) ls) = ln -/
theorem splitlines_at_CONS_FST_SPLITP (c0 : char) (ls ln : List char) (lns : List (List char)) :
    splitlines_at c0 ls = ln :: lns → (SPLITP (c0 = ·) ls).1 = ln := by
  intro e
  rw [splitEq]
  by_cases h : EXISTS (c0 = ·) ls
  · rw [linesHit _ _ h] at e
    exact (List.cons.inj e).1
  · rw [linesMiss _ _ h] at e
    split at e
    · contradiction
    exact (miss _ _ h).1.trans (List.cons.inj e).1

/- HOL4: !l.
        ~(EXISTS ($= c0) l) ==>
        splitlines_at c0 l = if l = "" then [] else [l] -/
theorem splitlines_at_not_exists2 (c0 : char) :
    ∀ l : List char,
      ¬ EXISTS (c0 = ·) l → splitlines_at c0 l = if l = [] then [] else [l] := by
  exact linesMiss c0

/- HOL4: !t.
        FIELDS ($= c0) (STRING c0 t) = "":: FIELDS ($= c0) t -/
theorem FIELDS_hd_c0 (c0 : char) :
    ∀ t : List char, FIELDS (c0 = ·) (c0 :: t) = [] :: FIELDS (c0 = ·) t := by
  intro t
  rw [FIELDS]
  simp [SPLITP,TL]

/- HOL4: !l.
        SPLITP ($= c0) l =
          (takeUntil ($= c0) l, DROP (LENGTH (takeUntil ($= c0) l)) l) -/
theorem SPLITP_takeUntil_c0 {α : Type} (c0 : α) :
    ∀ l : List α,
      SPLITP (c0 = ·) l = (takeUntil (c0 = ·) l, DROP (LENGTH (takeUntil (c0 = ·) l)) l) := by
  intro l
  rw [splitEq,dropParts]

/- HOL4: !l.
      LENGTH (takeUntil ($= c0) l) < LENGTH l ==>
      FIELDS ($= c0) l =
          takeUntil ($= c0) l ::
            FIELDS ($= c0) (TL (DROP (LENGTH (takeUntil ($= c0) l)) l)) -/
theorem FIELDS_takeUntil_c0 (c0 : char) :
    ∀ l : List char,
      LENGTH (takeUntil (c0 = ·) l) < LENGTH l →
      FIELDS (c0 = ·) l =
        takeUntil (c0 = ·) l ::
          FIELDS (c0 = ·) (TL (DROP (LENGTH (takeUntil (c0 = ·) l)) l)) := by
  intro l h
  rw [fieldsHit _ _ ((LENGTH_takeUntil_exists _ _).mpr h),dropParts,tlEq]
  rfl

/- HOL4: !t.
        splitlines_at c0 (STRING c0 t) = "" :: splitlines_at c0 t -/
theorem splitlines_at_hd_c0 (c0 : char) :
    ∀ t : List char, splitlines_at c0 (c0 :: t) = [] :: splitlines_at c0 t := by
  intro t
  simpa [takeUntil,dropCons] using linesHit c0 (c0 :: t) (Or.inl rfl)

/- HOL4: !l.
        EXISTS ($= c0) l ==>
        splitlines_at c0 l =
          (takeUntil ($= c0) l ::
            splitlines_at c0 (TL (DROP (LENGTH (takeUntil ($= c0) l)) l))) -/
theorem splitlines_at_takeUntil_exists (c0 : char) :
    ∀ l : List char,
      EXISTS (c0 = ·) l →
      splitlines_at c0 l =
        takeUntil (c0 = ·) l ::
          splitlines_at c0 (TL (DROP (LENGTH (takeUntil (c0 = ·) l)) l)) := by
  intro l h
  rw [tlEq,dropParts]
  exact linesHit _ _ h

/- HOL4: !l.
        EXISTS ($= c0) l ==>
        splitlines_at c0 l =
          (takeUntil ($= c0) l ::
            splitlines_at c0 (DROP (SUC (LENGTH (takeUntil ($= c0) l))) l)) -/
theorem splitlines_at_takeUntil_exists2 (c0 : char) :
    ∀ l : List char,
      EXISTS (c0 = ·) l →
      splitlines_at c0 l =
        takeUntil (c0 = ·) l ::
          splitlines_at c0 (DROP (LENGTH (takeUntil (c0 = ·) l) + 1) l) := by
  intro l h
  rw [nextDrop]
  exact linesHit _ _ h

/- HOL4: app (p:'ffi ffi_proj) TextIO_input1_v [is]
     (STDIO fs * INSTREAM_STR fd is s fs)
     (POSTv chv.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         INSTREAM_STR fd is (TL s) (forwardFD fs fd k) *
         & (OPTION_TYPE CHAR (oHD s) chv)) -/
theorem input1_spec_str (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (s : List char) :
    app p TextIO_input1_v [is] (STDIO fs ⋆ₕ INSTREAM_STR fd is s fs)
      (POSTv fun chv => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_STR fd is (TL s) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE CHAR (oHD s) chv)) := by
  apply appCases
  rintro t ⟨i,j,d,u,r,a,l,g⟩
  obtain ⟨buf,rfl,b,m⟩ := (pureR _ _ _).mp g
  refine ⟨_,⟨i,j,d,u,buf⟩,valueWeaken (input1_spec p is fd () fs _ _ _ b m) ?_⟩
  intro v t z
  cases a with
  | cons x xs =>
    obtain ⟨i,j,d,h,buf⟩ := z
    obtain ⟨val,io⟩ := (pureL _ _ _).mp h
    refine ⟨0,?_⟩
    simp only [forwardFD_0]
    apply (pureR _ _ _).mpr
    refine ⟨⟨i,j,d,io,r ++ [x],xs,l,(pureR _ _ _).mpr ⟨buf,rfl,?_,m⟩⟩,?_⟩
    · simpa [TL,LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
    · change OPTION_TYPE CHAR (some (CHR (w2n (n2w (ORD x) : word8)))) v at val
      rw [byteChar] at val
      exact val
  | nil =>
    simp only [MAP,List.map_nil,List.nil_append,LENGTH,List.length_nil,Nat.add_zero] at z b
    cases l with
    | nil =>
      rw [if_pos (by simp)] at z
      obtain ⟨i,j,d,h,buf⟩ := z
      obtain ⟨val,io⟩ := (pureL _ _ _).mp h
      rw [STDIO_bumpFD,forwardFD_0] at io
      refine ⟨0,?_⟩
      simp only [forwardFD_0]
      exact (pureR _ _ _).mpr ⟨⟨i,j,d,io,r,[],[],(pureR _ _ _).mpr ⟨buf,rfl,b,m⟩⟩,val⟩
    | cons x xs =>
      rw [if_neg (by simp)] at z
      obtain ⟨buf',z⟩ := z
      obtain ⟨⟨i,j,d,h,a⟩,eq,le⟩ := (pureR _ _ _).mp z
      obtain ⟨val,io⟩ := (pureL _ _ _).mp h
      rw [elRead] at val
      rw [STDIO_bumpFD] at io
      let n := LENGTH buf'
      let tail := xs
      have e : buf' = MAP (n2w ∘ ORD) (tail.take n) := by
        have f := fromRead (r := r ++ [x]) (s := xs) (n := n)
        simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at f
        rw [← f]
        exact eq
      have ne : (tail.take n).length = n := by
        simp only [LENGTH,STRLEN,List.length_append,List.length_cons] at le
        rw [List.length_take,Nat.min_eq_left]
        unfold n tail LENGTH
        
        omega
      have a' : INSTREAM_BUFFERED_FD (MAP (n2w ∘ ORD) (tail.take n)) fd is j := e ▸ a
      refine ⟨n+1,(pureR _ _ _).mpr ⟨⟨i,j,d,io,r ++ [x],tail.take n,tail.drop n,
        (pureR _ _ _).mpr ⟨a',(List.take_append_drop ..).symm,?_,?_⟩⟩,val⟩⟩
      · rw [forwardRead b]
        simp [LENGTH,ne,TL,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · rw [get_mode_forwardFD,m]

/- HOL4: app (p:'ffi ffi_proj) TextIO_peekChar_v [is]
     (STDIO fs * INSTREAM_STR fd is s fs)
     (POSTv chv.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         & (OPTION_TYPE CHAR (oHD s) chv)) -/
theorem peekChar_spec_str (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (s : List char) :
    app p TextIO_peekChar_v [is] (STDIO fs ⋆ₕ INSTREAM_STR fd is s fs)
      (POSTv fun chv => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_STR fd is s (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE CHAR (oHD s) chv)) := by
  apply appCases
  rintro t ⟨i,j,d,u,r,a,l,g⟩
  obtain ⟨buf,rfl,b,m⟩ := (pureR _ _ _).mp g
  refine ⟨_,⟨i,j,d,u,buf⟩,valueWeaken (peekChar_spec p is fd () fs _ _ _ b m) ?_⟩
  intro v t z
  cases a with
  | cons x xs =>
    obtain ⟨i,j,d,h,buf⟩ := z
    obtain ⟨val,io⟩ := (pureL _ _ _).mp h
    refine ⟨0,?_⟩
    simp only [forwardFD_0]
    apply (pureR _ _ _).mpr
    refine ⟨⟨i,j,d,io,r,x::xs,l,(pureR _ _ _).mpr ⟨buf,rfl,?_,m⟩⟩,?_⟩
    · simpa [TL,LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
    · change OPTION_TYPE CHAR (some (CHR (w2n (n2w (ORD x) : word8)))) v at val
      rw [byteChar] at val
      exact val
  | nil =>
    simp only [MAP,List.map_nil,List.nil_append,LENGTH,List.length_nil,Nat.add_zero] at z b
    cases l with
    | nil =>
      rw [if_pos (by simp)] at z
      obtain ⟨i,j,d,h,buf⟩ := z
      obtain ⟨val,io⟩ := (pureL _ _ _).mp h
      rw [STDIO_bumpFD,forwardFD_0] at io
      refine ⟨0,?_⟩
      simp only [forwardFD_0]
      exact (pureR _ _ _).mpr ⟨⟨i,j,d,io,r,[],[],(pureR _ _ _).mpr ⟨buf,rfl,b,m⟩⟩,val⟩
    | cons x xs =>
      rw [if_neg (by simp)] at z
      obtain ⟨buf',z⟩ := z
      obtain ⟨⟨i,j,d,h,a⟩,eq,le⟩ := (pureR _ _ _).mp z
      obtain ⟨val,io⟩ := (pureL _ _ _).mp h
      rw [elRead] at val
      rw [STDIO_bumpFD] at io
      let n := LENGTH buf'
      let tail := x :: xs
      have e : buf' = MAP (n2w ∘ ORD) (tail.take n) := by
        rw [fromRead] at eq
        exact eq
      have ne : (tail.take n).length = n := by
        simp only [LENGTH,STRLEN,List.length_append,List.length_cons] at le
        rw [List.length_take,Nat.min_eq_left]
        unfold n tail LENGTH
        simp only [List.length_cons] at *
        omega
      have a' : INSTREAM_BUFFERED_FD (MAP (n2w ∘ ORD) (tail.take n)) fd is j := e ▸ a
      refine ⟨n,(pureR _ _ _).mpr ⟨⟨i,j,d,io,r,tail.take n,tail.drop n,
        (pureR _ _ _).mpr ⟨a',(List.take_append_drop ..).symm,?_,?_⟩⟩,val⟩⟩
      · rw [forwardRead b]
        simp [LENGTH,ne,TL,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · rw [get_mode_forwardFD,m]

/- HOL4: app (p:'ffi ffi_proj) TextIO_peekChar_v [is]
     (STDIO fs * INSTREAM_LINES c0 fd is s fs)
     (POSTv chv.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         & (OPTION_TYPE CHAR (case s of [] => NONE | (l::ls) => oHD (explode l ++ [c0])) chv)) -/
theorem peekChar_spec_lines (p : ffi_proj φ) (is : v) (fs : IO_fs) (c0 : char) (fd : Nat)
    (s : List mlstring) :
    app p TextIO_peekChar_v [is] (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is s fs)
      (POSTv fun chv => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES c0 fd is s (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE CHAR
          (match s with
            | [] => none
            | l :: _ => oHD (explode l ++ [c0])) chv)) := by
  apply appCases
  rintro t ⟨i,j,d,a,l,b⟩
  obtain ⟨ys0,rfl⟩ := (pureR _ _ _).mp b
  refine ⟨_,⟨i,j,d,a,ys0⟩,valueWeaken (peekChar_spec_str p is fs fd l) ?_⟩
  rintro v t ⟨k,g⟩
  obtain ⟨u,m⟩ := (pureR _ _ _).mp g
  refine ⟨k,(pureR _ _ _).mpr ⟨toLines c0 _ u,?_⟩⟩
  obtain ⟨x,r,rfl,h,e⟩ := splitText c0 l
  rw [lineDesc _ _ _ e h]
  cases x with
  | nil =>
    cases r with
    | nil => exact m
    | cons y ys =>
      have a : y = c0 := h (by simp)
      subst y
      simpa [strcat,concat,MAP,FLAT,strlit,chr_to_str,explode_implode] using m
  | cons y ys =>
    simp [strcat,concat,MAP,FLAT,strlit,chr_to_str,explode_implode,oHD] at *
    exact m

/- HOL4: stdin_content fs = SOME text ∧
  NUM bsize bsizev ⇒
  app (p:'ffi ffi_proj) TextIO_openStdInSetBufferSize_v [bsizev]
     (STDIO fs)
     (POSTv is. STDIO fs * INSTREAM_STR 0 is text fs) -/
theorem openStdInSetBufferSize_spec_str (p : ffi_proj φ) (fs : IO_fs) (text : List char)
    (bsize : Nat) (bsizev : v) :
    stdin_content fs = some text ∧ NUM bsize bsizev →
    app p TextIO_openStdInSetBufferSize_v [bsizev] (STDIO fs)
      (POSTv fun is => STDIO fs ⋆ₕ INSTREAM_STR 0 is text fs) := by
  rintro ⟨h,g⟩
  exact valueWeaken (openStdInSetBufferSize_STDIO_spec p bsize bsizev fs g) (fun _ => startStdin h)

/- HOL4: stdin_content fs = SOME text ∧
  UNIT_TYPE () uv ⇒
  app (p:'ffi ffi_proj) TextIO_openStdIn_v [uv]
     (STDIO fs)
     (POSTv is. STDIO fs * INSTREAM_STR 0 is text fs) -/
theorem openStdIn_spec_str (p : ffi_proj φ) (fs : IO_fs) (text : List char) (uv : v) :
    stdin_content fs = some text ∧ UNIT_TYPE () uv →
    app p TextIO_openStdIn_v [uv] (STDIO fs)
      (POSTv fun is => STDIO fs ⋆ₕ INSTREAM_STR 0 is text fs) := by
  rintro ⟨h,g⟩
  exact valueWeaken (openStdIn_STDIO_spec p uv fs g) (fun _ => startStdin h)

/- HOL4: FILENAME s sv /\ NUM bsize bsizev /\ hasFreeFD fs /\
  file_content fs s = SOME text ==>
  app (p:'ffi ffi_proj) TextIO_openInSetBufferSize_v [sv;bsizev]
     (STDIO fs)
     (POSTv is.
        [HOL4 proof text removed]
        INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0)) -/
theorem openInSetBufferSize_spec_str (p : ffi_proj φ) (s : mlstring) (sv : v) (bsize : Nat)
    (bsizev : v) (fs : IO_fs) (text : List char) :
    FILENAME s sv ∧ NUM bsize bsizev ∧ hasFreeFD fs ∧ file_content fs s = some text →
    app p TextIO_openInSetBufferSize_v [sv, bsizev] (STDIO fs)
      (POSTv fun is =>
        STDIO (openFileFS s fs ReadMode 0) ⋆ₕ
        INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0)) := by
  rintro ⟨h,b,g,e⟩
  have a := get_fd_content_openFileFS_nextFD fs s text _ ReadMode 0 ⟨e,g,rfl⟩
  have m := get_mode_openFileFS_nextFD fs s text _ ReadMode 0 ⟨e,g,rfl⟩
  apply cfApp.app_weaken _ _ _ _ _ _ (openInSetBufferSize_STDIO_spec p s sv bsize bsizev fs ⟨h,b,g⟩)
  intro r t u
  cases r with
  | Val v =>
    obtain ⟨i,j,d,w,z⟩ := u
    exact startStr a m t ⟨i,j,d,((pureL _ _ _).mp w).2,z⟩
  | Exn v =>
    have ne := ((pureL _ _ _).mp u).1.2
    unfold file_content at e
    split at e
    · contradiction
    · exact False.elim (ne ⟨_,by assumption⟩)
  | _ => exact u

/- HOL4: FILENAME s sv /\ hasFreeFD fs /\ file_content fs s = SOME text ==>
  app (p:'ffi ffi_proj) TextIO_openIn_v [sv]
     (STDIO fs)
     (POSTv is.
        [HOL4 proof text removed]
        INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0)) -/
theorem openIn_spec_str (p : ffi_proj φ) (s : mlstring) (sv : v) (fs : IO_fs)
    (text : List char) :
    FILENAME s sv ∧ hasFreeFD fs ∧ file_content fs s = some text →
    app p TextIO_openIn_v [sv] (STDIO fs)
      (POSTv fun is =>
        STDIO (openFileFS s fs ReadMode 0) ⋆ₕ
        INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0)) := by
  rintro ⟨h,g,e⟩
  have a := get_fd_content_openFileFS_nextFD fs s text _ ReadMode 0 ⟨e,g,rfl⟩
  have m := get_mode_openFileFS_nextFD fs s text _ ReadMode 0 ⟨e,g,rfl⟩
  apply cfApp.app_weaken _ _ _ _ _ _ (openIn_STDIO_spec p s sv fs ⟨h,g⟩)
  intro r t u
  cases r with
  | Val v =>
    obtain ⟨i,j,d,w,z⟩ := u
    exact startStr a m t ⟨i,j,d,((pureL _ _ _).mp w).2,z⟩
  | Exn v =>
    have ne := ((pureL _ _ _).mp u).1.2
    unfold file_content at e
    split at e
    · contradiction
    · exact False.elim (ne ⟨_,by assumption⟩)
  | _ => exact u

/- HOL4: fd >= 3 /\ fd <= fs.maxFD ⇒
   app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
     (STDIO fs * INSTREAM_STR fd is text fs)
     (POSTve
        (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
             STDIO (fs with infds updated_by ADELKEY fd))
        (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * STDIO fs)) -/
theorem closeIn_spec_str (p : ffi_proj φ) (is : v) (fd : Nat) (text : List char) (fs : IO_fs) :
    fd ≥ 3 ∧ fd ≤ fs.maxFD →
    app p TextIO_closeIn_v [is] (STDIO fs ⋆ₕ INSTREAM_STR fd is text fs)
      (POSTve
        (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
          STDIO { fs with infds := ADELKEY fd fs.infds })
        (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ STDIO fs)) := by
  intro h
  apply appCases
  rintro t ⟨i,j,e,a,r,b,l,g⟩
  exact ⟨_,⟨i,j,e,a,((pureR _ _ _).mp g).1⟩,closeIn_STDIO_spec p is _ fd fs h⟩

/- HOL4: toString h = implode (STRING h "") -/
theorem toString_STRING (h : char) : chr_to_str h = implode [h] := by
  rfl

/- HOL4: EVERY ($~ o f) xs ∧ xs ≠ [] ⇒ TOKENS f xs = [xs] -/
theorem TOKENS_EQ_SING (f : char → Prop) (xs : List char) :
    EVERY (Not ∘ f) xs ∧ xs ≠ [] → TOKENS f xs = [xs] := by
  rintro ⟨h,g⟩
  obtain ⟨a,b⟩ := miss _ _ ((noHit ..).mp h)
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [TOKENS]
    simp [splitEq,a,b,TOKENS]

/- HOL4: f x ⇒ TOKENS f (x::xs) = TOKENS f xs -/
theorem TOKENS_CONS (f : char → Prop) (x : char) (xs : List char) :
    f x → TOKENS f (x :: xs) = TOKENS f xs := by
  intro h
  rw [TOKENS]
  simp [SPLITP,h,TL]

/- HOL4: stdin_content fs = SOME text ∧
  NUM bsize bsizev ⇒
  app (p:'ffi ffi_proj) TextIO_openStdInSetBufferSize_v [bsizev]
     (STDIO fs)
     (POSTv is. STDIO fs * INSTREAM_LINES c0 0 is (lines_of_gen c0 (implode text)) fs) -/
theorem openStdInSetBufferSize_spec_lines (p : ffi_proj φ) (fs : IO_fs) (text : List char)
    (bsize : Nat) (bsizev : v) (c0 : char) :
    stdin_content fs = some text ∧ NUM bsize bsizev →
    app p TextIO_openStdInSetBufferSize_v [bsizev] (STDIO fs)
      (POSTv fun is => STDIO fs ⋆ₕ
        INSTREAM_LINES c0 0 is (lines_of_gen c0 (implode text)) fs) := by
  intro h
  exact valueWeaken (openStdInSetBufferSize_spec_str p fs text bsize bsizev h) (fun _ => toLines c0)

/- HOL4: stdin_content fs = SOME text ∧
  UNIT_TYPE () uv ⇒
  app (p:'ffi ffi_proj) TextIO_openStdIn_v [uv]
     (STDIO fs)
     (POSTv is. STDIO fs * INSTREAM_LINES c0 0 is (lines_of_gen c0 (implode text)) fs) -/
theorem openStdIn_spec_lines (p : ffi_proj φ) (fs : IO_fs) (text : List char) (uv : v)
    (c0 : char) :
    stdin_content fs = some text ∧ UNIT_TYPE () uv →
    app p TextIO_openStdIn_v [uv] (STDIO fs)
      (POSTv fun is => STDIO fs ⋆ₕ
        INSTREAM_LINES c0 0 is (lines_of_gen c0 (implode text)) fs) := by
  intro h
  exact valueWeaken (openStdIn_spec_str p fs text uv h) (fun _ => toLines c0)

/- HOL4: all_lines_file_gen #"\n" fs f =
  all_lines_file fs f -/
theorem all_lines_file_gen_all_lines_file (fs : IO_fs) (f : mlstring) :
    all_lines_file_gen (chr '\n') fs f = all_lines_file fs f := by
  rfl

/- HOL4: file_content fs fname = SOME s ⇒
  all_lines_file_gen c0 fs fname = lines_of_gen c0 (implode s) -/
theorem all_lines_file_gen_lines_of_gen (fs : IO_fs) (fname : mlstring) (s : List char)
    (c0 : char) :
    file_content fs fname = some s →
    all_lines_file_gen c0 fs fname = lines_of_gen c0 (implode s) := by
  unfold file_content
  cases e : ALOOKUP fs.files fname <;> simp [all_lines_file_gen,all_lines_inode_gen,e,THE]
  intro h
  rw [h]

/- HOL4: FILENAME s sv /\ NUM bsize bsizev /\ hasFreeFD fs /\ inFS_fname fs s ==>
  app (p:'ffi ffi_proj) TextIO_openInSetBufferSize_v [sv;bsizev]
     (STDIO fs)
     (POSTv is.
        [HOL4 proof text removed]
        INSTREAM_LINES c0 (nextFD fs) is (all_lines_file_gen c0 fs s)
          (openFileFS s fs ReadMode 0)) -/
theorem openInSetBufferSize_spec_lines (p : ffi_proj φ) (s : mlstring) (sv : v) (bsize : Nat)
    (bsizev : v) (fs : IO_fs) (c0 : char) :
    FILENAME s sv ∧ NUM bsize bsizev ∧ hasFreeFD fs ∧ inFS_fname fs s →
    app p TextIO_openInSetBufferSize_v [sv, bsizev] (STDIO fs)
      (POSTv fun is =>
        STDIO (openFileFS s fs ReadMode 0) ⋆ₕ
        INSTREAM_LINES c0 (nextFD fs) is (all_lines_file_gen c0 fs s)
          (openFileFS s fs ReadMode 0)) := by
  rintro ⟨h,b,g,e⟩
  apply appIntro (b := consistentFS fs) (by
    intro t a
    rw [STDIO_consistentFS] at a
    exact ((pureR _ _ _).mp a).2)
  intro d
  obtain ⟨text,k⟩ := contentSome fs s ⟨e,d⟩
  rw [all_lines_file_gen_lines_of_gen fs s text c0 k]
  exact valueWeaken (openInSetBufferSize_spec_str p s sv bsize bsizev fs text ⟨h,b,g,k⟩)
    (fun _ => toLines c0)

/- HOL4: FILENAME s sv /\ hasFreeFD fs /\ inFS_fname fs s ==>
  app (p:'ffi ffi_proj) TextIO_openIn_v [sv]
     (STDIO fs)
     (POSTv is.
        [HOL4 proof text removed]
        INSTREAM_LINES c0 (nextFD fs) is (all_lines_file_gen c0 fs s)
          (openFileFS s fs ReadMode 0)) -/
theorem openIn_spec_lines (p : ffi_proj φ) (s : mlstring) (sv : v) (fs : IO_fs) (c0 : char) :
    FILENAME s sv ∧ hasFreeFD fs ∧ inFS_fname fs s →
    app p TextIO_openIn_v [sv] (STDIO fs)
      (POSTv fun is =>
        STDIO (openFileFS s fs ReadMode 0) ⋆ₕ
        INSTREAM_LINES c0 (nextFD fs) is (all_lines_file_gen c0 fs s)
          (openFileFS s fs ReadMode 0)) := by
  rintro ⟨h,g,e⟩
  apply appIntro (b := consistentFS fs) (by
    intro t a
    rw [STDIO_consistentFS] at a
    exact ((pureR _ _ _).mp a).2)
  intro d
  obtain ⟨text,k⟩ := contentSome fs s ⟨e,d⟩
  rw [all_lines_file_gen_lines_of_gen fs s text c0 k]
  exact valueWeaken (openIn_spec_str p s sv fs text ⟨h,g,k⟩)
    (fun _ => toLines c0)

/- HOL4: fd >= 3 /\ fd <= fs.maxFD ⇒
   app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
     (POSTve
        (\u. &(UNIT_TYPE () u /\ validFileFD fd fs.infds) *
             STDIO (fs with infds updated_by ADELKEY fd))
        (\e. &(InvalidFD_exn e /\ ¬ validFileFD fd fs.infds) * STDIO fs)) -/
theorem closeIn_spec_lines (p : ffi_proj φ) (is : v) (c0 : char) (fd : Nat)
    (lines : List mlstring) (fs : IO_fs) :
    fd ≥ 3 ∧ fd ≤ fs.maxFD →
    app p TextIO_closeIn_v [is] (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTve
        (fun u => &ₕ (UNIT_TYPE () u ∧ validFileFD fd fs.infds) ⋆ₕ
          STDIO { fs with infds := ADELKEY fd fs.infds })
        (fun e => &ₕ (InvalidFD_exn e ∧ ¬ validFileFD fd fs.infds) ⋆ₕ STDIO fs)) := by
  intro h
  apply appCases
  rintro t ⟨i,j,e,a,r,g⟩
  exact ⟨_,⟨i,j,e,a,((pureR _ _ _).mp g).1⟩,closeIn_spec_str p is fd r fs h⟩

/- HOL4: !input.
    ?to_read text.
      input = to_read ++ text /\
      ((text ≠ "" ⇒ HD text = c0) ∧ EVERY (λc. c ≠ c0) to_read) -/
theorem split_exists (c0 : char) :
    ∀ input : List char, ∃ to_read text : List char,
      input = to_read ++ text ∧
      ((text ≠ [] → HD text = c0) ∧ EVERY (fun c => c ≠ c0) to_read) := by
  exact splitText c0

/- HOL4: ∀fs fd c off x.
  get_fd_content fs fd = SOME (c,off)
  ∧ STRLEN c = off + x
  ⇒ forwardFD fs fd x = fastForwardFD fs fd -/
theorem fastForwardFD_eq_forwardFD :
    ∀ (fs : IO_fs) (fd : Nat) (c : List char) (off x : Nat),
      get_fd_content fs fd = some (c, off) ∧ STRLEN c = off + x →
      forwardFD fs fd x = fastForwardFD fs fd := by
  rintro fs fd c off x ⟨h,e⟩
  rw [fastAsForward,h]
  simp [show LENGTH c = off + x from e]

/- HOL4: ∀fs n. MAP FST (fastForwardFD fs n).infds = MAP FST fs.infds -/
theorem fastForwardFD_same_infds :
    ∀ (fs : IO_fs) (n : Nat),
      MAP Prod.fst (fastForwardFD fs n).infds = MAP Prod.fst fs.infds := by
  intro fs n
  rw [fastAsForward]
  exact keysUpdate ..

/- HOL4: STDIO (forwardFD fs fd x) * INSTREAM_STR fd is "" (forwardFD fs fd x) ==>>
  STDIO (fastForwardFD fs fd) * INSTREAM_STR fd is "" (fastForwardFD fs fd) * GC -/
theorem INSTREAM_STR_fastForwardFD (fs : IO_fs) (fd x : Nat) (is : v) :
    STDIO (forwardFD fs fd x) ⋆ₕ INSTREAM_STR fd is [] (forwardFD fs fd x) ⟹ₕ
    STDIO (fastForwardFD fs fd) ⋆ₕ INSTREAM_STR fd is [] (fastForwardFD fs fd) ⋆ₕ GC := by
  intro t h
  have ⟨i,j,_,_,a⟩ := h
  rw [← finishPos a]
  exact addGC _ t h

/- HOL4: STDIO (forwardFD fs fd x) * INSTREAM_LINES c0 fd is [] (forwardFD fs fd x) ==>>
  STDIO (fastForwardFD fs fd) * INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) * GC -/
theorem INSTREAM_LINES_fastForwardFD (fs : IO_fs) (c0 : char) (fd x : Nat) (is : v) :
    STDIO (forwardFD fs fd x) ⋆ₕ INSTREAM_LINES c0 fd is [] (forwardFD fs fd x) ⟹ₕ
    STDIO (fastForwardFD fs fd) ⋆ₕ INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) ⋆ₕ GC := by
  intro t h
  have ⟨i,j,_,_,r,a⟩ := h
  obtain ⟨b,g⟩ := (pureR _ _ _).mp a
  have e := (lines_of_gen_nil ..).mp g
  change implode r = implode [] at e
  cases e
  rw [← finishPos b]
  exact addGC _ t h

/- HOL4: ∀c wl i j.
    i ≤ j ∧ j ≤ LENGTH wl ⇒
    find_surplus_fun c wl i j =
      let k = i + LENGTH (FST (SPLITP (λw. w = char_to_word8 c)
        (DROP i (TAKE j wl)))) in
      if k = j then NONE else SOME k -/
theorem find_surplus_fun_scanEq :
    ∀ (c : char) (wl : List word8) (i j : Nat),
      i ≤ j ∧ j ≤ LENGTH wl →
      find_surplus_fun c wl i j =
        let k := i + LENGTH (SPLITP (fun w => w = char_to_word8 c) (DROP i (TAKE j wl))).1
        if k = j then none else some k := by
  intro c l i j h
  suffices ∀ n r, j - r = n → r ≤ j →
      find_surplus_fun c l r j =
      (let k := r + LENGTH (SPLITP (fun w => w = char_to_word8 c) (DROP r (TAKE j l))).1
       if k = j then none else some k) from this _ i rfl h.1
  unfold LENGTH at h
  intro n
  induction n with
  | zero =>
    intro r e b
    have a : r = j := by omega
    subst r
    rw [find_surplus_fun,dif_pos (by omega)]
    simp [DROP,TAKE,List.drop_take,SPLITP,LENGTH]
  | succ n ih =>
    intro r e b
    have a : r < (l.take j).length := by simp; omega
    have u : r < l.length := by omega
    have d : DROP r (TAKE j l) = EL r l :: DROP (r+1) (TAKE j l) := by
      unfold DROP TAKE
      rw [List.drop_eq_getElem_cons a,List.getElem_take,indexEl _ _ u]
    rw [find_surplus_fun,dif_neg (by unfold LENGTH; omega),d,SPLITP]
    by_cases g : ORD c = w2n (EL r l)
    · have y : EL r l = char_to_word8 c := by
        unfold char_to_word8
        rw [g]
        apply BitVec.eq_of_toNat_eq
        simp
      rw [if_pos g,if_pos y]
      simp [LENGTH,show r ≠ j by omega]
    · have y : EL r l ≠ char_to_word8 c := by
        intro q
        apply g
        rw [q]
        unfold char_to_word8 n2w w2n
        rw [BitVec.toNat_ofNat,Aux.dimindex_8]
        exact (Nat.mod_eq_of_lt c.val.isLt).symm
      rw [if_neg g,if_neg y,ih (r+1) (by omega) (by omega)]
      simp [LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/- HOL4: loc ~~>> W8array bcontent = W8ARRAY (Loc T loc) bcontent -/
theorem to_W8ARRAY (loc : Nat) (bcontent : List word8) :
    cell loc (W8array bcontent) = W8ARRAY (Loc True loc) bcontent := by
  funext t
  apply propext
  constructor
  · intro h
    exact ⟨loc,(pureL _ _ _).mpr ⟨rfl,h⟩⟩
  · rintro ⟨l,h⟩
    obtain ⟨e,g⟩ := (pureL _ _ _).mp h
    cases e
    exact g

/- HOL4: CHAR c cv ∧ NUM i iv ∧ NUM j jv ∧ i ≤ j ∧ j ≤ LENGTH wl ∧ av = Loc T a
  ⇒
  app (p:'ffi ffi_proj) TextIO_find_surplus_v [cv; av; iv; jv]
    (a ~~>> W8array wl)
    (POSTv retv.
        a ~~>> W8array wl *
        & (OPTION_TYPE NUM (find_surplus_fun c wl i j) retv)) -/
theorem find_surplus (p : ffi_proj φ) (c : char) (cv av iv jv : v) (i j a : Nat)
    (wl : List word8) :
    CHAR c cv ∧ NUM i iv ∧ NUM j jv ∧ i ≤ j ∧ j ≤ LENGTH wl ∧ av = Loc True a →
    app p TextIO_find_surplus_v [cv, av, iv, jv] (cell a (W8array wl))
      (POSTv fun retv => cell a (W8array wl) ⋆ₕ
        &ₕ (OPTION_TYPE NUM (find_surplus_fun c wl i j) retv)) := by
  rintro ⟨hc,hi,hj,le,bd,rfl⟩
  rw [show cv = Litv (ast.Char c) from hc,show iv = ml_translator.NUM_v i from hi,
    show jv = ml_translator.NUM_v j from hj]
  have cellEq : W8ARRAY (Loc True a) wl = cell a (W8array wl) := by
    funext t
    apply propext
    constructor
    · rintro ⟨b,z⟩
      obtain ⟨e,h⟩ := (pureL _ _ _).mp z
      cases e
      exact h
    · exact fun h => ⟨a,(pureL _ _ _).mpr ⟨rfl,h⟩⟩
  have hs := scanBytes p wl (Loc True a) i j c le bd
  rw [cellEq] at hs
  apply valueWeaken hs
  intro y t h
  obtain ⟨e,u⟩ := (pureL _ _ _).mp h
  refine (pureR _ _ _).mpr ⟨u,?_⟩
  rw [find_surplus_fun_scanEq c wl i j ⟨le,bd⟩]
  by_cases g : j ≤ i
  · obtain rfl := Nat.le_antisymm le g
    simpa [stopAt,DROP,TAKE,List.drop_take,SPLITP,LENGTH] using e
  · simpa only [stopAt,if_neg g] using e

/- HOL4: ∀c bcontent r w.
    w ≤ LENGTH bcontent ∧ r ≤ w ∧
    (∀i. r ≤ i ∧ i < w ⇒ w2n (EL i bcontent) ≠ ORD c) ⇒
    find_surplus_fun c bcontent r w = NONE -/
theorem ind_surplus_fun_eq_NONE :
    ∀ (c : char) (bcontent : List word8) (r w : Nat),
      w ≤ LENGTH bcontent ∧ r ≤ w ∧
      (∀ i, r ≤ i ∧ i < w → w2n (EL i bcontent) ≠ ORD c) →
      find_surplus_fun c bcontent r w = none := by
  intro c l r w h
  suffices ∀ n i, w - i = n → i ≤ w → r ≤ i → find_surplus_fun c l i w = none from
    this _ r rfl h.2.1 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i e a b
    rw [find_surplus_fun,dif_pos (by omega)]
  | succ n ih =>
    intro i e a b
    rw [find_surplus_fun,dif_neg (by omega),if_neg (Ne.symm (h.2.2 i ⟨b,by omega⟩))]
    exact ih _ (by omega) (by omega) (by omega)

/- HOL4: ∀c bcontent r w.
    w ≤ LENGTH bcontent ∧ r ≤ j ∧ j < LENGTH bcontent ∧
    w2n (EL j bcontent) = ORD c ∧ r < w ∧ j < w ∧
    (∀i. r ≤ i ∧ i < j ⇒ w2n (EL i bcontent) ≠ ORD c) ⇒
    find_surplus_fun c bcontent r w = SOME j -/
theorem ind_surplus_fun_eq_SOME (j : Nat) :
    ∀ (c : char) (bcontent : List word8) (r w : Nat),
      w ≤ LENGTH bcontent ∧ r ≤ j ∧ j < LENGTH bcontent ∧
      w2n (EL j bcontent) = ORD c ∧ r < w ∧ j < w ∧
      (∀ i, r ≤ i ∧ i < j → w2n (EL i bcontent) ≠ ORD c) →
      find_surplus_fun c bcontent r w = some j := by
  intro c l r w h
  suffices ∀ n i, j - i = n → i ≤ j → r ≤ i → find_surplus_fun c l i w = some j from
    this _ r rfl h.2.1 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i e a b
    rw [show i = j by omega,find_surplus_fun,dif_neg (by omega),if_pos h.2.2.2.1.symm]
  | succ n ih =>
    intro i e a b
    rw [find_surplus_fun,dif_neg (by omega),if_neg (Ne.symm (h.2.2.2.2.2.2 i ⟨b,by omega⟩))]
    exact ih _ (by omega) (by omega) (by omega)

/- HOL4: CHAR c cv ∧ EVERY (λw. w2n w ≠ ORD c) bactive
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputUntil_1_v [is; cv]
    (INSTREAM_BUFFERED_FD bactive fd is)
    (POSTv retv.
        INSTREAM_BUFFERED_FD [] fd is *
        & (SUM_TYPE STRING_TYPE STRING_TYPE
             (INL (implode (MAP (CHR o w2n) bactive))) retv)) -/
theorem inputUntil_1_not_found (p : ffi_proj φ) (c : char) (cv is : v) (bactive : List word8)
    (fd : Nat) :
    CHAR c cv ∧ EVERY (fun w => w2n w ≠ ORD c) bactive →
    app p TextIO_inputUntil_1_v [is, cv] (INSTREAM_BUFFERED_FD bactive fd is)
      (POSTv fun retv =>
        INSTREAM_BUFFERED_FD [] fd is ⋆ₕ
        &ₕ (SUM_TYPE STRING_TYPE STRING_TYPE
          (Sum.inl (implode (MAP (CHR ∘ w2n) bactive))) retv)) := by
  rintro ⟨hc,ha⟩
  rw [show cv = Litv (ast.Char c) from hc]
  apply appCases
  rintro t ⟨rr,r,wr,w,b,xs,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  obtain ⟨a,u,hx,lo,hi,bd,hw,hr⟩ := (instream_buffered_inv_alt ..).mp inv
  obtain ⟨_,_,_,_,_,wb,le,len,_,eq⟩ := inv
  have cut : DROP r (TAKE w xs) = bactive := by
    rw [DROP_TAKE,← eq]
  have k : stopAt c xs r w = w := by
    have miss := bytesBefore c bactive [] ha
    simp [SPLITP] at miss
    unfold stopAt
    rw [cut,miss]
    split <;> simp only [LENGTH] at len <;> omega
  refine ⟨_,z,valueWeaken (untilStep p f rr wr b r w xs c none w rfl le wb le (Nat.le_refl _)
    (by simp [k])) ?_⟩
  intro y t h
  obtain ⟨g,j⟩ := (pureL _ _ _).mp h
  rw [← eq] at g
  have inv' : instream_buffered_inv w w xs [] := by
    apply (instream_buffered_inv_alt ..).mpr
    exact ⟨a ++ bactive,u,by simpa using hx,lo,hi,by simp [LENGTH] at *; omega,by simpa using hw,hw⟩
  exact (pureR _ _ _).mpr ⟨⟨rr,w,wr,w,b,xs,f,unpackCells.mpr ⟨⟨rfl,st,inv'⟩,j⟩⟩,g⟩

/- HOL4: TAKE (LENGTH xs + 1) (xs ++ y::ys) = xs ++ [y] -/
theorem TAKE_LENGTH_ADD1 {α : Type} (xs : List α) (y : α) (ys : List α) :
    TAKE (LENGTH xs + 1) (xs ++ y :: ys) = xs ++ [y] := by
  exact List.take_length_add_append 1

/- HOL4: CHAR c cv ∧ EVERY (λw. w2n w ≠ ORD c) bs1
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputUntil_1_v [is; cv]
    (INSTREAM_BUFFERED_FD (bs1 ++ (n2w (ORD c))::bs2) fd is)
    (POSTv retv.
        INSTREAM_BUFFERED_FD bs2 fd is *
        & (SUM_TYPE STRING_TYPE STRING_TYPE
             (INR (implode (MAP (CHR o w2n) bs1 ++ [c]))) retv)) -/
theorem inputUntil_1_found (p : ffi_proj φ) (c : char) (cv is : v) (bs1 bs2 : List word8)
    (fd : Nat) :
    CHAR c cv ∧ EVERY (fun w => w2n w ≠ ORD c) bs1 →
    app p TextIO_inputUntil_1_v [is, cv]
      (INSTREAM_BUFFERED_FD (bs1 ++ n2w (ORD c) :: bs2) fd is)
      (POSTv fun retv =>
        INSTREAM_BUFFERED_FD bs2 fd is ⋆ₕ
        &ₕ (SUM_TYPE STRING_TYPE STRING_TYPE
          (Sum.inr (implode (MAP (CHR ∘ w2n) bs1 ++ [c]))) retv)) := by
  rintro ⟨hc,ha⟩
  rw [show cv = Litv (ast.Char c) from hc]
  apply appCases
  rintro t ⟨rr,r,wr,w,b,xs,f,h⟩
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp h
  obtain ⟨a,u,hx,lo,hi,bd,hw,hr⟩ := (instream_buffered_inv_alt ..).mp inv
  obtain ⟨_,_,_,_,_,wb,le,len,_,eq⟩ := inv
  have cut : DROP r (TAKE w xs) = bs1 ++ n2w (ORD c) :: bs2 := by
    rw [DROP_TAKE,← eq]
  simp only [LENGTH,List.length_append,List.length_cons] at len
  have k : stopAt c xs r w = r + bs1.length := by
    unfold stopAt
    rw [cut,if_neg (by omega),bytesBefore _ _ _ ha]
    simp [SPLITP,char_to_word8]
  refine ⟨_,z,valueWeaken (untilStep p f rr wr b r w xs c (some (r+bs1.length))
    (r+bs1.length+1) rfl le wb (by omega) (by omega) (by rw [k,if_neg (by omega)])) ?_⟩
  intro y t h
  obtain ⟨g,j⟩ := (pureL _ _ _).mp h
  have slice : TAKE (r + bs1.length + 1 - r) (DROP r xs) = bs1 ++ [n2w (ORD c)] := by
    rw [show r + bs1.length + 1 - r = bs1.length + 1 by omega]
    have e := TAKE_LENGTH_ADD1 bs1 (n2w (ORD c)) bs2
    change TAKE (bs1.length+1) (bs1 ++ n2w (ORD c) :: bs2) = _ at e
    rw [eq] at e
    simpa only [TAKE,List.take_take,Nat.min_eq_left (show bs1.length+1 ≤ w-r by omega)] using e
  rw [slice] at g
  simp only [MAP,List.map_append,List.map_cons,List.map_nil,Function.comp_apply,byteChar] at g
  have inv' : instream_buffered_inv (r+bs1.length+1) w xs bs2 := by
    apply (instream_buffered_inv_alt ..).mpr
    refine ⟨a ++ bs1 ++ [n2w (ORD c)],u,by simpa [List.append_assoc] using hx,lo,hi,?_,?_,?_⟩
    all_goals simp only [LENGTH,List.length_append,List.length_singleton] at *; omega
  exact (pureR _ _ _).mpr ⟨⟨rr,_,wr,w,b,xs,f,unpackCells.mpr ⟨⟨rfl,st,inv'⟩,j⟩⟩,g⟩

/- HOL4: ∀xs. ¬EVERY p xs ⇒ ∃ys z zs. xs = ys ++ z::zs ∧ EVERY p ys ∧ ~ p z -/
theorem not_EVERY_imp {α : Type} (p : α → Prop) :
    ∀ xs : List α,
      ¬ EVERY p xs → ∃ ys z zs, xs = ys ++ z :: zs ∧ EVERY p ys ∧ ¬ p z := by
  intro l h
  induction l with
  | nil => exact False.elim (h trivial)
  | cons x xs ih =>
    by_cases e : p x
    · obtain ⟨a,b,c,rfl,g,t⟩ := ih fun z => h ⟨e,z⟩
      exact ⟨x::a,b,c,rfl,⟨e,g⟩,t⟩
    · exact ⟨[],x,xs,rfl,trivial,e⟩

/- HOL4: CHAR c cv
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputUntil_1_v [is; cv]
    (INSTREAM_STR' fd is input fs non_empty is_empty)
    (POSTv retv.
        SEP_EXISTS bs1 bs2 is_empty1.
          INSTREAM_STR' fd is bs2 fs F is_empty1 *
          & (input = bs1 ++ bs2 ∧
             (non_empty ⇒ bs1 ≠ []) ∧
             (EVERY (λv. v ≠ c) bs1 ∧ is_empty1 ∧
              SUM_TYPE STRING_TYPE STRING_TYPE (INL (implode bs1)) retv
              ∨
              EVERY (λv. v ≠ c) (BUTLAST bs1) ∧ LAST bs1 = c ∧ bs1 ≠ [] ∧
              SUM_TYPE STRING_TYPE STRING_TYPE (INR (implode bs1)) retv))) -/
theorem inputUntil_1_spec (p : ffi_proj φ) (c : char) (cv is : v) (fd : Nat)
    (input : List char) (fs : IO_fs) (non_empty is_empty : Prop) :
    CHAR c cv →
    app p TextIO_inputUntil_1_v [is, cv] (INSTREAM_STR' fd is input fs non_empty is_empty)
      (POSTv fun retv =>
        SEP_EXISTS fun bs1 : List char => SEP_EXISTS fun bs2 : List char =>
        SEP_EXISTS fun is_empty1 : Prop =>
          INSTREAM_STR' fd is bs2 fs False is_empty1 ⋆ₕ
          &ₕ (input = bs1 ++ bs2 ∧
            (non_empty → bs1 ≠ []) ∧
            ((EVERY (fun x => x ≠ c) bs1 ∧ is_empty1 ∧
                SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inl (implode bs1)) retv) ∨
             (EVERY (fun x => x ≠ c) (FRONT bs1) ∧ LAST bs1 = c ∧ bs1 ≠ [] ∧
                SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inr (implode bs1)) retv)))) := by
  intro h
  apply appCases
  rintro t ⟨read,b,l,g⟩
  obtain ⟨buf,rfl,ne,_,d,m⟩ := (pureR _ _ _).mp g
  obtain ⟨x,r,rfl,a,e⟩ := split_exists c b
  cases r with
  | nil =>
    rw [List.append_nil] at *
    refine ⟨_,buf,valueWeaken (inputUntil_1_not_found p c cv is _ fd ⟨h,charByteNe _ _ e⟩) ?_⟩
    intro v t u
    obtain ⟨z,b⟩ := (pureR _ _ _).mp u
    rw [MAP_MAP_n2w_ORD.2] at b
    refine ⟨x,l,True,(pureR _ _ _).mpr ⟨?_,rfl,ne,.inl ⟨e,trivial,b⟩⟩⟩
    refine ⟨read ++ x,[],l,(pureR _ _ _).mpr ⟨z,rfl,by simp,by simp,?_,m⟩⟩
    simpa [LENGTH] using d
  | cons y ys =>
    have eq : y = c := a (by simp)
    subst y
    rw [show MAP ((n2w : Nat → word8) ∘ ORD) (x ++ c :: ys) =
      MAP (n2w ∘ ORD) x ++ n2w (ORD c) :: MAP (n2w ∘ ORD) ys from List.map_append] at buf
    refine ⟨_,buf,valueWeaken (inputUntil_1_found p c cv is _ _ fd ⟨h,charByteNe _ _ e⟩) ?_⟩
    intro v t u
    obtain ⟨z,b⟩ := (pureR _ _ _).mp u
    rw [MAP_MAP_n2w_ORD.2] at b
    refine ⟨x ++ [c],ys ++ l,False,(pureR _ _ _).mpr ⟨?_,by simp,by simp,.inr
      ⟨by rwa [frontSing],lastApp _ _ (by simp),by simp,b⟩⟩⟩
    refine ⟨read ++ (x ++ [c]),ys,l,(pureR _ _ _).mpr ⟨z,rfl,by simp,by simp,?_,m⟩⟩
    simpa [LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d

/- HOL4: app (p:'ffi ffi_proj) TextIO_refillBuffer_with_read_v [is]
    (STDIO fs * INSTREAM_STR' fd is input fs F T)
    (POSTv retv.
       SEP_EXISTS nr.
         [HOL4 proof text removed]
         INSTREAM_STR' fd is input (forwardFD fs fd nr) (~(NULL input)) (NULL input)) -/
theorem refillBuffer_with_read_spec_STR (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat)
    (input : List char) :
    app p TextIO_refillBuffer_with_read_v [is]
      (STDIO fs ⋆ₕ INSTREAM_STR' fd is input fs False True)
      (POSTv fun _ => SEP_EXISTS fun nr : Nat =>
        STDIO (forwardFD fs fd nr) ⋆ₕ
        INSTREAM_STR' fd is input (forwardFD fs fd nr) (¬ NULL input) (NULL input)) := by
  apply appCases
  rintro t ⟨i,j,d,u,r,a,l,g⟩
  obtain ⟨buf,_,_,empty,b,m⟩ := (pureR _ _ _).mp g
  have e := empty trivial
  subst a
  obtain ⟨rr,n,wr,w,buff,bc,fdv,h⟩ := buf
  have ⟨_,_,_,⟨_,_,_,q,_⟩,_⟩ := h
  have eq := ((pureL _ _ _).mp q).1.1
  refine ⟨STDIO fs ⋆ₕ INSTREAM_BUFFERED_BL_FD bc [] fd is,
    ⟨i,j,d,u,rr,n,wr,w,buff,fdv,h⟩,?_⟩
  apply useStdFrame
  intro ll st
  simp only [LENGTH,List.length_nil,Nat.add_zero] at b
  apply valueWeaken (refillBuffer_with_read_spec p is rr wr buff bc [] fd fdv {fs with numchars := ll}
    (r ++ input) r.length ⟨eq,b⟩ m)
  rintro v t ⟨k,h4,rest,i,j,e,a,y⟩
  obtain ⟨⟨_,_,_,nz,sz,le⟩,z⟩ := (pureL _ _ _).mp a
  rw [fromRead] at z
  simp only [STRLEN,LENGTH,List.length_append] at nz le
  refine ⟨k,j,i,swapSplit e,?_,r,input.take k,input.drop k,(pureR _ _ _).mpr
    ⟨packBL _ z,(List.take_append_drop ..).symm,?_,?_,?_,?_⟩⟩
  · rw [← STDIO_bumpFD]
    exact packBump st m y
  · intro a
    have : input ≠ [] := by rintro rfl; exact a trivial
    have : 0 < input.length := List.length_pos_iff.mpr this
    intro f
    have kpos : k ≠ 0 := fun e => (nz.mp e) (by omega)
    have d := congrArg List.length f
    simp only [List.length_take,List.length_nil] at d
    omega
  · intro a
    cases input with
    | nil => simp
    | cons => contradiction
  · rw [forwardRead b]
    simp [LENGTH, List.length_take, Nat.min_eq_left (show k ≤ input.length by omega)]
  · rw [get_mode_forwardFD,m]

/- HOL4: app (p:'ffi ffi_proj) TextIO_refillBuffer_with_read_guard_v [is]
    (STDIO fs * INSTREAM_STR' fd is input fs F T)
    (POSTv retv.
       SEP_EXISTS nr.
         [HOL4 proof text removed]
         INSTREAM_STR' fd is input (forwardFD fs fd nr) (~(NULL input)) (NULL input) *
         & BOOL (NULL input) retv) -/
theorem refillBuffer_with_read_guard_spec_STR (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat)
    (input : List char) :
    app p TextIO_refillBuffer_with_read_guard_v [is]
      (STDIO fs ⋆ₕ INSTREAM_STR' fd is input fs False True)
      (POSTv fun retv => SEP_EXISTS fun nr : Nat =>
        STDIO (forwardFD fs fd nr) ⋆ₕ
        INSTREAM_STR' fd is input (forwardFD fs fd nr) (¬ NULL input) (NULL input) ⋆ₕ
        &ₕ (BOOL (NULL input) retv)) := by
  apply guardStep is (refillBuffer_with_read_spec_STR p is fs fd input)
  rintro x t ⟨k,i,j,d,u,q,a,l,h⟩
  obtain ⟨⟨rr,r,wr,w,b,xs,f,hb⟩,ht,hn,he,g,m⟩ := (pureR _ _ _).mp h
  obtain ⟨⟨eq,st,inv⟩,z⟩ := unpackCells.mp hb
  have test : (w = r) = NULL input := by
    obtain ⟨_,_,_,_,_,_,le,len,_⟩ := inv
    simp only [MAP,LENGTH,List.length_map] at len
    apply propext
    constructor
    · intro e
      apply Classical.byContradiction
      intro ha
      exact hn ha (List.length_eq_zero_iff.mp (by omega))
    · intro ha
      rw [he ha,List.length_nil] at len
      omega
  refine ⟨f,rr,wr,b,r,w,xs,STDIO (forwardFD fs fd k),eq,⟨i,j,d,u,z⟩,?_⟩
  apply valueWeaken (Aux.M6PartD.numTest p _ w r)
  intro y v hv
  obtain ⟨e,i,j,d,u,z⟩ := (pureL _ _ _).mp hv
  rw [test] at e
  exact ⟨k,(pureR _ _ _).mpr ⟨⟨i,j,d,u,q,a,l,(pureR _ _ _).mpr
    ⟨⟨rr,r,wr,w,b,xs,f,unpackCells.mpr ⟨⟨eq,st,inv⟩,z⟩⟩,ht,hn,he,g,m⟩⟩,e⟩⟩

/- HOL4: ∀bs1 bs2 p.
    EVERY (λx. ~p x) bs1 ⇒
    takeUntilIncl p (STRCAT bs1 bs2) =
    STRCAT bs1 (takeUntilIncl p bs2) -/
theorem takeUnitlIncl_append :
    ∀ (bs1 bs2 : List char) (p : char → Prop),
      EVERY (fun x => ¬ p x) bs1 →
      takeUntilIncl p (bs1 ++ bs2) = bs1 ++ takeUntilIncl p bs2 := by
  intro l r p h
  exact (before p l r ((noHit ..).mp h)).2.1

/- HOL4: ∀bs1 bs2.
    EVERY (λv. v ≠ c) bs1 ⇒
    gen_inputLine c (STRCAT bs1 bs2) = implode bs1 ^ gen_inputLine c bs2 ∧
    dropUntilIncl ($= c) (STRCAT bs1 bs2) = dropUntilIncl ($= c) bs2 -/
theorem gen_inputLine_lem1 (c : char) :
    ∀ bs1 bs2 : List char,
      EVERY (fun x => x ≠ c) bs1 →
      gen_inputLine c (bs1 ++ bs2) = strcat (implode bs1) (gen_inputLine c bs2) ∧
      dropUntilIncl (c = ·) (bs1 ++ bs2) = dropUntilIncl (c = ·) bs2 := by
  intro l r h
  have a := (charMiss ..).mp h
  rw [dropUntilIncl,(before _ _ _ a).2.2]
  unfold gen_inputLine
  simp only [hitsAppend,a,false_or,(before _ _ _ a).2.1]
  split <;> simp [strcat,concat,MAP,FLAT,strlit,dropUntilIncl]

/- HOL4: EVERY (λv. v ≠ LAST bs1) (FRONT bs1) ∧ bs1 ≠ "" ⇒
  gen_inputLine (LAST bs1) (STRCAT bs1 bs2) = implode bs1 ∧
  dropUntilIncl ($= (LAST bs1)) (STRCAT bs1 bs2) = bs2 -/
theorem gen_inputLine_lem2 (bs1 bs2 : List char) :
    EVERY (fun x => x ≠ LAST bs1) (FRONT bs1) ∧ bs1 ≠ [] →
    gen_inputLine (LAST bs1) (bs1 ++ bs2) = implode bs1 ∧
    dropUntilIncl (LAST bs1 = ·) (bs1 ++ bs2) = bs2 := by
  rintro ⟨h,ne⟩
  have a := gen_inputLine_lem1 (LAST bs1) (FRONT bs1) (LAST bs1 :: bs2) h
  rw [← List.singleton_append,← List.append_assoc,frontLast _ ne] at a
  rw [a.1,a.2,List.singleton_append]
  simp [gen_inputLine,EXISTS,takeUntilIncl,dropCons,strcat,concat,MAP,FLAT,strlit,frontLast _ ne]

/- HOL4: ∀input acc accv fs.
    CHAR c cv ∧ LIST_TYPE STRING_TYPE acc accv ∧ acc ≠ []
    ⇒
    app (p:'ffi ffi_proj) TextIO_inputUntil_2_v [is; cv; accv]
      (STDIO fs * INSTREAM_STR' fd is input fs T F)
      (POSTv retv.
         SEP_EXISTS nr.
           [HOL4 proof text removed]
           INSTREAM_STR fd is (dropUntilIncl ($= c) input) (forwardFD fs fd nr) *
           & OPTION_TYPE STRING_TYPE
               (SOME $ concat (REVERSE acc) ^ gen_inputLine c input) retv) -/
theorem inputUntil_2_spec_STR_lemma (p : ffi_proj φ) (c : char) (cv is : v) (fd : Nat) :
    ∀ (input : List char) (acc : List mlstring) (accv : v) (fs : IO_fs),
      CHAR c cv ∧ LIST_TYPE STRING_TYPE acc accv ∧ acc ≠ [] →
      app p TextIO_inputUntil_2_v [is, cv, accv]
        (STDIO fs ⋆ₕ INSTREAM_STR' fd is input fs True False)
        (POSTv fun retv => SEP_EXISTS fun nr : Nat =>
          STDIO (forwardFD fs fd nr) ⋆ₕ
          INSTREAM_STR fd is (dropUntilIncl (c = ·) input) (forwardFD fs fd nr) ⋆ₕ
          &ₕ (OPTION_TYPE STRING_TYPE
            (some (strcat (mlstring.concat (REVERSE acc)) (gen_inputLine c input))) retv)) := by
  rintro input acc accv fs ⟨hc,ha,nonempty⟩
  induction hn : input.length using Nat.strongRecOn generalizing input acc accv fs with
  | ind n ih =>
    rw [show cv = Litv (ast.Char c) from hc]
    have one := inputUntil_1_spec p c _ is fd input fs True False hc
    rw [show cv = Litv (ast.Char c) from hc] at one
    let R := fun y => SEP_EXISTS fun l : List char => SEP_EXISTS fun r : List char =>
      SEP_EXISTS fun e : Prop => (STDIO fs ⋆ₕ INSTREAM_STR' fd is r fs False e) ⋆ₕ
        &ₕ (input = l ++ r ∧ (True → l ≠ []) ∧
            ((EVERY (fun x => x ≠ c) l ∧ e ∧ SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inl (implode l)) y) ∨
            (EVERY (fun x => x ≠ c) (FRONT l) ∧ LAST l = c ∧ l ≠ [] ∧
              SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inr (implode l)) y)))
    have framed : app p TextIO_inputUntil_1_v [is,Litv (ast.Char c)]
        (STDIO fs ⋆ₕ INSTREAM_STR' fd is input fs True False) (POSTv R) := by
      apply cfApp.app_wgframe _ _ _ _ _ (STDIO fs) _ _ one
      · rintro t ⟨i,j,d,a,b⟩
        exact ⟨j,i,swapSplit d,b,a⟩
      rintro v t ⟨i,j,d,a,b⟩
      cases v with
      | Val y =>
        obtain ⟨xs,ys,e,g⟩ := a
        obtain ⟨st,x⟩ := (pureR _ _ _).mp g
        exact ⟨t,EMPTY,(SPLIT_emp2 ..).mpr rfl,⟨xs,ys,e,(pureR _ _ _).mpr ⟨⟨j,i,swapSplit d,b,st⟩,x⟩⟩,emp,rfl⟩
      | _ => exact False.elim a.2
    apply lineStep is c _ accv ha framed
    rintro y t ⟨xs,ys,e,h⟩
    obtain ⟨j,rfl,ne,br⟩ := (pureR _ _ _).mp h
    refine ⟨implode xs,_,j,?_⟩
    rcases br with ⟨miss,he,u,rfl,hu⟩ | ⟨hit,last,nz,u,rfl,hu⟩
    · rw [show u = ml_translator.STRING_v (implode xs) from hu]
      have e1 := gen_inputLine_lem1 c xs ys miss
      have ee : e = True := propext (iff_true_intro he)
      subst e
      refine Or.inr ⟨rfl,_,refillBuffer_with_read_guard_spec_STR p is fs fd ys,?_⟩
      rintro z s ⟨k,g⟩
      obtain ⟨a,b⟩ := (pureR _ _ _).mp g
      refine ⟨NULL ys,_,b,a,?_,?_⟩
      · intro ey
        have eq : ys = [] := by cases ys <;> first | rfl | contradiction
        subst ys
        rintro t ⟨i,j,d,io,q,l,r,v⟩
        obtain ⟨buf,eq,_,_,h,m⟩ := (pureR _ _ _).mp v
        refine ⟨k,(pureR _ _ _).mpr ⟨⟨i,j,d,io,q,l,r,(pureR _ _ _).mpr ⟨buf,?_,by rw [e1.2]; exact h,m⟩⟩,?_⟩⟩
        · rw [e1.2]; exact eq
        · have nx := ne trivial
          have lx : 0 < xs.length := List.length_pos_iff.mpr nx
          rw [if_neg (by rw [lastSize]; omega),e1.1]
          refine ⟨_,rfl,?_⟩
          rw [finishLine,glueChar,glueChar,joinStr]
          simp [STRING_TYPE,glued,gen_inputLine,EXISTS]
      · intro ny
        have hl : LIST_TYPE STRING_TYPE (implode xs::acc) (consV (ml_translator.STRING_v (implode xs)) accv) :=
          ⟨_,_,rfl,rfl,ha⟩
        have less : ys.length < n := by
          have lx := List.length_pos_iff.mpr (ne trivial)
          rw [List.length_append] at hn
          omega
        have call := ih _ less ys _ _ (forwardFD fs fd k) hl (by simp) rfl
        rw [show cv = Litv (ast.Char c) from hc] at call
        rw [show (¬ NULL ys) = True from propext (iff_true_intro ny),
          show NULL ys = False from propext (iff_false_intro ny)]
        apply valueWeaken call
        rintro u t ⟨m,g⟩
        refine ⟨k+m,?_⟩
        rw [forwardFD_o] at g
        rw [e1.1,e1.2]
        have eq : mlstring.concat (REVERSE (implode xs::acc)) = strcat (mlstring.concat (REVERSE acc)) (implode xs) :=
          glueChar acc xs
        rw [eq,joinStr] at g
        exact g
    · rw [show u = ml_translator.STRING_v (implode xs) from hu]
      refine Or.inl ⟨rfl,?_⟩
      rintro s ⟨i,j,d,io,q,l,r,v⟩
      obtain ⟨buf,eq,_,_,h,m⟩ := (pureR _ _ _).mp v
      have e2 := gen_inputLine_lem2 xs ys ⟨by rwa [last],nz⟩
      rw [last] at e2
      refine ⟨0,?_⟩
      dsimp only
      rw [forwardZero,e2.1,e2.2]
      refine (pureR _ _ _).mpr ⟨⟨i,j,d,io,q,l,r,(pureR _ _ _).mpr ⟨buf,eq,h,m⟩⟩,?_⟩
      rw [glueChar]
      exact ⟨_,rfl,rfl⟩

/- HOL4: CHAR c cv ∧ LIST_TYPE STRING_TYPE [] accv
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputUntil_2_v [is; cv; accv]
    (STDIO fs * INSTREAM_STR fd is input fs)
    (POSTv retv.
       SEP_EXISTS nr.
         [HOL4 proof text removed]
         INSTREAM_STR fd is (dropUntilIncl ($= c) input) (forwardFD fs fd nr) *
         & OPTION_TYPE STRING_TYPE
             (if input = "" then NONE else SOME $ gen_inputLine c input) retv) -/
theorem inputUntil_2_spec_STR (p : ffi_proj φ) (c : char) (cv accv is : v) (fs : IO_fs) (fd : Nat)
    (input : List char) :
    CHAR c cv ∧ LIST_TYPE STRING_TYPE [] accv →
    app p TextIO_inputUntil_2_v [is, cv, accv] (STDIO fs ⋆ₕ INSTREAM_STR fd is input fs)
      (POSTv fun retv => SEP_EXISTS fun nr : Nat =>
        STDIO (forwardFD fs fd nr) ⋆ₕ
        INSTREAM_STR fd is (dropUntilIncl (c = ·) input) (forwardFD fs fd nr) ⋆ₕ
        &ₕ (OPTION_TYPE STRING_TYPE
          (if input = [] then none else some (gen_inputLine c input)) retv)) := by
  rintro ⟨hc,ha⟩
  rw [← INSTREAM_STR'_F_F]
  rw [show cv = Litv (ast.Char c) from hc]
  have one := inputUntil_1_spec p c _ is fd input fs False False hc
  rw [show cv = Litv (ast.Char c) from hc] at one
  let R := fun y => SEP_EXISTS fun l : List char => SEP_EXISTS fun r : List char =>
    SEP_EXISTS fun e : Prop => (STDIO fs ⋆ₕ INSTREAM_STR' fd is r fs False e) ⋆ₕ
      &ₕ (input = l ++ r ∧ (False → l ≠ []) ∧
          ((EVERY (fun x => x ≠ c) l ∧ e ∧ SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inl (implode l)) y) ∨
          (EVERY (fun x => x ≠ c) (FRONT l) ∧ LAST l = c ∧ l ≠ [] ∧
            SUM_TYPE STRING_TYPE STRING_TYPE (Sum.inr (implode l)) y)))
  have framed : app p TextIO_inputUntil_1_v [is,Litv (ast.Char c)]
      (STDIO fs ⋆ₕ INSTREAM_STR' fd is input fs False False) (POSTv R) := by
    apply cfApp.app_wgframe _ _ _ _ _ (STDIO fs) _ _ one
    · rintro t ⟨i,j,d,a,b⟩
      exact ⟨j,i,swapSplit d,b,a⟩
    rintro v t ⟨i,j,d,a,b⟩
    cases v with
    | Val y =>
      obtain ⟨xs,ys,e,g⟩ := a
      obtain ⟨st,x⟩ := (pureR _ _ _).mp g
      exact ⟨t,EMPTY,(SPLIT_emp2 ..).mpr rfl,⟨xs,ys,e,(pureR _ _ _).mpr ⟨⟨j,i,swapSplit d,b,st⟩,x⟩⟩,emp,rfl⟩
    | _ => exact False.elim a.2
  apply lineStep is c _ accv ha framed
  rintro y t ⟨xs,ys,e,h⟩
  obtain ⟨j,rfl,ne,br⟩ := (pureR _ _ _).mp h
  refine ⟨implode xs,_,j,?_⟩
  rcases br with ⟨miss,he,u,rfl,hu⟩ | ⟨hit,last,nz,u,rfl,hu⟩
  · rw [show u = ml_translator.STRING_v (implode xs) from hu]
    have e1 := gen_inputLine_lem1 c xs ys miss
    have ee : e = True := propext (iff_true_intro he)
    subst e
    refine Or.inr ⟨rfl,_,refillBuffer_with_read_guard_spec_STR p is fs fd ys,?_⟩
    rintro z s ⟨k,g⟩
    obtain ⟨a,b⟩ := (pureR _ _ _).mp g
    refine ⟨NULL ys,_,b,a,?_,?_⟩
    · intro ey
      have eq : ys = [] := by cases ys <;> first | rfl | contradiction
      subst ys
      rintro t ⟨i,j,d,io,q,l,r,v⟩
      obtain ⟨buf,eq,_,_,h,m⟩ := (pureR _ _ _).mp v
      refine ⟨k,(pureR _ _ _).mpr ⟨⟨i,j,d,io,q,l,r,(pureR _ _ _).mpr ⟨buf,?_,by rw [e1.2]; exact h,m⟩⟩,?_⟩⟩
      · rw [e1.2]; exact eq
      · rw [lastSize]
        cases xs with
        | nil => rfl
        | cons x xs =>
          rw [if_neg (by simp),if_neg (by simp),e1.1]
          refine ⟨_,rfl,?_⟩
          rw [finishLine,glueChar,glueChar]
          simp [STRING_TYPE,gen_inputLine,EXISTS,glued,mlstring.concat,strcat,REVERSE,FLAT,MAP,strlit]
    · intro ny
      have hl : LIST_TYPE STRING_TYPE (implode xs::([] : List mlstring)) (consV (ml_translator.STRING_v (implode xs)) accv) :=
        ⟨_,_,rfl,rfl,ha⟩
      have call := inputUntil_2_spec_STR_lemma p c _ is fd ys _ _ (forwardFD fs fd k) ⟨hc,hl,by simp⟩
      rw [show cv = Litv (ast.Char c) from hc] at call
      rw [show (¬ NULL ys) = True from propext (iff_true_intro ny),
        show NULL ys = False from propext (iff_false_intro ny)]
      apply valueWeaken call
      rintro u t ⟨m,g⟩
      refine ⟨k+m,?_⟩
      rw [forwardFD_o] at g
      rw [e1.1,e1.2]
      have nz : xs ++ ys ≠ [] := by intro h; obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp h; exact ny trivial
      rw [if_neg nz]
      simpa [REVERSE,mlstring.concat,FLAT,MAP,strlit] using g
  · rw [show u = ml_translator.STRING_v (implode xs) from hu]
    refine Or.inl ⟨rfl,?_⟩
    rintro s ⟨i,j,d,io,q,l,r,v⟩
    obtain ⟨buf,eq,_,_,h,m⟩ := (pureR _ _ _).mp v
    have e2 := gen_inputLine_lem2 xs ys ⟨by rwa [last],nz⟩
    rw [last] at e2
    refine ⟨0,?_⟩
    dsimp only
    rw [forwardZero,e2.1,e2.2]
    refine (pureR _ _ _).mpr ⟨⟨i,j,d,io,q,l,r,(pureR _ _ _).mpr ⟨buf,eq,h,m⟩⟩,?_⟩
    rw [if_neg (by simp [nz])]
    refine ⟨_,rfl,?_⟩
    simp [STRING_TYPE,glued,REVERSE,mlstring.concat,FLAT,MAP,strlit]

/- HOL4: EVERY (λc. c ≠ c0) ls ⇒
  dropUntilIncl ($= c0) ls = "" -/
theorem dropUntilIncl_empty (c0 : char) (ls : List char) :
    EVERY (fun c => c ≠ c0) ls → dropUntilIncl (c0 = ·) ls = [] := by
  intro h
  exact dropUntilIncl_not_exists _ _ ((charMiss ..).mp h)

/- HOL4: dropUntilIncl P (x::xs) =
  if P x then xs
  else dropUntilIncl P xs -/
theorem dropUntilIncl_cons {α : Type} (P : α → Prop) (x : α) (xs : List α) :
    dropUntilIncl P (x :: xs) = if P x then xs else dropUntilIncl P xs := by
  exact dropCons ..

/- HOL4: takeUntilIncl P (x::xs) =
  if P x then [x]
  else x::takeUntilIncl P xs -/
theorem takeUntilIncl_cons2 {α : Type} (P : α → Prop) (x : α) (xs : List α) :
    takeUntilIncl P (x :: xs) = if P x then [x] else x :: takeUntilIncl P xs := by
  rw [takeUntilIncl]

/- HOL4: toString c ^ implode cs =
  implode (c::cs) -/
theorem implode_cons_str (c : char) (cs : List char) :
    strcat (chr_to_str c) (implode cs) = implode (c :: cs) := by
  simp [chr_to_str,strcat,concat,FLAT,MAP,strlit]

/- HOL4: gen_inputLine c (x::xs) =
  if x = c then toString c else toString x ^ gen_inputLine c xs -/
theorem gen_inputLine_cons (c x : char) (xs : List char) :
    gen_inputLine c (x :: xs) =
    if x = c then chr_to_str c else strcat (chr_to_str x) (gen_inputLine c xs) := by
  by_cases e : x = c
  · subst x
    simp [gen_inputLine,EXISTS,takeUntilIncl,chr_to_str]
  · rw [if_neg e]
    exact (gen_inputLine_lem1 c [x] xs ⟨e,trivial⟩).1

/- HOL4: CHAR c0 c0v /\
  EVERY (\c. c <> c0) to_read /\
  (text <> "" ==> HD text = c0) ==>
  app (p:'ffi ffi_proj) TextIO_inputLineWith_v [c0v; is]
    (STDIO fs * INSTREAM_STR fd is (to_read ++ text) fs)
    (POSTv v. SEP_EXISTS k.
                cond (OPTION_TYPE STRING_TYPE
                        (case to_read of
                         | [] => (if text = "" then NONE else SOME (toString c0))
                         | _ => SOME (implode (to_read ++ [c0]))) v) *
                [HOL4 proof text removed]
                INSTREAM_STR fd is (TL text) (forwardFD fs fd k)) -/
theorem inputLineWith_spec_STR (p : ffi_proj φ) (c0 : char) (c0v is : v)
    (to_read text : List char) (fs : IO_fs) (fd : Nat) :
    CHAR c0 c0v ∧ EVERY (fun c => c ≠ c0) to_read ∧ (text ≠ [] → HD text = c0) →
    app p TextIO_inputLineWith_v [c0v, is]
      (STDIO fs ⋆ₕ INSTREAM_STR fd is (to_read ++ text) fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        &ₕ (OPTION_TYPE STRING_TYPE
          (match to_read with
            | [] => if text = [] then none else some (chr_to_str c0)
            | _ => some (implode (to_read ++ [c0]))) v) ⋆ₕ
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_STR fd is (TL text) (forwardFD fs fd k)) := by
  rintro ⟨hc,hm,hd⟩
  apply via_inputLineWith
  apply valueWeaken (inputUntil_2_spec_STR p c0 c0v nilV is fs fd (to_read ++ text) ⟨hc,rfl⟩)
  rintro v t ⟨k,b⟩
  obtain ⟨⟨i,j,d,u,z⟩,a⟩ := (pureR _ _ _).mp b
  obtain ⟨e,f⟩ := gen_inputLine_lem1 c0 to_read text hm
  rw [e] at a
  rw [f] at z
  refine ⟨k,i,j,d,(pureL _ _ _).mpr ⟨?_,u⟩,?_⟩
  all_goals
    cases text with
    | nil =>
      cases to_read <;>
        simp [gen_inputLine,strcat,concat,MAP,FLAT,strlit,EXISTS,dropUntilIncl,dropUntil,TL] at a ⊢
      all_goals assumption
    | cons y ys =>
      have ey : y = c0 := hd (by simp)
      subst y
      cases to_read <;>
        simp [gen_inputLine,strcat,concat,MAP,FLAT,strlit,EXISTS,takeUntilIncl,chr_to_str,dropCons,TL] at a z ⊢
      all_goals assumption

/- HOL4: CHAR c0 c0v ∧
  (CHAR --> BOOL) f fv ∧
  (STRING_TYPE --> (a:'a->v->bool)) g gv ∧
  EVERY (\c. c <> c0) to_read /\
  (text <> "" ==> HD text = c0) ∧
  f c0 ==>
  app (p:'ffi ffi_proj) TextIO_inputLineTokens_v [c0v; is; fv; gv]
    (STDIO fs * INSTREAM_STR fd is (to_read ++ text) fs)
    (POSTv v. SEP_EXISTS k.
                cond (OPTION_TYPE (LIST_TYPE a)
                        (OPTION_MAP (MAP g o tokens f)
                          (if NULL text ∧ NULL to_read then NONE
                           else SOME (implode to_read))) v) *
                [HOL4 proof text removed]
                INSTREAM_STR fd is (TL text) (forwardFD fs fd k)) -/
theorem inputLineTokens_spec_STR {α : Type} (p : ffi_proj φ) (c0 : char) (c0v is fv gv : v)
    (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (to_read text : List char)
    (fs : IO_fs) (fd : Nat) :
    CHAR c0 c0v ∧ Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧
    EVERY (fun c => c ≠ c0) to_read ∧ (text ≠ [] → HD text = c0) ∧ f c0 →
    app p TextIO_inputLineTokens_v [c0v, is, fv, gv]
      (STDIO fs ⋆ₕ INSTREAM_STR fd is (to_read ++ text) fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        &ₕ (OPTION_TYPE (LIST_TYPE a)
          (OPTION_MAP (MAP g ∘ mlstring.tokens f)
            (if NULL text ∧ NULL to_read then none else some (implode to_read))) v) ⋆ₕ
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_STR fd is (TL text) (forwardFD fs fd k)) := by
  rintro ⟨hc,hf,hg,miss,delim,splitter⟩
  apply tokensStep c0v is fv gv f a g hf hg
    (inputLineWith_spec_STR p c0 c0v is to_read text fs fd ⟨hc,miss,delim⟩)
  rintro y s ⟨k,i,j,d,b,st⟩
  obtain ⟨opt,io⟩ := (pureL _ _ _).mp b
  by_cases eof : NULL text ∧ NULL to_read
  · have nil1 : to_read = [] := by cases to_read <;> simp [NULL] at eof ⊢
    have nil2 : text = [] := by cases text <;> simp [NULL] at eof ⊢
    subst to_read text
    exact Or.inl ⟨opt,k,i,j,d,(pureL _ _ _).mpr ⟨by rw [if_pos eof]; rfl,io⟩,st⟩
  have line : OPTION_TYPE STRING_TYPE (some (strcat (implode to_read) (chr_to_str c0))) y := by
    cases to_read with
    | nil =>
      have ne : text ≠ [] := by intro h; subst text; exact eof ⟨trivial,trivial⟩
      simpa [ne,strcat,mlstring.concat,FLAT,MAP,strlit,chr_to_str] using opt
    | cons c cs =>
      simpa [strcat,mlstring.concat,FLAT,MAP,strlit,chr_to_str] using opt
  obtain ⟨w,rfl,hw⟩ := line
  refine Or.inr ⟨strcat (implode to_read) (chr_to_str c0),
    STDIO (forwardFD fs fd k) ⋆ₕ INSTREAM_STR fd is (TL text) (forwardFD fs fd k),
    congrArg someV hw,⟨i,j,d,io,st⟩,?_⟩
  rintro u hu t ⟨i,j,d,io,st⟩
  rw [tokenEnd f c0 splitter] at hu
  refine ⟨k,i,j,d,(pureL _ _ _).mpr ⟨?_,io⟩,st⟩
  rw [if_neg eof]
  exact ⟨u,rfl,hu⟩

/- HOL4: CHAR c0 c0v ∧
  (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0 ⇒
  app (p:'ffi ffi_proj) TextIO_inputLineTokens_v [c0v; is; fv; gv]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
             (OPTION_MAP (MAP g o tokens f) (oHD lines)) v)) -/
theorem inputLineTokens_spec_lines {α : Type} (p : ffi_proj φ) (c0 : char) (c0v is fv gv : v)
    (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (lines : List mlstring)
    (fs : IO_fs) (fd : Nat) :
    CHAR c0 c0v ∧ Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 →
    app p TextIO_inputLineTokens_v [c0v, is, fv, gv]
      (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES c0 fd is (TL lines) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE (LIST_TYPE a)
          (OPTION_MAP (MAP g ∘ mlstring.tokens f) (oHD lines)) v)) := by
  rintro ⟨h,hf,hg,e⟩
  apply appCases
  rintro t ⟨i,j,d,u,s,b⟩
  obtain ⟨y,rfl⟩ := (pureR _ _ _).mp b
  obtain ⟨l,r,rfl,first,z⟩ := split_exists c0 s
  refine ⟨_,⟨i,j,d,u,y⟩,valueWeaken
    (inputLineTokens_spec_STR p c0 c0v is fv gv f a g l r fs fd ⟨h,hf,hg,z,first,e⟩) ?_⟩
  rintro v t ⟨k,i,j,u,x,w⟩
  obtain ⟨m,b⟩ := (pureL _ _ _).mp x
  refine ⟨k,(pureR _ _ _).mpr ⟨⟨i,j,u,b,TL r,(pureR _ _ _).mpr ⟨w,?_⟩⟩,?_⟩⟩
  all_goals rw [lineDesc _ _ _ z first]
  · split
    · rename_i d
      rw [d.2,TL]
      exact (lines_of_gen_nil ..).mpr rfl
    · rfl
  · cases l <;> cases r <;> simp [NULL,oHD,OPTION_MAP,tokenEnd f c0 e] at m ⊢ <;> exact m

/- HOL4: ∀lines acc accv fs.
    CHAR c0 c0v ∧
    (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0 ∧
    LIST_TYPE (LIST_TYPE a) acc accv ⇒
    app (p:'ffi ffi_proj) TextIO_inputAllTokens_aux_v
     [c0v; is; fv; gv; accv]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
            [HOL4 proof text removed]
                [HOL4 proof text removed]
                [HOL4 proof text removed]
                [HOL4 proof text removed]
                    (REVERSE acc ++ MAP (MAP g o tokens f) lines) v) -/
theorem inputAllTokens_aux_spec {α : Type} (p : ffi_proj φ) (c0 : char) (c0v is fv gv : v)
    (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (fd : Nat) :
    ∀ (lines : List mlstring) (acc : List (List α)) (accv : v) (fs : IO_fs),
      CHAR c0 c0v ∧ Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 ∧
      LIST_TYPE (LIST_TYPE a) acc accv →
      app p TextIO_inputAllTokens_aux_v [c0v, is, fv, gv, accv]
        (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
        (POSTv fun v => SEP_EXISTS fun k : Nat =>
          STDIO (forwardFD fs fd k) ⋆ₕ
          INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) ⋆ₕ
          &ₕ (LIST_TYPE (LIST_TYPE a)
            (REVERSE acc ++ MAP (MAP g ∘ mlstring.tokens f) lines) v)) := by
  intro lines
  induction lines with
  | nil =>
    rintro acc accv fs ⟨hc,hf,hg,hd,ha⟩
    apply step_inputAllTokens_aux c0v is fv gv accv (inputLineTokens_spec_lines p c0 c0v is fv gv f a g [] fs fd ⟨hc,hf,hg,hd⟩)
    rintro x t ⟨k,b⟩
    obtain ⟨u,h⟩ := (pureR _ _ _).mp b
    refine .inl ⟨h,_,u,valueWeaken (Aux.M6PartD.runReverse p (LIST_TYPE a) _ acc accv ha) ?_⟩
    intro v j w
    obtain ⟨d,z⟩ := (pureL _ _ _).mp w
    exact ⟨k,(pureR _ _ _).mpr ⟨z,by simpa [REVERSE,MAP] using d⟩⟩
  | cons y ys ih =>
    rintro acc accv fs ⟨hc,hf,hg,hd,ha⟩
    apply step_inputAllTokens_aux c0v is fv gv accv (inputLineTokens_spec_lines p c0 c0v is fv gv f a g (y::ys) fs fd ⟨hc,hf,hg,hd⟩)
    rintro x t ⟨k,b⟩
    obtain ⟨u,z,rfl,hz⟩ := (pureR _ _ _).mp b
    refine .inr ⟨z,_,rfl,u,valueWeaken (ih (MAP g (mlstring.tokens f y) :: acc) (consV z accv)
      (forwardFD fs fd k) ⟨hc,hf,hg,hd,z,accv,rfl,hz,ha⟩) ?_⟩
    rintro v j ⟨m,w⟩
    rw [forwardFD_o] at w
    exact ⟨k+m,by simpa [REVERSE,MAP] using w⟩

/- HOL4: CHAR c0 c0v ∧
   (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0 ⇒
   app (p:'ffi ffi_proj) TextIO_inputAllTokens_v
     [c0v; is; fv; gv]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
          [HOL4 proof text removed]
          INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) *
          & LIST_TYPE (LIST_TYPE a) (MAP (MAP g o tokens f) lines) v) -/
theorem inputAllTokens_spec {α : Type} (p : ffi_proj φ) (c0 : char) (c0v is fv gv : v)
    (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (lines : List mlstring)
    (fs : IO_fs) (fd : Nat) :
    CHAR c0 c0v ∧ Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 →
    app p TextIO_inputAllTokens_v [c0v, is, fv, gv]
      (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTv fun v =>
        STDIO (fastForwardFD fs fd) ⋆ₕ
        INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) ⋆ₕ
        &ₕ (LIST_TYPE (LIST_TYPE a) (MAP (MAP g ∘ mlstring.tokens f) lines) v)) := by
  rintro ⟨hc,hf,hg,hd⟩
  apply via_inputAllTokens
  apply valueWeaken (inputAllTokens_aux_spec p c0 c0v is fv gv f a g fd lines [] nilV fs
    ⟨hc,hf,hg,hd,rfl⟩)
  rintro v t ⟨k,b⟩
  obtain ⟨u,a⟩ := (pureR _ _ _).mp b
  have ⟨i,j,_,_,r,w⟩ := u
  obtain ⟨z,d⟩ := (pureR _ _ _).mp w
  have e := (lines_of_gen_nil ..).mp d
  change implode r = implode [] at e
  cases e
  rw [← finishPos z]
  exact (pureR _ _ _).mpr ⟨u,a⟩

/- HOL4: CHAR c0 c0v ∧
   FILENAME fname fnamev ∧ hasFreeFD fs ∧
   (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0
   ⇒
   app (p:'ffi ffi_proj) TextIO_inputAllTokensFile_v
     [c0v; fnamev; fv; gv]
     (STDIO fs)
     (POSTv sv. &OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
            (if inFS_fname fs fname then
               SOME(MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname))
             else NONE) sv * STDIO fs) -/
theorem inputAllTokensFile_spec {α : Type} (p : ffi_proj φ) (c0 : char) (c0v fnamev fv gv : v)
    (fname : mlstring) (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (fs : IO_fs) :
    CHAR c0 c0v ∧ FILENAME fname fnamev ∧ hasFreeFD fs ∧
    Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 →
    app p TextIO_inputAllTokensFile_v [c0v, fnamev, fv, gv] (STDIO fs)
      (POSTv fun sv =>
        &ₕ (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
          (if inFS_fname fs fname then
            some (MAP (MAP g ∘ mlstring.tokens f) (all_lines_file_gen c0 fs fname))
           else none) sv) ⋆ₕ
        STDIO fs) := by
  rintro ⟨hc,h,hf,ha,hg,hd⟩
  apply stdApp
  intro hs
  apply appIntro (b := consistentFS fs) (by
    intro t a
    rw [STDIO_consistentFS] at a
    exact ((pureR _ _ _).mp a).2)
  intro cons
  apply check_inputAllTokensFile
  by_cases hn : inFS_fname fs fname
  · rw [if_pos hn]
    refine .inr ⟨_,openIn_spec_lines p fname fnamev fs c0 ⟨h,hf,hn⟩,?_⟩
    intro i
    refine ⟨_,inputAllTokens_spec p c0 c0v i fv gv f a g _ _ _ ⟨hc,ha,hg,hd⟩,?_⟩
    intro y
    apply appCases
    intro t b
    obtain ⟨io,hy⟩ := (pureR _ _ _).mp b
    rw [fastAsForward] at io
    have bound := nextFD_maxFD fs hf
    refine ⟨_,io,?_⟩
    apply cfApp.app_weaken _ _ _ _ _ _ (closeIn_spec_lines p i c0 _ [] _
      ⟨STD_streams_nextFD _ hs,by simpa [forwardFD,openFileFS_maxFD] using bound⟩)
    intro r t e
    cases r with
    | Val u =>
      obtain ⟨_,z⟩ := (pureL _ _ _).mp e
      rw [forwardFD_ADELKEY_same,openFileFS_ADELKEY_nextFD _ _ _ _ bound] at z
      exact (pureL _ _ _).mpr ⟨⟨y,rfl,hy⟩,z⟩
    | Exn u =>
      exact (((pureL _ _ _).mp e).1.2 ((validFileFD_forwardFD ..).mpr
        (validFileFD_nextFD _ _ _ ⟨hn,cons,bound⟩))).elim
    | _ => exact e
  · rw [if_neg hn]
    left
    apply cfApp.app_weaken _ _ _ _ _ _ (openIn_STDIO_spec p fname fnamev fs ⟨h,hf⟩)
    intro r t b
    cases r with
    | Val i =>
      obtain ⟨_,_,_,d,_⟩ := b
      exact (hn ((pureL _ _ _).mp d).1.2).elim
    | Exn y =>
      obtain ⟨⟨e,_⟩,u⟩ := (pureL _ _ _).mp b
      exact ⟨e,(pureL _ _ _).mpr ⟨rfl,u⟩⟩
    | _ => exact b

/- HOL4: OPTION_TYPE FILENAME (SOME s) fnv ∧ ~inFS_fname fs s ∧ hasFreeFD fs ⇒
  app (p:'ffi ffi_proj) TextIO_open_option_v [fnv]
    (STDIO fs)
    (POSTv retv. STDIO fs * & (OPTION_TYPE a NONE retv)) -/
theorem open_option_SOME_fail {α : Type} (p : ffi_proj φ) (s : mlstring) (fnv : v) (fs : IO_fs)
    (a : α → v → Prop) :
    OPTION_TYPE FILENAME (some s) fnv ∧ ¬ inFS_fname fs s ∧ hasFreeFD fs →
    app p TextIO_open_option_v [fnv] (STDIO fs)
      (POSTv fun retv => STDIO fs ⋆ₕ &ₕ (OPTION_TYPE a none retv)) := by
  rintro ⟨⟨x,rfl,h⟩,hn,hf⟩
  apply option_failure x
  apply cfApp.app_weaken _ _ _ _ _ _ (openIn_STDIO_spec p s x fs ⟨h,hf⟩)
  intro r t a
  cases r with
  | Val i =>
    obtain ⟨_,_,_,b,_⟩ := a
    exact (hn ((pureL _ _ _).mp b).1.2).elim
  | Exn y =>
    obtain ⟨⟨e,_⟩,u⟩ := (pureL _ _ _).mp a
    exact ⟨e,(pureR _ _ _).mpr ⟨u,rfl⟩⟩
  | _ => exact a

/- HOL4: OPTION_TYPE FILENAME (SOME s) fnv ∧ inFS_fname fs s ∧ hasFreeFD fs ∧
  file_content fs s = SOME text ⇒
  app (p:'ffi ffi_proj) TextIO_open_option_v [fnv]
    (STDIO fs)
    [HOL4 proof text removed]
       [HOL4 proof text removed]
       [HOL4 proof text removed]
       [HOL4 proof text removed]
          sub_spec f p is (nextFD fs))) -/
theorem open_option_SOME (p : ffi_proj φ) (s : mlstring) (fnv : v) (fs : IO_fs)
    (text : List char) :
    OPTION_TYPE FILENAME (some s) fnv ∧ inFS_fname fs s ∧ hasFreeFD fs ∧
    file_content fs s = some text →
    app p TextIO_open_option_v [fnv] (STDIO fs)
      (POSTv fun retv => SEP_EXISTS fun is : v => SEP_EXISTS fun f : v =>
        STDIO (openFileFS s fs ReadMode 0) ⋆ₕ
        INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0) ⋆ₕ
        &ₕ (OPTION_TYPE (PAIR_TYPE (fun (_ : Unit) w => w = is) (fun (_ : Unit) w => w = f))
              (some ((), ())) retv ∧
            sub_spec f p is (nextFD fs))) := by
  rintro ⟨⟨x,rfl,h⟩,_,hf,ht⟩
  apply option_file x (openIn_spec_str p s x fs text ⟨h,hf,ht⟩)
  intro i f k t a
  refine ⟨i,f,(pureR _ _ _).mpr ⟨a,⟨_,rfl,i,f,rfl,rfl,rfl⟩,?_⟩⟩
  rintro g rest u ⟨hu,b,c,d⟩
  rw [show u = Conv none [] from hu]
  apply k
  apply cfApp.app_weaken _ _ _ _ _ _ (closeIn_spec_str p i _ rest g ⟨b,c⟩)
  intro r t a
  cases r with
  | Exn y => exact (((pureL _ _ _).mp a).1.2 d).elim
  | _ => exact a

/- HOL4: ∀s fs fd k.
    app (p:'ffi ffi_proj) TextIO_consume_rest_v [is]
      (STDIO (forwardFD fs fd k) * INSTREAM_STR fd is s (forwardFD fs fd k))
      (POSTv retv. STDIO (fastForwardFD fs fd)) -/
theorem consume_rest_spec (p : ffi_proj φ) (is : v) :
    ∀ (s : List char) (fs : IO_fs) (fd k : Nat),
      app p TextIO_consume_rest_v [is]
        (STDIO (forwardFD fs fd k) ⋆ₕ INSTREAM_STR fd is s (forwardFD fs fd k))
        (POSTv fun _ => STDIO (fastForwardFD fs fd)) := by
  intro s fs fd
  induction s with
  | nil =>
    intro k
    apply consumeStep is (input1_spec_str p is (forwardFD fs fd k) fd [])
    rintro x t ⟨n,a⟩
    obtain ⟨⟨i,j,d,h,b⟩,c⟩ := (pureR _ _ _).mp a
    rw [forwardFD_o] at h b
    rw [finishPos b] at h
    exact .inl ⟨c,i,j,d,h,fun _ => True,trivial⟩
  | cons y ys ih =>
    intro k
    apply consumeStep is (input1_spec_str p is (forwardFD fs fd k) fd (y :: ys))
    rintro x t ⟨n,a⟩
    obtain ⟨h,c⟩ := (pureR _ _ _).mp a
    obtain ⟨z,rfl,_⟩ := c
    rw [forwardFD_o] at h
    exact .inr ⟨z,_,rfl,h,ih (k+n)⟩

/- HOL4: hasFreeFD fs ⇒
  STDIO (forwardFD (openFileFS s fs ReadMode 0) (nextFD fs) k with
   infds updated_by ADELKEY (nextFD fs)) ==>> STDIO fs * GC -/
theorem STDIO_ADELKEY (fs : IO_fs) (s : mlstring) (k : Nat) :
    hasFreeFD fs →
    (STDIO (IO_fs.infds_fupd (ADELKEY (nextFD fs))
        (forwardFD (openFileFS s fs ReadMode 0) (nextFD fs) k)) ⟹ₕ
      STDIO fs ⋆ₕ GC) := by
  intro h
  unfold IO_fs.infds_fupd
  rw [forwardFD_ADELKEY_same,openFileFS_ADELKEY_nextFD _ _ _ _ (nextFD_maxFD fs h)]
  exact addGC _

/- HOL4: OPTION_TYPE b NONE fnv ∧
  stdin_content fs = SOME text ⇒
  app (p:'ffi ffi_proj) TextIO_open_option_v [fnv]
    (STDIO fs)
    [HOL4 proof text removed]
       [HOL4 proof text removed]
       [HOL4 proof text removed]
          sub_spec_none f p is)) -/
theorem open_option_NONE {α : Type} (p : ffi_proj φ) (b : α → v → Prop) (fnv : v) (fs : IO_fs)
    (text : List char) :
    OPTION_TYPE b none fnv ∧ stdin_content fs = some text →
    app p TextIO_open_option_v [fnv] (STDIO fs)
      (POSTv fun retv => SEP_EXISTS fun is : v => SEP_EXISTS fun f : v =>
        STDIO fs ⋆ₕ INSTREAM_STR 0 is text fs ⋆ₕ
        &ₕ (OPTION_TYPE (PAIR_TYPE (fun (_ : Unit) w => w = is) (fun (_ : Unit) w => w = f))
              (some ((), ())) retv ∧
            sub_spec_none f p is)) := by
  rintro ⟨h,ht⟩
  rw [show fnv = noneV from h]
  apply option_stdin (openStdIn_spec_str p fs text _ ⟨ht,rfl⟩)
  intro i f k t a
  refine ⟨i,f,(pureR _ _ _).mpr ⟨a,⟨_,rfl,i,f,rfl,rfl,rfl⟩,?_⟩⟩
  intro g rest u n hu
  rw [show u = Conv none [] from hu]
  exact k _ _ (consume_rest_spec p i rest g 0 n)

/- HOL4: inFS_fname fs fname ∧ consistentFS fs ⇒
  ∃s. file_content fs fname = SOME s -/
theorem inFS_fname_file_content_SOME (fs : IO_fs) (fname : mlstring) :
    inFS_fname fs fname ∧ consistentFS fs → ∃ s, file_content fs fname = some s := by
  exact contentSome fs fname

end TextIOProof

namespace Aux.M7PartA
open TextIOProof
open HOL mlstring cfHeapsBase set_sep semanticPrimitives ml_monadBase
open ml_translator (STRING_TYPE NUM UNIT_TYPE)
open fsFFI Marshalling TextIOProg
open fsFFIProps hiding lineForwardFD
variable {φ : Type}

set_option autoImplicit false
open cfMain (FFI_part_hprop)
open cfLetAuto (VALID_HEAP HPROP_INJ)
open cfApp (app)
open ml_translator (CHAR BOOL LIST_TYPE PAIR_TYPE Arrow Eval)
open std_prelude (OPTION_TYPE SUM_TYPE)
open ml_monad_translator (EvalM MONAD)
open mllist (takeUntil dropUntil foldl)
open misc (insert_atI splitlines Lnext_pos)
open ast (App Opapp Var)
open «namespace» (nsLookup Long Short)

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
local prefix:max "&ₕ" => set_sep.cond

def readToEnd (p : ffi_proj φ) (op : v) (args : v → List v) (text : List char)
    (fs : IO_fs) (fd : Nat) (B : v → Prop) :=
  ∀ i, app p op (args i) (STDIO fs ⋆ₕ INSTREAM_STR fd i text fs)
    (POSTv fun y => SEP_EXISTS fun k : Nat =>
      (STDIO (forwardFD fs fd k) ⋆ₕ INSTREAM_STR fd i [] (forwardFD fs fd k)) ⋆ₕ &ₕ (B y))

variable {op file : v} {args : v → List v} {fs : IO_fs} {p : ffi_proj φ}
variable {s : mlstring} {text : List char} {B : v → Prop} {R : v → hprop}

theorem stdinRun {α : Type} {a : α → v → Prop} (h : OPTION_TYPE a none file)
    (ht : stdin_content fs = some text)
    (run : readToEnd p op args text fs 0 B)
    (post : ∀ y, B y → STDIO (fastForwardFD fs 0) ⟹ₕ R (someV y)) :
    withStream p file op args (STDIO fs) R := by
  refine ⟨_,open_option_NONE p a file fs text ⟨h,ht⟩,?_⟩
  rintro x t ⟨i0,c0,b⟩
  obtain ⟨j,⟨_,rfl,i,c,rfl,rfl,rfl⟩,close⟩ := (pureR _ _ _).mp b
  refine .inr ⟨i,c,_,_,rfl,j,run i,?_⟩
  intro y
  apply appCases
  rintro u ⟨k,g⟩
  obtain ⟨v,d⟩ := (pureR _ _ _).mp g
  exact ⟨_,v,valueWeaken (close fs [] _ k rfl) (fun _ => post y d)⟩

theorem missingRun (h : OPTION_TYPE FILENAME (some s) file)
    (hf : hasFreeFD fs) (hn : ¬ inFS_fname fs s) (post : STDIO fs ⟹ₕ R noneV) :
    withStream p file op args (STDIO fs) R := by
  refine ⟨_,open_option_SOME_fail p s file fs FILENAME ⟨h,hn,hf⟩,?_⟩
  intro x t b
  obtain ⟨j,d⟩ := (pureR _ _ _).mp b
  exact .inl ⟨d,post t j⟩

theorem fileRun (h : OPTION_TYPE FILENAME (some s) file) (hf : hasFreeFD fs)
    (hs : STD_streams fs) (cons : consistentFS fs)
    (hn : inFS_fname fs s) (ht : file_content fs s = some text)
    (run : readToEnd p op args text (openFileFS s fs ReadMode 0) (nextFD fs) B)
    (post : ∀ y, B y → STDIO fs ⟹ₕ R (someV y)) :
    withStream p file op args (STDIO fs) R := by
  refine ⟨_,open_option_SOME p s file fs text ⟨h,hn,hf,ht⟩,?_⟩
  rintro x t ⟨i0,c0,b⟩
  obtain ⟨j,⟨_,rfl,i,c,rfl,rfl,rfl⟩,close⟩ := (pureR _ _ _).mp b
  refine .inr ⟨i,c,_,_,rfl,j,run i,?_⟩
  intro y
  apply appCases
  rintro u ⟨k,g⟩
  obtain ⟨v,d⟩ := (pureR _ _ _).mp g
  have bound := nextFD_maxFD fs hf
  refine ⟨_,v,valueWeaken (close _ [] _ ⟨rfl,STD_streams_nextFD _ hs,?_,?_⟩) ?_⟩
  · simpa [forwardFD,openFileFS_maxFD] using bound
  · exact (validFileFD_forwardFD ..).mpr (validFileFD_nextFD _ _ _ ⟨hn,cons,bound⟩)
  · intro w t e
    obtain ⟨_,io⟩ := (pureL _ _ _).mp e
    rw [forwardFD_ADELKEY_same,openFileFS_ADELKEY_nextFD _ _ _ _ bound] at io
    exact post y d t io

theorem noContent (hn : ¬ inFS_fname fs s) : file_content fs s = none := by
  unfold file_content
  cases e : ALOOKUP fs.files s with
  | none => rfl
  | some v => exact (hn ⟨_,e⟩).elim

theorem useConsistent {f x : v} {xs : List v} {Q : res → hprop}
    (g : STD_streams fs → consistentFS fs → app p f (x::xs) (STDIO fs) Q) :
    app p f (x::xs) (STDIO fs) Q := by
  apply stdApp
  intro hs
  exact appIntro (fun t a => ((pureR _ _ t).mp ((congrFun (STDIO_consistentFS fs) t).mp a)).2) (g hs)

theorem linesRead {c : char} {fd : Nat} (h : ∀ i, app p op (args i)
    (STDIO fs ⋆ₕ INSTREAM_LINES c fd i (lines_of_gen c (implode text)) fs)
    (POSTv fun y => SEP_EXISTS fun k : Nat =>
      STDIO (forwardFD fs fd k) ⋆ₕ INSTREAM_LINES c fd i [] (forwardFD fs fd k) ⋆ₕ &ₕ (B y))) :
    readToEnd p op args text fs fd B := by
  intro i
  specialize h i
  cases e : args i
  · rw [e,app] at h; exact h.elim
  rw [e] at h
  apply appCases
  intro t a
  refine ⟨_,toLines c t a,valueWeaken h ?_⟩
  rintro y u ⟨k,b⟩
  obtain ⟨⟨l,r,d,z,s,w⟩,e⟩ := (pureR _ _ _).mp b
  obtain ⟨q,a⟩ := (pureR _ _ _).mp w
  have eq := (lines_of_gen_nil ..).mp a
  change implode s = implode [] at eq
  cases eq
  exact ⟨k,(pureR _ _ _).mpr ⟨⟨l,r,d,z,q⟩,e⟩⟩

theorem tokensRead {α : Type} {f : char → Prop} {a : α → v → Prop} {g : mlstring → α}
    {c : char} {cv fv gv : v} {fd : Nat}
    (h : CHAR c cv ∧ Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c) :
    readToEnd p TextIO_inputAllTokens_v (fun i => [cv,i,fv,gv]) text fs fd
      (LIST_TYPE (LIST_TYPE a) (MAP (MAP g ∘ mlstring.tokens f) (lines_of_gen c (implode text)))) := by
  apply linesRead (c := c)
  intro i
  apply valueWeaken (inputAllTokens_spec p c cv i fv gv f a g _ _ _ h)
  intro y t b
  rw [fastAsForward] at b
  exact ⟨_,b⟩

end Aux.M7PartA

namespace TextIOProof
open Aux.M7PartA
open HOL mlstring cfHeapsBase set_sep semanticPrimitives ml_monadBase
open ml_translator (STRING_TYPE NUM UNIT_TYPE)
open fsFFI Marshalling TextIOProg
open fsFFIProps hiding lineForwardFD
variable {φ : Type}

set_option autoImplicit false
open cfMain (FFI_part_hprop)
open cfLetAuto (VALID_HEAP HPROP_INJ)
open cfApp (app)
open ml_translator (CHAR BOOL LIST_TYPE PAIR_TYPE Arrow Eval)
open std_prelude (OPTION_TYPE SUM_TYPE)
open ml_monad_translator (EvalM MONAD)
open mllist (takeUntil dropUntil foldl)
open misc (insert_atI splitlines Lnext_pos)
open ast (App Opapp Var)
open «namespace» (nsLookup Long Short)

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
local prefix:max "&ₕ" => set_sep.cond

/- HOL4: CHAR c0 c0v ∧
  OPTION_TYPE FILENAME (SOME fname) fnamev ∧ hasFreeFD fs ∧
  (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputAllTokensFrom_v
    [c0v; fnamev; fv; gv]
    (STDIO fs)
    (POSTv sv. &OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
           (if inFS_fname fs fname then
              SOME(MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname))
            else NONE) sv * STDIO fs) -/
theorem inputAllTokensFrom_SOME {α : Type} (p : ffi_proj φ) (c0 : char) (c0v fnamev fv gv : v)
    (fname : mlstring) (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (fs : IO_fs) :
    CHAR c0 c0v ∧ OPTION_TYPE FILENAME (some fname) fnamev ∧ hasFreeFD fs ∧
    Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 →
    app p TextIO_inputAllTokensFrom_v [c0v, fnamev, fv, gv] (STDIO fs)
      (POSTv fun sv =>
        &ₕ (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
          (if inFS_fname fs fname then
            some (MAP (MAP g ∘ mlstring.tokens f) (all_lines_file_gen c0 fs fname))
           else none) sv) ⋆ₕ
        STDIO fs) := by
  rintro ⟨hc,h,hf,ha,hg,hd⟩
  apply useConsistent
  intro hs cons
  apply use_inputAllTokensFrom c0v fnamev fv gv
  by_cases he : inFS_fname fs fname
  · obtain ⟨text,ht⟩ := contentSome fs fname ⟨he,cons⟩
    rw [if_pos he,all_lines_file_gen_lines_of_gen _ _ _ _ ht]
    refine fileRun h hf hs cons he ht (tokensRead (f := f) (g := g) (a := a) ⟨hc,ha,hg,hd⟩) ?_
    intro y d t io
    exact (pureL _ _ _).mpr ⟨⟨y,rfl,d⟩,io⟩
  · rw [if_neg he]
    apply missingRun h hf he
    intro t io
    exact (pureL _ _ _).mpr ⟨rfl,io⟩

/- HOL4: fs with infds updated_by AFUPDKEY k f =
  fs with infds := AFUPDKEY k f fs.infds -/
theorem fs_with_infds_updated_by (fs : IO_fs) (k : Nat)
    (f : inode × mode × Nat → inode × mode × Nat) :
    IO_fs.infds_fupd (AFUPDKEY k f) fs = { fs with infds := AFUPDKEY k f fs.infds } := by
  rfl

/- HOL4: ∃k. STDIO (fastForwardFD fs 0) *
      INSTREAM_STR 0 is rest (fastForwardFD fs 0) ==>>
      STDIO (forwardFD fs 0 k) *
      INSTREAM_STR 0 is rest (forwardFD fs 0 k) -/
theorem STDIO_INSTREAM_STR_fastForwardFD_forwardFD (fs : IO_fs) (is : v) (rest : List char) :
    ∃ k : Nat,
      (STDIO (fastForwardFD fs 0) ⋆ₕ INSTREAM_STR 0 is rest (fastForwardFD fs 0) ⟹ₕ
       STDIO (forwardFD fs 0 k) ⋆ₕ INSTREAM_STR 0 is rest (forwardFD fs 0 k)) := by
  rw [fastAsForward]
  exact ⟨_,fun _ h => h⟩

/- HOL4: CHAR c0 c0v ∧
  OPTION_TYPE FILENAME NONE fnamev ∧ stdin_content fs = SOME text ∧
  (CHAR --> BOOL) f fv ∧ (STRING_TYPE --> (a:'a->v->bool)) g gv ∧ f c0
  ⇒
  app (p:'ffi ffi_proj) TextIO_inputAllTokensFrom_v
    [c0v; fnamev; fv; gv]
    (STDIO fs)
    (POSTv sv.
       [HOL4 proof text removed]
       &OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
         (SOME(MAP (MAP g o tokens f) (lines_of_gen c0 (implode text)))) sv) -/
theorem inputAllTokensFrom_NONE {α : Type} (p : ffi_proj φ) (c0 : char) (c0v fnamev fv gv : v)
    (text : List char) (f : char → Prop) (a : α → v → Prop) (g : mlstring → α) (fs : IO_fs) :
    CHAR c0 c0v ∧ OPTION_TYPE FILENAME none fnamev ∧ stdin_content fs = some text ∧
    Arrow CHAR BOOL f fv ∧ Arrow STRING_TYPE a g gv ∧ f c0 →
    app p TextIO_inputAllTokensFrom_v [c0v, fnamev, fv, gv] (STDIO fs)
      (POSTv fun sv =>
        STDIO (fastForwardFD fs 0) ⋆ₕ
        &ₕ (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
          (some (MAP (MAP g ∘ mlstring.tokens f) (lines_of_gen c0 (implode text)))) sv)) := by
  rintro ⟨hc,h,ht,ha,hg,hd⟩
  apply use_inputAllTokensFrom c0v fnamev fv gv
  refine stdinRun h ht (tokensRead (f := f) (g := g) (a := a) ⟨hc,ha,hg,hd⟩) ?_
  intro y d t io
  exact (pureR _ _ _).mpr ⟨io,y,rfl,d⟩

/- HOL4: CHAR c0 c0v ⇒
  app (p:'ffi ffi_proj) TextIO_inputLineWith_v [c0v; is]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         & (OPTION_TYPE STRING_TYPE (oHD lines) v ∧
            ∀s. oHD lines = SOME s ⇒ ∃s0. s = s0 ^ toString c0)) -/
theorem inputLineWith_spec_lines_and_terminator (p : ffi_proj φ) (c0 : char) (c0v is : v)
    (fs : IO_fs) (fd : Nat) (lines : List mlstring) :
    CHAR c0 c0v →
    app p TextIO_inputLineWith_v [c0v, is] (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES c0 fd is (TL lines) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE STRING_TYPE (oHD lines) v ∧
          ∀ s, oHD lines = some s → ∃ s0, s = strcat s0 (chr_to_str c0))) := by
  intro h
  apply appCases
  rintro t ⟨i,j,d,a,s,b⟩
  obtain ⟨y,rfl⟩ := (pureR _ _ _).mp b
  obtain ⟨l,r,rfl,g,e⟩ := split_exists c0 s
  refine ⟨_,⟨i,j,d,a,y⟩,valueWeaken (inputLineWith_spec_STR p c0 c0v is l r fs fd ⟨h,e,g⟩) ?_⟩
  rintro v t ⟨k,i,j,u,x,z⟩
  obtain ⟨m,b⟩ := (pureL _ _ _).mp x
  refine ⟨k,(pureR _ _ _).mpr ⟨⟨i,j,u,b,TL r,(pureR _ _ _).mpr ⟨z,?_⟩⟩,?_,?_⟩⟩
  all_goals rw [lineDesc _ _ _ e g]
  · split
    · rename_i d
      rw [d.2,TL]
      exact (lines_of_gen_nil ..).mpr rfl
    · rfl
  · cases l <;> cases r <;> simp [oHD,chr_to_str,strcat,concat,MAP,FLAT,strlit] at m ⊢ <;> exact m
  · split
    · simp [oHD]
    · intro s a
      exact ⟨_,(Option.some.inj a).symm⟩

/- HOL4: app (p:'ffi ffi_proj) TextIO_inputLine_v [is]
     (STDIO fs * INSTREAM_LINES #"\n" fd is lines fs)
     (POSTv v.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         INSTREAM_LINES #"\n" fd is (TL lines) (forwardFD fs fd k) *
         & (OPTION_TYPE STRING_TYPE (oHD lines) v ∧
            ∀s. oHD lines = SOME s ⇒ ∃s0. s = s0 ^ toString #"\n")) -/
theorem inputLine_spec_lines_and_terminator (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat)
    (lines : List mlstring) :
    app p TextIO_inputLine_v [is] (STDIO fs ⋆ₕ INSTREAM_LINES (chr '\n') fd is lines fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES (chr '\n') fd is (TL lines) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE STRING_TYPE (oHD lines) v ∧
          ∀ s, oHD lines = some s → ∃ s0, s = strcat s0 (chr_to_str (chr '\n')))) := by
  exact via_inputLine is (inputLineWith_spec_lines_and_terminator p (chr '\n') _ is fs fd lines rfl)

/- HOL4: CHAR c0 c0v ⇒
  app (p:'ffi ffi_proj) TextIO_inputLineWith_v [c0v; is]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         & (OPTION_TYPE STRING_TYPE (oHD lines) v)) -/
theorem inputLineWith_spec_lines (p : ffi_proj φ) (c0 : char) (c0v is : v)
    (fs : IO_fs) (fd : Nat) (lines : List mlstring) :
    CHAR c0 c0v →
    app p TextIO_inputLineWith_v [c0v, is] (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES c0 fd is (TL lines) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE STRING_TYPE (oHD lines) v)) := by
  intro h
  apply valueWeaken (inputLineWith_spec_lines_and_terminator p c0 c0v is fs fd lines h)
  rintro v t ⟨k,a⟩
  obtain ⟨g,b,_⟩ := (pureR _ _ _).mp a
  exact ⟨k,(pureR _ _ _).mpr ⟨g,b⟩⟩

/- HOL4: app (p:'ffi ffi_proj) TextIO_inputLine_v [is]
     (STDIO fs * INSTREAM_LINES #"\n" fd is lines fs)
     (POSTv v.
       [HOL4 proof text removed]
         [HOL4 proof text removed]
         INSTREAM_LINES #"\n" fd is (TL lines) (forwardFD fs fd k) *
         & (OPTION_TYPE STRING_TYPE (oHD lines) v)) -/
theorem inputLine_spec_lines (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat)
    (lines : List mlstring) :
    app p TextIO_inputLine_v [is] (STDIO fs ⋆ₕ INSTREAM_LINES (chr '\n') fd is lines fs)
      (POSTv fun v => SEP_EXISTS fun k : Nat =>
        STDIO (forwardFD fs fd k) ⋆ₕ
        INSTREAM_LINES (chr '\n') fd is (TL lines) (forwardFD fs fd k) ⋆ₕ
        &ₕ (OPTION_TYPE STRING_TYPE (oHD lines) v)) := by
  apply valueWeaken (inputLine_spec_lines_and_terminator p is fs fd lines)
  rintro v t ⟨k,a⟩
  obtain ⟨g,b,_⟩ := (pureR _ _ _).mp a
  exact ⟨k,(pureR _ _ _).mpr ⟨g,b⟩⟩

/- HOL4: !lines acc accv fs.
    CHAR c0 c0v ∧
    LIST_TYPE STRING_TYPE acc accv ==>
    app (p:'ffi ffi_proj) TextIO_inputLines_aux_v
     [c0v; is; accv]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
            [HOL4 proof text removed]
                [HOL4 proof text removed]
                [HOL4 proof text removed]
                & LIST_TYPE STRING_TYPE (REVERSE acc ++ lines) v) -/
theorem inputLines_aux_spec (p : ffi_proj φ) (c0 : char) (c0v is : v) (fd : Nat) :
    ∀ (lines acc : List mlstring) (accv : v) (fs : IO_fs),
      CHAR c0 c0v ∧ LIST_TYPE STRING_TYPE acc accv →
      app p TextIO_inputLines_aux_v [c0v, is, accv]
        (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
        (POSTv fun v => SEP_EXISTS fun k : Nat =>
          STDIO (forwardFD fs fd k) ⋆ₕ
          INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) ⋆ₕ
          &ₕ (LIST_TYPE STRING_TYPE (REVERSE acc ++ lines) v)) := by
  intro lines
  induction lines with
  | nil =>
    rintro acc accv fs ⟨hc,ha⟩
    apply step_inputLines_aux c0v is accv (inputLineWith_spec_lines p c0 c0v is fs fd [] hc)
    rintro x t ⟨k,b⟩
    obtain ⟨u,h⟩ := (pureR _ _ _).mp b
    refine .inl ⟨h,_,u,valueWeaken (Aux.M6PartD.runReverse p STRING_TYPE _ acc accv ha) ?_⟩
    intro v j w
    obtain ⟨d,z⟩ := (pureL _ _ _).mp w
    exact ⟨k,(pureR _ _ _).mpr ⟨z,by simpa [REVERSE,MAP] using d⟩⟩
  | cons y ys ih =>
    rintro acc accv fs ⟨hc,ha⟩
    apply step_inputLines_aux c0v is accv (inputLineWith_spec_lines p c0 c0v is fs fd (y::ys) hc)
    rintro x t ⟨k,b⟩
    obtain ⟨u,z,rfl,hz⟩ := (pureR _ _ _).mp b
    refine .inr ⟨z,_,rfl,u,valueWeaken (ih (y :: acc) (consV z accv)
      (forwardFD fs fd k) ⟨hc,z,accv,rfl,hz,ha⟩) ?_⟩
    rintro v j ⟨m,w⟩
    rw [forwardFD_o] at w
    exact ⟨k+m,by simpa [REVERSE,MAP] using w⟩

/- HOL4: CHAR c0 c0v ==>
   app (p:'ffi ffi_proj) TextIO_inputLines_v
     [c0v; is]
     (STDIO fs * INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
         [HOL4 proof text removed]
         INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) *
         & LIST_TYPE STRING_TYPE lines v) -/
theorem inputLines_spec (p : ffi_proj φ) (c0 : char) (c0v is : v) (fs : IO_fs) (fd : Nat)
    (lines : List mlstring) :
    CHAR c0 c0v →
    app p TextIO_inputLines_v [c0v, is] (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is lines fs)
      (POSTv fun v =>
        STDIO (fastForwardFD fs fd) ⋆ₕ
        INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) ⋆ₕ
        &ₕ (LIST_TYPE STRING_TYPE lines v)) := by
  intro h
  apply via_inputLines
  apply valueWeaken (inputLines_aux_spec p c0 c0v is fd lines [] nilV fs ⟨h,rfl⟩)
  rintro v t ⟨k,b⟩
  obtain ⟨u,a⟩ := (pureR _ _ _).mp b
  have ⟨i,j,_,_,r,w⟩ := u
  obtain ⟨z,d⟩ := (pureR _ _ _).mp w
  have e := (lines_of_gen_nil ..).mp d
  change implode r = implode [] at e
  cases e
  rw [← finishPos z]
  exact (pureR _ _ _).mpr ⟨u,a⟩

/- HOL4: CHAR c0 c0v ∧
   FILENAME f fv /\ hasFreeFD fs
   ⇒
   app (p:'ffi ffi_proj) TextIO_inputLinesFile_v
     [c0v ; fv]
     (STDIO fs)
     (POSTv sv. &OPTION_TYPE (LIST_TYPE STRING_TYPE)
            (if inFS_fname fs f then
               SOME(all_lines_file_gen c0 fs f)
             else NONE) sv
             * STDIO fs) -/
theorem inputLinesFile_spec (p : ffi_proj φ) (c0 : char) (c0v fv : v) (f : mlstring)
    (fs : IO_fs) :
    CHAR c0 c0v ∧ FILENAME f fv ∧ hasFreeFD fs →
    app p TextIO_inputLinesFile_v [c0v, fv] (STDIO fs)
      (POSTv fun sv =>
        &ₕ (OPTION_TYPE (LIST_TYPE STRING_TYPE)
          (if inFS_fname fs f then some (all_lines_file_gen c0 fs f) else none) sv) ⋆ₕ
        STDIO fs) := by
  rintro ⟨hc,h,hf⟩
  apply stdApp
  intro hs
  apply appIntro (b := consistentFS fs) (by
    intro t a
    rw [STDIO_consistentFS] at a
    exact ((pureR _ _ _).mp a).2)
  intro cons
  apply check_inputLinesFile
  by_cases hn : inFS_fname fs f
  · rw [if_pos hn]
    refine .inr ⟨_,openIn_spec_lines p f fv fs c0 ⟨h,hf,hn⟩,?_⟩
    intro i
    refine ⟨_,inputLines_spec p c0 c0v i _ _ _ hc,?_⟩
    intro y
    apply appCases
    intro t b
    obtain ⟨io,hy⟩ := (pureR _ _ _).mp b
    rw [fastAsForward] at io
    have bound := nextFD_maxFD fs hf
    refine ⟨_,io,?_⟩
    apply cfApp.app_weaken _ _ _ _ _ _ (closeIn_spec_lines p i c0 _ [] _
      ⟨STD_streams_nextFD _ hs,by simpa [forwardFD,openFileFS_maxFD] using bound⟩)
    intro r t e
    cases r with
    | Val u =>
      obtain ⟨_,z⟩ := (pureL _ _ _).mp e
      rw [forwardFD_ADELKEY_same,openFileFS_ADELKEY_nextFD _ _ _ _ bound] at z
      exact (pureL _ _ _).mpr ⟨⟨y,rfl,hy⟩,z⟩
    | Exn u =>
      exact (((pureL _ _ _).mp e).1.2 ((validFileFD_forwardFD ..).mpr
        (validFileFD_nextFD _ _ _ ⟨hn,cons,bound⟩))).elim
    | _ => exact e
  · rw [if_neg hn]
    left
    apply cfApp.app_weaken _ _ _ _ _ _ (openIn_STDIO_spec p f fv fs ⟨h,hf⟩)
    intro r t b
    cases r with
    | Val i =>
      obtain ⟨_,_,_,d,_⟩ := b
      exact (hn ((pureL _ _ _).mp d).1.2).elim
    | Exn y =>
      obtain ⟨⟨e,_⟩,u⟩ := (pureL _ _ _).mp b
      exact ⟨e,(pureL _ _ _).mpr ⟨rfl,u⟩⟩
    | _ => exact b

/- HOL4: CHAR c0 c0v ∧
  stdin_content fs = SOME text
  ⇒
   app (p:'ffi ffi_proj) TextIO_inputLinesStdIn_v
     [c0v]
     (STDIO fs)
     (POSTv sv.
       & LIST_TYPE STRING_TYPE (lines_of_gen c0 (implode text)) sv
       * STDIO (fastForwardFD fs 0)) -/
theorem inputLinesStdIn_spec (p : ffi_proj φ) (c0 : char) (c0v : v) (fs : IO_fs)
    (text : List char) :
    CHAR c0 c0v ∧ stdin_content fs = some text →
    app p TextIO_inputLinesStdIn_v [c0v] (STDIO fs)
      (POSTv fun sv =>
        &ₕ (LIST_TYPE STRING_TYPE (lines_of_gen c0 (implode text)) sv) ⋆ₕ
        STDIO (fastForwardFD fs 0)) := by
  rintro ⟨hc,ht⟩
  apply via_inputLinesStdIn c0v (openStdIn_spec_lines p fs text _ c0 ⟨ht,rfl⟩)
  intro is
  apply cfHeaps.local_gc_post _ _ _ _ (cfApp.app_local _ _ _ (by simp))
    (inputLines_spec p c0 c0v is fs 0 _ hc)
  intro r t h
  cases r with
  | Val v =>
    obtain ⟨⟨i,j,d,a,_⟩,g⟩ := (pureR _ _ _).mp h
    exact ⟨i,j,d,(pureL _ _ _).mpr ⟨g,a⟩,fun _ => True,trivial⟩
  | _ => exact addGC _ t h

/- HOL4: ∀arrv arr.
  app (p:'ffi ffi_proj) TextIO_extend_array_v [arrv] (W8ARRAY arrv arr)
        (POSTv v. W8ARRAY v (arr ++ (REPLICATE (LENGTH arr) 0w))) -/
theorem extend_array_spec (p : ffi_proj φ) :
    ∀ (arrv : v) (arr : List word8),
      app p TextIO_extend_array_v [arrv] (W8ARRAY arrv arr)
        (POSTv fun v => W8ARRAY v (arr ++ REPLICATE (LENGTH arr) (n2w 0))) := by
  intro a xs
  apply cfHeaps.local_gc_post _ _ _ _ (cfApp.app_local _ _ _ (by simp)) (extendBytes p a xs)
  intro r s h
  cases r with
  | Val y =>
    obtain ⟨i,j,d,u,z⟩ := h
    exact ⟨j,i,swapSplit d,z,W8ARRAY a xs,u⟩
  | _ => exact addGC _ s h

/- HOL4: ∀xs ys.
    MAP (n2w ∘ ORD) xs = ys : word8 list ⇒
    xs = MAP (CHR o w2n) ys -/
theorem map_n2w_ord :
    ∀ (xs : List char) (ys : List word8),
      MAP (n2w ∘ ORD) xs = ys → xs = MAP (CHR ∘ w2n) ys := by
  rintro xs ys rfl
  exact (MAP_MAP_n2w_ORD.2 xs).symm

/- HOL4: ∀fd is text fs ne ie.
    app (p:'ffi ffi_proj) TextIO_inputBuff_v [is]
      (STDIO fs * INSTREAM_STR' fd is text fs ne ie)
      (POSTv v.
         SEP_EXISTS xs ys.
           & (text = xs ++ ys ∧
              STRING_TYPE (implode xs) v ∧
              (ne ⇒ LENGTH ys < LENGTH text)) *
           INSTREAM_STR' fd is ys fs F T *
           STDIO fs) -/
theorem inputBuff_spec (p : ffi_proj φ) :
    ∀ (fd : Nat) (is : v) (text : List char) (fs : IO_fs) (ne ie : Prop),
      app p TextIO_inputBuff_v [is] (STDIO fs ⋆ₕ INSTREAM_STR' fd is text fs ne ie)
        (POSTv fun v => SEP_EXISTS fun xs : List char => SEP_EXISTS fun ys : List char =>
          &ₕ (text = xs ++ ys ∧ STRING_TYPE (implode xs) v ∧ (ne → LENGTH ys < LENGTH text)) ⋆ₕ
          INSTREAM_STR' fd is ys fs False True ⋆ₕ
          STDIO fs) := by
  intro fd is text fs ne ie
  apply appCases
  rintro t ⟨i,j,d,io,q,a,l,h⟩
  obtain ⟨⟨rr,r,wr,w,b,xs,f,hb⟩,rfl,hn,_,g,m⟩ := (pureR _ _ _).mp h
  obtain ⟨⟨rfl,st,inv⟩,z⟩ := unpackCells.mp hb
  obtain ⟨lo,hi,hw,_,_,bd,le,_,_,eq⟩ := inv
  refine ⟨_,⟨i,j,d,io,z⟩,valueWeaken (buffStep p (STDIO fs) f rr wr b r w xs le bd) ?_⟩
  intro y u hu
  obtain ⟨s,i,j,d,io,z⟩ := (pureL _ _ _).mp hu
  rw [← eq,MAP_MAP_n2w_ORD.2] at s
  have inv' : instream_buffered_inv w w xs (MAP (n2w ∘ ORD) ([] : List char)) := by
    refine ⟨lo,hi,hw,hw,bd,bd,Nat.le_refl _,by simp [MAP,LENGTH],?_,by simp [MAP,TAKE]⟩
    exact Nat.lt_of_lt_of_le (show 0 < 1028 by decide) lo
  refine ⟨a,l,j,i,swapSplit d,(pureL _ _ _).mpr ⟨⟨rfl,s,?_⟩,
    q ++ a,[],l,(pureR _ _ _).mpr ⟨⟨rr,w,wr,w,b,xs,f,unpackCells.mpr ⟨⟨rfl,st,inv'⟩,z⟩⟩,
      rfl,by simp,by simp,?_,m⟩⟩,io⟩
  · intro he
    have ha := List.length_pos_iff.mpr (hn he)
    simp only [LENGTH,List.length_append]
    omega
  · simpa [LENGTH,List.append_assoc] using g

/- HOL4: ∀text acc is fd fs ne ie accv.
    LIST_TYPE STRING_TYPE acc accv ⇒
    app (p:'ffi ffi_proj) TextIO_inputAll_aux_v [is; accv]
      (STDIO fs * INSTREAM_STR' fd is text fs ne ie)
      (POSTv v.
         & STRING_TYPE (concat (REVERSE acc ++ [implode text])) v *
         INSTREAM_STR fd is [] (fastForwardFD fs fd) *
         STDIO (fastForwardFD fs fd)) -/
theorem inputAll_aux_spec (p : ffi_proj φ) :
    ∀ (text : List char) (acc : List mlstring) (is : v) (fd : Nat) (fs : IO_fs) (ne ie : Prop)
      (accv : v),
      LIST_TYPE STRING_TYPE acc accv →
      app p TextIO_inputAll_aux_v [is, accv] (STDIO fs ⋆ₕ INSTREAM_STR' fd is text fs ne ie)
        (POSTv fun v =>
          &ₕ (STRING_TYPE (mlstring.concat (REVERSE acc ++ [implode text])) v) ⋆ₕ
          INSTREAM_STR fd is [] (fastForwardFD fs fd) ⋆ₕ
          STDIO (fastForwardFD fs fd)) := by
  intro text acc is fd fs ne ie accv ha
  induction hnEq : text.length + (if ne then 0 else 1) using Nat.strongRecOn
      generalizing text acc fs ne ie accv with
  | ind n ih =>
    apply allStep is accv (inputBuff_spec p fd is text fs ne ie)
    rintro x t ⟨xs,ys,i,j,d,a,b⟩
    obtain ⟨⟨rfl,hx,lt⟩,s⟩ := (pureL _ _ _).mp a
    have hl : LIST_TYPE STRING_TYPE (implode xs :: acc) (consV x accv) :=
      ⟨x,accv,rfl,hx,ha⟩
    refine ⟨_,_,⟨j,i,swapSplit d,b,s⟩,refillBuffer_with_read_guard_spec_STR p is fs fd ys,?_⟩
    rintro y u ⟨k,w⟩
    obtain ⟨⟨l,r,e,io,g⟩,hb⟩ := (pureR _ _ _).mp w
    refine ⟨NULL ys,hb,?_,?_⟩
    · intro he
      have ey : ys = [] := by cases ys <;> first | rfl | contradiction
      subst ys
      have stream : INSTREAM_STR fd is [] (forwardFD fs fd k) r := by
        obtain ⟨q,a,b,z⟩ := g
        obtain ⟨buf,h,_,_,c,m⟩ := (pureR _ _ _).mp z
        exact ⟨q,a,b,(pureR _ _ _).mpr ⟨buf,h,c,m⟩⟩
      rw [finishPos stream] at io stream
      refine ⟨INSTREAM_STR fd is [] (fastForwardFD fs fd) ⋆ₕ STDIO (fastForwardFD fs fd),
        _,⟨r,l,swapSplit e,stream,io⟩,Aux.M6PartD.runReverse p STRING_TYPE _ _ _ hl,?_⟩
      intro z v hz
      obtain ⟨hs,hv⟩ := (pureL _ _ _).mp hz
      have hc : Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mlstring.concat
          StringProg.string_concat_v := concatArrow _
      refine ⟨_,hv,valueWeaken (arrowFrame hc hs) ?_⟩
      rintro o t ⟨ho,rr,ll,dd,ss,ii⟩
      exact ⟨rr,ll,dd,(pureL _ _ _).mpr ⟨by simpa [REVERSE] using ho,ss⟩,ii⟩
    · intro hn
      have bound : ys.length < n := by
        rw [← hnEq]
        by_cases hne : ne
        · simp only [if_pos hne,Nat.add_zero]
          exact lt hne
        · simp [hne] <;> omega
      have gg := g
      rw [INSTREAM_STR'_get_fd_content] at gg
      obtain ⟨_,c,pos,hc,le⟩ := (pureR _ _ _).mp gg
      have recStep := ih _ bound ys _ (forwardFD fs fd k) (¬ NULL ys) (NULL ys) _ hl (by simp [hn])
      rw [fastForwardFD_forwardFD fs fd c pos k ⟨hc,le⟩] at recStep
      refine ⟨STDIO (forwardFD fs fd k) ⋆ₕ INSTREAM_STR' fd is ys (forwardFD fs fd k) (¬ NULL ys) (NULL ys),⟨l,r,e,io,g⟩,?_⟩
      have join (as : List (List char)) :
          FLAT (as ++ [xs,ys]) = FLAT (as ++ [xs ++ ys]) := by
        induction as <;> simp_all only [List.nil_append,List.cons_append,FLAT,List.append_nil]
      simpa [REVERSE,mlstring.concat,MAP,join,strlit] using recStep

/- HOL4: app (p:'ffi ffi_proj) TextIO_inputAll_v [is]
    (STDIO fs * INSTREAM_STR fd is text fs)
    (POSTv v.
       & STRING_TYPE (implode text) v *
       INSTREAM_STR fd is [] (fastForwardFD fs fd) *
       STDIO (fastForwardFD fs fd)) -/
theorem inputAll_spec (p : ffi_proj φ) (is : v) (fs : IO_fs) (fd : Nat) (text : List char) :
    app p TextIO_inputAll_v [is] (STDIO fs ⋆ₕ INSTREAM_STR fd is text fs)
      (POSTv fun v =>
        &ₕ (STRING_TYPE (implode text) v) ⋆ₕ
        INSTREAM_STR fd is [] (fastForwardFD fs fd) ⋆ₕ
        STDIO (fastForwardFD fs fd)) := by
  apply via_inputAll
  have h := inputAll_aux_spec p text [] is fd fs False False nilV rfl
  simpa [INSTREAM_STR'_F_F,concat,REVERSE,MAP,FLAT,strlit] using h

/- HOL4: ∀p fs fname fnamev.
   OPTION_TYPE FILENAME (SOME fname) fnamev ∧ hasFreeFD fs
   ⇒
   app (p:'ffi ffi_proj) TextIO_inputAllFrom_v [fnamev]
     (STDIO fs)
     (POSTv sv.
        &OPTION_TYPE STRING_TYPE
           (OPTION_BIND (file_content fs fname) (SOME o implode)) sv *
        STDIO fs) -/
theorem inputAllFrom_SOME_spec :
    ∀ (p : ffi_proj φ) (fs : IO_fs) (fname : mlstring) (fnamev : v),
      OPTION_TYPE FILENAME (some fname) fnamev ∧ hasFreeFD fs →
      app p TextIO_inputAllFrom_v [fnamev] (STDIO fs)
        (POSTv fun sv =>
          &ₕ (OPTION_TYPE STRING_TYPE
            (OPTION_BIND (file_content fs fname) (some ∘ implode)) sv) ⋆ₕ
          STDIO fs) := by
  rintro p fs fname fnamev ⟨h,hf⟩
  apply useConsistent
  intro hs cons
  apply use_inputAllFrom fnamev
  by_cases he : inFS_fname fs fname
  · obtain ⟨text,ht⟩ := contentSome fs fname ⟨he,cons⟩
    rw [ht]
    refine fileRun (B := STRING_TYPE (implode text)) h hf hs cons he ht ?_ ?_
    · intro i
      apply valueWeaken (inputAll_spec p i _ _ _)
      rintro y t ⟨u,v,d,b,q⟩
      obtain ⟨a,z⟩ := (pureL _ _ _).mp b
      rw [fastAsForward] at z q
      exact ⟨_,(pureR _ _ _).mpr ⟨⟨v,u,swapSplit d,q,z⟩,a⟩⟩
    intro y d t io
    exact (pureL _ _ _).mpr ⟨⟨y,rfl,d⟩,io⟩
  · rw [noContent he]
    apply missingRun h hf he
    intro t io
    exact (pureL _ _ _).mpr ⟨rfl,io⟩

/- HOL4: ∀p fs TYPE fnamev text.
   OPTION_TYPE TYPE NONE fnamev ∧ stdin_content fs = SOME text
   ⇒
   app (p:'ffi ffi_proj) TextIO_inputAllFrom_v [fnamev]
     (STDIO fs)
     (POSTv sv.
        &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv *
        STDIO (fastForwardFD fs 0)) -/
theorem inputAllFrom_NONE_spec {α : Type} :
    ∀ (p : ffi_proj φ) (fs : IO_fs) (TYPE : α → v → Prop) (fnamev : v) (text : List char),
      OPTION_TYPE TYPE none fnamev ∧ stdin_content fs = some text →
      app p TextIO_inputAllFrom_v [fnamev] (STDIO fs)
        (POSTv fun sv =>
          &ₕ (OPTION_TYPE STRING_TYPE (some (implode text)) sv) ⋆ₕ
          STDIO (fastForwardFD fs 0)) := by
  rintro p fs TYPE fnamev text ⟨h,ht⟩
  apply use_inputAllFrom fnamev
  refine stdinRun (B := STRING_TYPE (implode text)) h ht ?_ ?_
  · intro i
    apply valueWeaken (inputAll_spec p i _ _ _)
    rintro y t ⟨u,v,d,b,q⟩
    obtain ⟨a,z⟩ := (pureL _ _ _).mp b
    rw [fastAsForward] at z q
    exact ⟨_,(pureR _ _ _).mpr ⟨⟨v,u,swapSplit d,q,z⟩,a⟩⟩
  intro y d t io
  exact (pureL _ _ _).mpr ⟨⟨y,rfl,d⟩,io⟩

/- HOL4: ∀is a f fv s y yv fs fd.
    (CHAR --> a --> a) f fv ∧ a y yv ⇒
    app (p:'ffi ffi_proj) TextIO_fold_chars_loop_v [fv; is; yv]
      (STDIO fs * INSTREAM_STR fd is s fs)
      (POSTv retv. SEP_EXISTS k.
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         &a (mllist$foldl f y s) retv) -/
theorem fold_chars_loop_thm {α : Type} (p : ffi_proj φ) :
    ∀ (is : v) (a : α → v → Prop) (f : char → α → α) (fv : v) (s : List char) (y : α) (yv : v)
      (fs : IO_fs) (fd : Nat),
      Arrow CHAR (Arrow a a) f fv ∧ a y yv →
      app p TextIO_fold_chars_loop_v [fv, is, yv] (STDIO fs ⋆ₕ INSTREAM_STR fd is s fs)
        (POSTv fun retv => SEP_EXISTS fun k : Nat =>
          STDIO (forwardFD fs fd k) ⋆ₕ
          INSTREAM_STR fd is [] (forwardFD fs fd k) ⋆ₕ
          &ₕ (a (mllist.foldl f y s) retv)) := by
  intro is a f fv s
  induction s with
  | nil =>
    rintro y yv fs fd ⟨hf,hy⟩
    apply step_fold_chars_loop fv is yv (input1_spec_str p is fs fd [])
    rintro x t ⟨k,b⟩
    obtain ⟨g,h⟩ := (pureR _ _ _).mp b
    exact .inl ⟨h,k,(pureR _ _ _).mpr ⟨g,hy⟩⟩
  | cons z zs ih =>
    rintro y yv fs fd ⟨hf,hy⟩
    apply step_fold_chars_loop fv is yv (input1_spec_str p is fs fd (z::zs))
    rintro x t ⟨k,b⟩
    obtain ⟨g,zw,rfl,hz⟩ := (pureR _ _ _).mp b
    refine .inr ⟨zw,_,_,rfl,g,arrowTwo hf hz hy,?_⟩
    intro u
    apply appCases
    rintro s ⟨hu,hs⟩
    refine ⟨_,hs,valueWeaken (ih (f z y) u (forwardFD fs fd k) fd ⟨hf,hu⟩) ?_⟩
    rintro v t ⟨m,d⟩
    rw [forwardFD_o] at d
    exact ⟨k+m,d⟩

/- HOL4: ∀is a f fv s y yv fs fd c0 c0v.
    CHAR c0 c0v ∧
    (STRING_TYPE --> a --> a) f fv ∧ a y yv ⇒
    app (p:'ffi ffi_proj) TextIO_fold_lines_loop_v [c0v; fv; is; yv]
      (STDIO fs * INSTREAM_LINES c0 fd is s fs)
      (POSTv retv. SEP_EXISTS k.
         [HOL4 proof text removed]
         [HOL4 proof text removed]
         &a (mllist$foldl f y s) retv) -/
theorem fold_lines_loop_thm {α : Type} (p : ffi_proj φ) :
    ∀ (is : v) (a : α → v → Prop) (f : mlstring → α → α) (fv : v) (s : List mlstring) (y : α)
      (yv : v) (fs : IO_fs) (fd : Nat) (c0 : char) (c0v : v),
      CHAR c0 c0v ∧ Arrow STRING_TYPE (Arrow a a) f fv ∧ a y yv →
      app p TextIO_fold_lines_loop_v [c0v, fv, is, yv]
        (STDIO fs ⋆ₕ INSTREAM_LINES c0 fd is s fs)
        (POSTv fun retv => SEP_EXISTS fun k : Nat =>
          STDIO (forwardFD fs fd k) ⋆ₕ
          INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) ⋆ₕ
          &ₕ (a (mllist.foldl f y s) retv)) := by
  intro is a f fv s
  induction s with
  | nil =>
    rintro y yv fs fd c cv ⟨hc,hf,hy⟩
    apply step_fold_lines_loop cv fv is yv (inputLineWith_spec_lines p c cv is fs fd [] hc)
    rintro x t ⟨k,b⟩
    obtain ⟨g,h⟩ := (pureR _ _ _).mp b
    exact .inl ⟨h,k,(pureR _ _ _).mpr ⟨g,hy⟩⟩
  | cons z zs ih =>
    rintro y yv fs fd c cv ⟨hc,hf,hy⟩
    apply step_fold_lines_loop cv fv is yv (inputLineWith_spec_lines p c cv is fs fd (z::zs) hc)
    rintro x t ⟨k,b⟩
    obtain ⟨g,zw,rfl,hz⟩ := (pureR _ _ _).mp b
    refine .inr ⟨zw,_,_,rfl,g,arrowTwo hf hz hy,?_⟩
    intro u
    apply appCases
    rintro s ⟨hu,hs⟩
    refine ⟨_,hs,valueWeaken (ih (f z y) u (forwardFD fs fd k) fd c cv ⟨hc,hf,hu⟩) ?_⟩
    rintro v t ⟨m,d⟩
    rw [forwardFD_o] at d
    exact ⟨k+m,d⟩

/- HOL4: (CHAR --> a --> a) f fv ∧ a x xv ∧
  OPTION_TYPE FILENAME (SOME s) fnv ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) TextIO_foldChars_v [fv; xv; fnv]
    (STDIO fs)
    (POSTv retv. STDIO fs *
                 & (OPTION_TYPE a
                      (OPTION_MAP (foldl f x) (file_content fs s))
                      retv)) -/
theorem foldChars_SOME {α : Type} (p : ffi_proj φ) (a : α → v → Prop) (f : char → α → α)
    (fv : v) (x : α) (xv : v) (s : mlstring) (fnv : v) (fs : IO_fs) :
    Arrow CHAR (Arrow a a) f fv ∧ a x xv ∧
    OPTION_TYPE FILENAME (some s) fnv ∧ hasFreeFD fs →
    app p TextIO_foldChars_v [fv, xv, fnv] (STDIO fs)
      (POSTv fun retv => STDIO fs ⋆ₕ
        &ₕ (OPTION_TYPE a (OPTION_MAP (mllist.foldl f x) (file_content fs s)) retv)) := by
  rintro ⟨ha,hx,h,hf⟩
  apply useConsistent
  intro hs cons
  apply use_foldChars fv xv fnv
  by_cases he : inFS_fname fs s
  · obtain ⟨text,ht⟩ := contentSome fs s ⟨he,cons⟩
    rw [ht]
    refine fileRun h hf hs cons he ht (fun i => fold_chars_loop_thm p i a f fv text x xv _ _ ⟨ha,hx⟩) ?_
    intro y d t io
    exact (pureR _ _ _).mpr ⟨io,y,rfl,d⟩
  · rw [noContent he]
    apply missingRun h hf he
    intro t io
    exact (pureR _ _ _).mpr ⟨io,rfl⟩

/- HOL4: (CHAR --> a --> a) f fv ∧ a x xv ∧
  OPTION_TYPE FILENAME NONE fnv ∧
  stdin_content fs = SOME text
  ⇒
  app (p:'ffi ffi_proj) TextIO_foldChars_v [fv; xv; fnv]
    (STDIO fs)
    (POSTv retv. STDIO (fastForwardFD fs 0) *
                 & (OPTION_TYPE a (SOME (foldl f x text)) retv)) -/
theorem foldChars_NONE {α : Type} (p : ffi_proj φ) (a : α → v → Prop) (f : char → α → α)
    (fv : v) (x : α) (xv fnv : v) (fs : IO_fs) (text : List char) :
    Arrow CHAR (Arrow a a) f fv ∧ a x xv ∧
    OPTION_TYPE FILENAME none fnv ∧ stdin_content fs = some text →
    app p TextIO_foldChars_v [fv, xv, fnv] (STDIO fs)
      (POSTv fun retv => STDIO (fastForwardFD fs 0) ⋆ₕ
        &ₕ (OPTION_TYPE a (some (mllist.foldl f x text)) retv)) := by
  rintro ⟨ha,hx,h,ht⟩
  apply use_foldChars fv xv fnv
  refine stdinRun h ht (fun i => fold_chars_loop_thm p i a f fv text x xv _ _ ⟨ha,hx⟩) ?_
  intro y d t io
  exact (pureR _ _ _).mpr ⟨io,y,rfl,d⟩

/- HOL4: CHAR c0 c0v ∧
  (STRING_TYPE --> a --> a) f fv ∧ a x xv ∧
  OPTION_TYPE FILENAME (SOME s) fnv ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) TextIO_foldLines_v [c0v; fv; xv; fnv]
    (STDIO fs)
    (POSTv retv. STDIO fs *
                 & (OPTION_TYPE a
                      (OPTION_MAP (foldl f x o lines_of_gen c0 o implode) (file_content fs s))
                      retv)) -/
theorem foldLines_SOME {α : Type} (p : ffi_proj φ) (c0 : char) (c0v : v) (a : α → v → Prop)
    (f : mlstring → α → α) (fv : v) (x : α) (xv : v) (s : mlstring) (fnv : v) (fs : IO_fs) :
    CHAR c0 c0v ∧ Arrow STRING_TYPE (Arrow a a) f fv ∧ a x xv ∧
    OPTION_TYPE FILENAME (some s) fnv ∧ hasFreeFD fs →
    app p TextIO_foldLines_v [c0v, fv, xv, fnv] (STDIO fs)
      (POSTv fun retv => STDIO fs ⋆ₕ
        &ₕ (OPTION_TYPE a
          (OPTION_MAP (mllist.foldl f x ∘ lines_of_gen c0 ∘ implode) (file_content fs s))
          retv)) := by
  rintro ⟨hc,ha,hx,h,hf⟩
  apply useConsistent
  intro hs cons
  apply use_foldLines c0v fv xv fnv
  by_cases he : inFS_fname fs s
  · obtain ⟨text,ht⟩ := contentSome fs s ⟨he,cons⟩
    rw [ht]
    refine fileRun h hf hs cons he ht (linesRead (c := c0) (fun i => fold_lines_loop_thm p i a f fv _ x xv _ _ c0 c0v ⟨hc,ha,hx⟩)) ?_
    intro y d t io
    exact (pureR _ _ _).mpr ⟨io,y,rfl,d⟩
  · rw [noContent he]
    apply missingRun h hf he
    intro t io
    exact (pureR _ _ _).mpr ⟨io,rfl⟩

/- HOL4: CHAR c0 c0v ∧
  (STRING_TYPE --> a --> a) f fv ∧ a x xv ∧
  OPTION_TYPE FILENAME NONE fnv ∧
  stdin_content fs = SOME text
  ⇒
  app (p:'ffi ffi_proj) TextIO_foldLines_v [c0v; fv; xv; fnv]
    (STDIO fs)
    (POSTv retv. STDIO (fastForwardFD fs 0) *
        & (OPTION_TYPE a (SOME (foldl f x (lines_of_gen c0 (implode text)))) retv)) -/
theorem foldLines_NONE {α : Type} (p : ffi_proj φ) (c0 : char) (c0v : v) (a : α → v → Prop)
    (f : mlstring → α → α) (fv : v) (x : α) (xv fnv : v) (fs : IO_fs) (text : List char) :
    CHAR c0 c0v ∧ Arrow STRING_TYPE (Arrow a a) f fv ∧ a x xv ∧
    OPTION_TYPE FILENAME none fnv ∧ stdin_content fs = some text →
    app p TextIO_foldLines_v [c0v, fv, xv, fnv] (STDIO fs)
      (POSTv fun retv => STDIO (fastForwardFD fs 0) ⋆ₕ
        &ₕ (OPTION_TYPE a
          (some (mllist.foldl f x (lines_of_gen c0 (implode text)))) retv)) := by
  rintro ⟨hc,ha,hx,h,ht⟩
  apply use_foldLines c0v fv xv fnv
  refine stdinRun h ht (linesRead (c := c0) (fun i => fold_lines_loop_thm p i a f fv _ x xv _ _ c0 c0v ⟨hc,ha,hx⟩)) ?_
  intro y d t io
  exact (pureR _ _ _).mpr ⟨io,y,rfl,d⟩

end TextIOProof

