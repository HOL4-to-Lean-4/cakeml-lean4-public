-- Translation of CakeML `basis/fsFFIScript.sml` (milestone 7).
import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfHeapsBase
import CakeML.Basis.Marshalling
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.Specification
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical
namespace fsFFI
open HOL mlstring cfHeapsBase Marshalling

/- HOL4: Datatype:
  inode = UStream mlstring | File mlstring -/
inductive inode where
  | UStream : (mlstring) → inode
  | File : (mlstring) → inode
instance : Nonempty (inode) := ⟨.UStream Classical.ofNonempty⟩
export inode (UStream File)
/- HOL4: (∀a0 f f0. inode_CASE (UStream a0) f f0 = f a0) ∧ ∀a0 f f0. inode_CASE (File a0) f f0 = f0 a0 -/
def inode_CASE {ρ : Type} : inode → ((mlstring) → ρ) → ((mlstring) → ρ) → ρ
  | .UStream a0, f, f0 => f a0
  | .File a0, f, f0 => f0 a0
/- HOL4: (∀a0. inode_size (UStream a0) = 1 + mlstring_size a0) ∧ ∀a0. inode_size (File a0) = 1 + mlstring_size a0 -/
def inode_size  : inode → Nat
  | .UStream a0 => 1 + (mlstring_size a0)
  | .File a0 => 1 + (mlstring_size a0)
def Aux.inode_from : ((mlstring)) ⊕ ((mlstring)) → inode
  | .inl x0 => .UStream x0
  | .inr (x0) => .File x0
def Aux.inode_to : inode → ((mlstring)) ⊕ ((mlstring))
  | .UStream x0 => .inl x0
  | .File x0 => .inr (x0)
/- HOL4: (∀a. inode_ABS (inode_REP a) = a) ∧ ∀r. (λx. T) r ⇔ inode_REP (inode_ABS r) = r -/
def Aux.inode_bij : HOL.Aux.DatatypeBijection (((mlstring)) ⊕ ((mlstring))) inode :=
  Classical.choice ⟨⟨Aux.inode_from, Aux.inode_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. inode_ABS (inode_REP a) = a) ∧ ∀r. (λx. T) r ⇔ inode_REP (inode_ABS r) = r -/
def inode_ABS : ((mlstring)) ⊕ ((mlstring)) → inode := Aux.inode_bij.abs
/- HOL4: (∀a. inode_ABS (inode_REP a) = a) ∧ ∀r. (λx. T) r ⇔ inode_REP (inode_ABS r) = r -/
def inode_REP : inode → ((mlstring)) ⊕ ((mlstring)) := Aux.inode_bij.rep
/- HOL4: inode_CONS = inode_ABS -/
def inode_CONS : ((mlstring)) ⊕ ((mlstring)) → inode := inode_ABS

/- HOL4: Overload isFile = ``λinode. ∃fnm. inode = File fnm`` -/
abbrev isFile (i : inode) : Prop := ∃ fnm, i = File fnm

/- HOL4: Datatype:
  mode = ReadMode | WriteMode -/
inductive mode where
  | ReadMode | WriteMode
  deriving DecidableEq
instance : Nonempty mode := ⟨.ReadMode⟩
export mode (ReadMode WriteMode)
/- HOL4: mode2num ReadMode = 0 ∧ mode2num WriteMode = 1 -/
def mode2num : mode → Nat
  | .ReadMode => 0
  | .WriteMode => 1
/- HOL4: (∀a. num2mode (mode2num a) = a) ∧ ∀r. (λn. n < 2) r ⇔ mode2num (num2mode r) = r -/
/- HOL4: num2mode 0 = ReadMode ∧ num2mode 1 = WriteMode -/
private structure modeOutside where
  fn : Nat → mode
  deriving Nonempty
private def modeOutside.pick : modeOutside := Classical.choice inferInstance
def num2mode : Nat → mode
  | 0 => .ReadMode
  | 1 => .WriteMode
  | m => modeOutside.pick.fn m
/- HOL4: ∀x v0 v1. (case x of ReadMode => v0 | WriteMode => v1) = (λm. if m = 0 then v0 else v1) (mode2num x) -/
def mode_CASE {ρ : Type} (x : mode) (v0 : ρ) (v1 : ρ) : ρ :=
  match x with
  | .ReadMode => v0
  | .WriteMode => v1
/- HOL4: ∀x. mode_size x = 0 -/
def mode_size (_ : mode) : Nat := 0
/- HOL4: Datatype:
  IO_fs = <| inode_tbl : (inode # char list) list ;
             files : (mlstring # mlstring) list;
             infds : (num # (inode # mode # num)) list;
             numchars : num llist;
             maxFD : num
           |> -/
structure IO_fs where
  inode_tbl : List (inode × List char)
  files : List (mlstring × mlstring)
  infds : List (Nat × inode × mode × Nat)
  numchars : llist Nat
  maxFD : Nat
instance : Nonempty IO_fs := ⟨⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty⟩⟩
/- HOL4: ∀f l l0 l1 l2 n. IO_fs l l0 l1 l2 n with inode_tbl updated_by f = IO_fs (f l) l0 l1 l2 n -/
def IO_fs.inode_tbl_fupd (f : List (inode × List char) → List (inode × List char)) (x : IO_fs) : IO_fs := { x with inode_tbl := f x.inode_tbl }
/- HOL4: ∀f l l0 l1 l2 n. IO_fs l l0 l1 l2 n with files updated_by f = IO_fs l (f l0) l1 l2 n -/
def IO_fs.files_fupd (f : List (mlstring × mlstring) → List (mlstring × mlstring)) (x : IO_fs) : IO_fs := { x with files := f x.files }
/- HOL4: ∀f l l0 l1 l2 n. IO_fs l l0 l1 l2 n with infds updated_by f = IO_fs l l0 (f l1) l2 n -/
def IO_fs.infds_fupd (f : List (Nat × inode × mode × Nat) → List (Nat × inode × mode × Nat)) (x : IO_fs) : IO_fs := { x with infds := f x.infds }
/- HOL4: ∀f l l0 l1 l2 n. IO_fs l l0 l1 l2 n with numchars updated_by f = IO_fs l l0 l1 (f l2) n -/
def IO_fs.numchars_fupd (f : llist Nat → llist Nat) (x : IO_fs) : IO_fs := { x with numchars := f x.numchars }
/- HOL4: ∀f l l0 l1 l2 n. IO_fs l l0 l1 l2 n with maxFD updated_by f = IO_fs l l0 l1 l2 (f n) -/
def IO_fs.maxFD_fupd (f : Nat → Nat) (x : IO_fs) : IO_fs := { x with maxFD := f x.maxFD }
/- HOL4: ∀a0 a1 a2 a3 a4 f. IO_fs_CASE (IO_fs a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def IO_fs_CASE {ρ : Type} : IO_fs → ((List (inode × List char)) → (List (mlstring × mlstring)) → (List (Nat × inode × mode × Nat)) → (llist Nat) → (Nat) → ρ) → ρ
  | .mk a0 a1 a2 a3 a4, f => f a0 a1 a2 a3 a4
/- HOL4: ∀a0 a1 a2 a3 a4.
    IO_fs_size (IO_fs a0 a1 a2 a3 a4) =
    1 + list_size (pair_size inode_size (list_size char_size)) a0 +
    list_size (pair_size mlstring_size mlstring_size) a1 +
    list_size (pair_size (λx. x) (pair_size inode_size (pair_size mode_size (λx. x)))) a2 + a4 -/
def IO_fs_size  : IO_fs → Nat
  | .mk a0 a1 a2 a3 a4 => (((1 + (HOL.list_size (pair_size inode_size (HOL.list_size char_size)) a0)) + (HOL.list_size (pair_size mlstring_size mlstring_size) a1)) + (HOL.list_size (pair_size (fun x => x) (pair_size inode_size (pair_size mode_size (fun x => x)))) a2)) + a4
def Aux.IO_fs_from : ((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat)) → IO_fs
  | (x0, x1, x2, x3, x4) => .mk x0 x1 x2 x3 x4
def Aux.IO_fs_to : IO_fs → ((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat))
  | .mk x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
/- HOL4: (∀a. IO_fs_ABS (IO_fs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ IO_fs_REP (IO_fs_ABS r) = r -/
def Aux.IO_fs_bij : HOL.Aux.DatatypeBijection (((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat))) IO_fs :=
  Classical.choice ⟨⟨Aux.IO_fs_from, Aux.IO_fs_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. IO_fs_ABS (IO_fs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ IO_fs_REP (IO_fs_ABS r) = r -/
def IO_fs_ABS : ((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat)) → IO_fs := Aux.IO_fs_bij.abs
/- HOL4: (∀a. IO_fs_ABS (IO_fs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ IO_fs_REP (IO_fs_ABS r) = r -/
def IO_fs_REP : IO_fs → ((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat)) := Aux.IO_fs_bij.rep
/- HOL4: IO_fs_CONS = IO_fs_ABS -/
def IO_fs_CONS : ((List (inode × List char)) × (List (mlstring × mlstring)) × (List (Nat × inode × mode × Nat)) × (llist Nat) × (Nat)) → IO_fs := IO_fs_ABS

/- HOL4: (∀iname. get_iname (File iname) = iname) ∧ ∀iname. get_iname (UStream iname) = iname -/
def get_iname : inode → mlstring
  | .File iname => iname
  | .UStream iname => iname

/- HOL4: ∀(itable: (inode # char list) list) (files: (mlstring # mlstring) list)
    (infds: (num # (inode # mode # num)) list). ∃iname.
    (∀fname. ALOOKUP files fname ≠ SOME iname) ∧
    (∀fd inode off.
       ALOOKUP infds fd = SOME (inode, off) ⇒ get_iname inode ≠ iname) ∧
    ALOOKUP itable (File iname)    = NONE ∧
    ALOOKUP itable (UStream iname) = NONE -/
theorem fresh_iname_exists :
    ∀ (itable : List (inode × List char)) (files : List (mlstring × mlstring))
      (infds : List (Nat × inode × mode × Nat)), ∃ iname : mlstring,
      (∀ fname, ALOOKUP files fname ≠ some iname) ∧
      (∀ fd inode off, ALOOKUP infds fd = some (inode, off) → get_iname inode ≠ iname) ∧
      ALOOKUP itable (File iname) = none ∧
      ALOOKUP itable (UStream iname) = none := by
  intro it fs ds
  have mem : ∀ {α β : Type} {l : List (α × β)} {a b}, ALOOKUP l a = some b → (a,b) ∈ l := by
    intro α β l a b
    induction l with
    | nil => simp [ALOOKUP]
    | cons p l ih =>
      rcases p with ⟨x,y⟩
      simp only [ALOOKUP]
      split <;> simp_all
  let names := fs.map Prod.snd ++ ds.map (fun p => get_iname p.2.1) ++ it.map (fun p => get_iname p.1)
  let n := (names.map strlen).sum
  let s := implode (List.replicate (n+1) (Classical.ofNonempty : char))
  have fresh : s ∉ names := by
    intro h
    have bound : ∀ l : List Nat, strlen s ∈ l → strlen s ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.mem_cons, List.sum_cons]
        rintro (e | e)
        · omega
        · have := ih e
          omega
    have h' : strlen s ≤ n := bound _ (List.mem_map.mpr ⟨s,h,rfl⟩)
    simp [s, strlen] at h'
    omega
  refine ⟨s, fun a h => fresh ?_, fun a b c h e => fresh ?_, ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem h,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem h,e⟩))
  all_goals
    cases h : ALOOKUP it _ with
    | none => rfl
    | some b => exact False.elim (fresh (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem h,rfl⟩)))

/- HOL4: new_specification("fresh_iname_spec",["fresh_iname"], ...):
   ∀itable files infds.
    (∀fname. ALOOKUP files fname ≠ SOME (fresh_iname itable files infds)) ∧
    (∀fd inode off. ALOOKUP infds fd = SOME (inode,off) ⇒ get_iname inode ≠ fresh_iname itable files infds) ∧
    ALOOKUP itable (File (fresh_iname itable files infds)) = NONE ∧
    ALOOKUP itable (UStream (fresh_iname itable files infds)) = NONE -/
def Aux.fresh_iname_spec
    (f : List (inode × List char) → List (mlstring × mlstring) → List (Nat × inode × mode × Nat) → mlstring) : Prop :=
  ∀ itable files infds,
    (∀ fname, ALOOKUP files fname ≠ some (f itable files infds)) ∧
    (∀ fd inode off, ALOOKUP infds fd = some (inode, off) → get_iname inode ≠ f itable files infds) ∧
    ALOOKUP itable (File (f itable files infds)) = none ∧
    ALOOKUP itable (UStream (f itable files infds)) = none
/- HOL4: fresh_iname (constant of the specification above; `HOL.Aux.specPick` gives a function that satisfies it) -/
def fresh_iname : List (inode × List char) → List (mlstring × mlstring) → List (Nat × inode × mode × Nat) → mlstring :=
  (HOL.Aux.specPick Aux.fresh_iname_spec).val

/- HOL4: fs with numchars := fs.numchars = fs -/
theorem with_same_numchars (fs : IO_fs) : { fs with numchars := fs.numchars } = fs := by
  rfl

/- HOL4: Definition get_fd_content_def:
    get_fd_content fs fd =
      do
        (ino, md, off) <- ALOOKUP fs.infds fd ;
        c <- ALOOKUP fs.inode_tbl ino;
        return (c, off)
      od -/
def get_fd_content (fs : IO_fs) (fd : Nat) : Option (List char × Nat) :=
  OPTION_BIND (ALOOKUP fs.infds fd) fun (ino, _, off) =>
    OPTION_BIND (ALOOKUP fs.inode_tbl ino) fun c => some (c, off)

/- HOL4: Definition file_content_def:
  file_content fs fname =
    case ALOOKUP fs.files fname of
    | NONE => NONE
    | SOME ino => ALOOKUP fs.inode_tbl (File ino) -/
def file_content (fs : IO_fs) (fname : mlstring) : Option (List char) :=
  match ALOOKUP fs.files fname with
  | none => none
  | some ino => ALOOKUP fs.inode_tbl (File ino)

/- HOL4: Definition nextFD_def:
  nextFD fsys = LEAST n. ~ MEM n (MAP FST fsys.infds) -/
def nextFD (fsys : IO_fs) : Nat := LEAST fun n => ¬ MEM n (MAP Prod.fst fsys.infds)

/- HOL4: Definition openFile_def:
  openFile fnm fsys md pos =
     let fd = nextFD fsys
     in
       do
          assert (fd <= fsys.maxFD) ;
          iname <- ALOOKUP fsys.files fnm;
          ALOOKUP fsys.inode_tbl (File iname);
          return (fd, fsys with infds := (nextFD fsys, (File iname, md, pos)) :: fsys.infds)
       od -/
def openFile (fnm : mlstring) (fsys : IO_fs) (md : mode) (pos : Nat) : Option (Nat × IO_fs) :=
  let fd := nextFD fsys
  OPTION_IGNORE_BIND (OPTION_GUARD (fd ≤ fsys.maxFD))
    (OPTION_BIND (ALOOKUP fsys.files fnm) fun iname =>
      OPTION_IGNORE_BIND (ALOOKUP fsys.inode_tbl (File iname))
        (some (fd, { fsys with infds := (nextFD fsys, File iname, md, pos) :: fsys.infds })))

/- HOL4: Definition openFileFS_def:
  openFileFS fnm fs md pos =
    case openFile fnm fs md pos of
      NONE => fs
    | SOME (_, fs') => fs' -/
def openFileFS (fnm : mlstring) (fs : IO_fs) (md : mode) (pos : Nat) : IO_fs :=
  match openFile fnm fs md pos with
  | none => fs
  | some (_, fs') => fs'

/- HOL4: Definition write_file_def:
  write_file fsys fnm content =
  case ALOOKUP fsys.files fnm of
  | SOME iname =>
      fsys with inode_tbl updated_by (AFUPDKEY (File iname) (K content))
  | NONE =>
      let iname = fresh_iname fsys.inode_tbl fsys.files fsys.infds in
        fsys with
             <| files := (fnm, iname)::fsys.files;
                inode_tbl := (File iname, content)::fsys.inode_tbl |> -/
def write_file (fsys : IO_fs) (fnm : mlstring) (content : List char) : IO_fs :=
  match ALOOKUP fsys.files fnm with
  | some iname => { fsys with inode_tbl := AFUPDKEY (File iname) (K content) fsys.inode_tbl }
  | none =>
    let iname := fresh_iname fsys.inode_tbl fsys.files fsys.infds
    { fsys with files := (fnm, iname) :: fsys.files, inode_tbl := (File iname, content) :: fsys.inode_tbl }

/- HOL4: Definition emptyFile_def:
  emptyFile fsys fnm = write_file fsys fnm "" -/
def emptyFile (fsys : IO_fs) (fnm : mlstring) : IO_fs := write_file fsys fnm []

/- HOL4: Definition openFile_truncate_def:
  openFile_truncate fnm fsys md =
    let fsys = emptyFile fsys fnm; fd = nextFD fsys in
      do
        assert (fd <= fsys.maxFD) ;
        iname <- ALOOKUP fsys.files fnm;
        ALOOKUP fsys.inode_tbl (File iname);
        return (fd, (fsys with infds := (fd, (File iname, md, 0)) :: fsys.infds))
      od -/
def openFile_truncate (fnm : mlstring) (fsys : IO_fs) (md : mode) : Option (Nat × IO_fs) :=
  let fsys := emptyFile fsys fnm
  let fd := nextFD fsys
  OPTION_IGNORE_BIND (OPTION_GUARD (fd ≤ fsys.maxFD))
    (OPTION_BIND (ALOOKUP fsys.files fnm) fun iname =>
      OPTION_IGNORE_BIND (ALOOKUP fsys.inode_tbl (File iname))
        (some (fd, { fsys with infds := (fd, File iname, md, 0) :: fsys.infds })))

/- HOL4: Definition validFD_def:
  validFD fd fs ⇔ fd ∈ FDOM (alist_to_fmap fs.infds) -/
def validFD (fd : Nat) (fs : IO_fs) : Prop := fd ∈ FDOM (alist_to_fmap fs.infds)

/- HOL4: Definition bumpFD_def:
  bumpFD fd fs n = (fs with infds updated_by (AFUPDKEY fd (I ## I ## ((+) n))))
                       with numchars := THE(LTL fs.numchars) -/
def bumpFD (fd : Nat) (fs : IO_fs) (n : Nat) : IO_fs :=
  { fs with
    infds := AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (fun m => n + m))) fs.infds
    numchars := THE (LTL fs.numchars) }

/- HOL4: Definition read_def:
  read fd fs n =
    do
      (ino, md, off) <- ALOOKUP fs.infds fd ;
      assert (md = ReadMode) ;
      content <- ALOOKUP fs.inode_tbl ino ;
      strm <- LHD fs.numchars;
      let k = MIN n (MIN (LENGTH content - off) (SUC strm)) in
      return (TAKE k (DROP off content), bumpFD fd fs k)
    od -/
def read (fd : Nat) (fs : IO_fs) (n : Nat) : Option (List char × IO_fs) :=
  OPTION_BIND (ALOOKUP fs.infds fd) fun (ino, md, off) =>
    OPTION_IGNORE_BIND (OPTION_GUARD (md = ReadMode))
      (OPTION_BIND (ALOOKUP fs.inode_tbl ino) fun content =>
        OPTION_BIND (LHD fs.numchars) fun strm =>
          let k := MIN n (MIN (LENGTH content - off) (strm + 1))
          some (TAKE k (DROP off content), bumpFD fd fs k))

/- HOL4: Definition fsupdate_def:
  fsupdate fs fd k pos content =
    case ALOOKUP fs.infds fd of NONE => fs | SOME (fnm,_) =>
    (fs with <| inode_tbl := AFUPDKEY fnm (K content) fs.inode_tbl;
                numchars := THE (LDROP k fs.numchars);
                infds := (AFUPDKEY fd (I ## I ## (K pos))) fs.infds|>) -/
def fsupdate (fs : IO_fs) (fd k pos : Nat) (content : List char) : IO_fs :=
  match ALOOKUP fs.infds fd with
  | none => fs
  | some (fnm, _) =>
    { fs with
      inode_tbl := AFUPDKEY fnm (K content) fs.inode_tbl
      numchars := THE (LDROP k fs.numchars)
      infds := AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (K pos))) fs.infds }

/- HOL4: Definition write_def:
  write fd n chars fs =
    do
      (ino, md, off) <- ALOOKUP fs.infds fd ;
      assert(md = WriteMode) ;
      content <- ALOOKUP fs.inode_tbl ino ;
      assert(n <= LENGTH chars);
      assert(fs.numchars <> [||]);
      strm <- LHD fs.numchars;
      let k = MIN n strm in
        (* an unspecified error occurred *)
        return (k, fsupdate fs fd 1 (off + k)
                            (TAKE off content ++
                             TAKE k chars ++
                             DROP (off + k) content))
    od -/
def write (fd n : Nat) (chars : List char) (fs : IO_fs) : Option (Nat × IO_fs) :=
  OPTION_BIND (ALOOKUP fs.infds fd) fun (ino, md, off) =>
    OPTION_IGNORE_BIND (OPTION_GUARD (md = WriteMode))
      (OPTION_BIND (ALOOKUP fs.inode_tbl ino) fun content =>
        OPTION_IGNORE_BIND (OPTION_GUARD (n ≤ LENGTH chars))
          (OPTION_IGNORE_BIND (OPTION_GUARD (fs.numchars ≠ LNIL))
            (OPTION_BIND (LHD fs.numchars) fun strm =>
              let k := MIN n strm
              some (k, fsupdate fs fd 1 (off + k)
                (TAKE off content ++ TAKE k chars ++ DROP (off + k) content)))))

/- HOL4: Definition closeFD_def:
  closeFD fd fsys =
    do
       (fnm, md, off) <- ALOOKUP fsys.infds fd ;
       assert (isFile fnm) ;
       return ((), fsys with infds := ADELKEY fd fsys.infds)
    od -/
def closeFD (fd : Nat) (fsys : IO_fs) : Option (Unit × IO_fs) :=
  OPTION_BIND (ALOOKUP fsys.infds fd) fun (fnm, _, _) =>
    OPTION_IGNORE_BIND (OPTION_GUARD (isFile fnm))
      (some ((), { fsys with infds := ADELKEY fd fsys.infds }))

/- HOL4: Definition getNullTermStr_def:
  getNullTermStr (bytes : word8 list) =
     let sz = findi 0w bytes
     in
       if sz = LENGTH bytes then NONE
       else SOME(MAP (CHR o w2n) (TAKE sz bytes)) -/
def getNullTermStr (bytes : List word8) : Option (List char) :=
  let sz := HOL.findi (n2w 0) bytes
  if sz = LENGTH bytes then none else some (MAP (CHR ∘ w2n) (TAKE sz bytes))

/- HOL4: Definition ffi_open_in_def:
  ffi_open_in (conf: word8 list) bytes fs =
    do
      assert(9 <= LENGTH bytes);
      fname <- getNullTermStr conf;
      (fd, fs') <- openFile (implode fname) fs ReadMode 0;
      return (FFIreturn (0w :: n2w8 fd ++ DROP 9 bytes) fs')
    od ++
    do
      assert(0 < LENGTH bytes);
      return (FFIreturn (LUPDATE 1w 0 bytes) fs)
    od -/
def ffi_open_in (conf bytes : List word8) (fs : IO_fs) : Option (cfHeapsBase.ffi_result IO_fs) :=
  OPTION_CHOICE
    (OPTION_IGNORE_BIND (OPTION_GUARD (9 ≤ LENGTH bytes))
      (OPTION_BIND (getNullTermStr conf) fun fname =>
        OPTION_BIND (openFile (implode fname) fs ReadMode 0) fun (fd, fs') =>
          some (FFIreturn ((n2w 0 :: n2w8 fd) ++ DROP 9 bytes) fs')))
    (OPTION_IGNORE_BIND (OPTION_GUARD (0 < LENGTH bytes))
      (some (FFIreturn (LUPDATE (n2w 1) 0 bytes) fs)))

/- HOL4: Definition ffi_open_out_def:
  ffi_open_out (conf: word8 list) bytes fs =
    do
      assert(9 <= LENGTH bytes);
      fname <- getNullTermStr conf;
      (fd, fs') <- openFile_truncate (implode fname) fs WriteMode;
      return (FFIreturn (0w :: n2w8 fd ++ DROP 9 bytes) fs')
    od ++
    do
      assert(0 < LENGTH bytes);
      return (FFIreturn (LUPDATE 1w 0 bytes) fs)
    od -/
def ffi_open_out (conf bytes : List word8) (fs : IO_fs) : Option (cfHeapsBase.ffi_result IO_fs) :=
  OPTION_CHOICE
    (OPTION_IGNORE_BIND (OPTION_GUARD (9 ≤ LENGTH bytes))
      (OPTION_BIND (getNullTermStr conf) fun fname =>
        OPTION_BIND (openFile_truncate (implode fname) fs WriteMode) fun (fd, fs') =>
          some (FFIreturn ((n2w 0 :: n2w8 fd) ++ DROP 9 bytes) fs')))
    (OPTION_IGNORE_BIND (OPTION_GUARD (0 < LENGTH bytes))
      (some (FFIreturn (LUPDATE (n2w 1) 0 bytes) fs)))

/- HOL4: Definition ffi_read_def:
  ffi_read (conf: word8 list) bytes fs =
    (* the buffer contains at least the number of requested bytes *)
    case bytes of
       | (n1 :: n0 :: pad1 :: pad2 :: tll) =>
           do
             assert(LENGTH conf = 8);
             assert(LENGTH tll >= w22n [n1; n0]);
             (l, fs') <- read (w82n conf) fs (w22n [n1; n0]);
             return (FFIreturn
                       (0w :: n2w2 (LENGTH l) ++ [pad2] ++
                        MAP (n2w o ORD) l ++
                        DROP (LENGTH l) tll)
                       fs')
           od ++ return (FFIreturn (LUPDATE 1w 0 bytes) fs)
  | _  => NONE -/
def ffi_read (conf bytes : List word8) (fs : IO_fs) : Option (cfHeapsBase.ffi_result IO_fs) :=
  match bytes with
  | n1 :: n0 :: _pad1 :: pad2 :: tll =>
    OPTION_CHOICE
      (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
        (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH tll ≥ w22n [n1, n0]))
          (OPTION_BIND (read (w82n conf) fs (w22n [n1, n0])) fun (l, fs') =>
            some (FFIreturn
              ((n2w 0 :: n2w2 (LENGTH l)) ++ [pad2] ++ MAP (n2w ∘ ORD) l ++ DROP (LENGTH l) tll) fs'))))
      (some (FFIreturn (LUPDATE (n2w 1) 0 bytes) fs))
  | _ => none

/- HOL4: Definition ffi_write_def:
  ffi_write (conf:word8 list) bytes fs =
    case bytes of
       | (n1 :: n0 :: off1 :: off0 :: tll) =>
          do
          (* the buffer contains at least the number of requested bytes *)
            assert(LENGTH conf = 8);
            assert(LENGTH tll >= w22n [off1; off0]);
            (nw, fs') <- write (w82n conf) (w22n [n1; n0])
                               (MAP (CHR o w2n) (DROP (w22n [off1; off0]) tll)) fs;
            (* return ok code and number of bytes written *)
            return (FFIreturn (0w :: n2w2 nw ++ (off0 :: tll)) fs')
          (* return error code *)
          od ++ return (FFIreturn (LUPDATE 1w 0 bytes) fs)
        | _ => NONE -/
def ffi_write (conf bytes : List word8) (fs : IO_fs) : Option (cfHeapsBase.ffi_result IO_fs) :=
  match bytes with
  | n1 :: n0 :: off1 :: off0 :: tll =>
    OPTION_CHOICE
      (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
        (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH tll ≥ w22n [off1, off0]))
          (OPTION_BIND (write (w82n conf) (w22n [n1, n0])
              (MAP (CHR ∘ w2n) (DROP (w22n [off1, off0]) tll)) fs) fun (nw, fs') =>
            some (FFIreturn ((n2w 0 :: n2w2 nw) ++ (off0 :: tll)) fs'))))
      (some (FFIreturn (LUPDATE (n2w 1) 0 bytes) fs))
  | _ => none

/- HOL4: Definition ffi_close_def:
  ffi_close (conf:word8 list) (bytes: word8 list) fs =
    do
      assert(LENGTH bytes >= 1);
      assert(LENGTH conf = 8);
      do
        (_, fs') <- closeFD (w82n conf) fs;
        return (FFIreturn (LUPDATE 0w 0 bytes) fs')
      od ++
      return (FFIreturn (LUPDATE 1w 0 bytes) fs)
    od -/
def ffi_close (conf bytes : List word8) (fs : IO_fs) : Option (cfHeapsBase.ffi_result IO_fs) :=
  OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH bytes ≥ 1))
    (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
      (OPTION_CHOICE
        (OPTION_BIND (closeFD (w82n conf) fs) fun (_, fs') =>
          some (FFIreturn (LUPDATE (n2w 0) 0 bytes) fs'))
        (some (FFIreturn (LUPDATE (n2w 1) 0 bytes) fs))))

/- HOL4: Definition encode_inode_def:
  (encode_inode (UStream s) = Cons (Num 0) (Str s)) /\
  encode_inode (File s) = Cons (Num 1) (Str s) -/
def encode_inode : inode → cfFFIType.ffi
  | .UStream s => cfFFIType.Cons (cfFFIType.Num 0) (cfFFIType.Str s)
  | .File s => cfFFIType.Cons (cfFFIType.Num 1) (cfFFIType.Str s)

/- HOL4: Definition encode_inode_tbl_def:
  encode_inode_tbl tbl = encode_list (encode_pair encode_inode (Str ∘ implode)) tbl -/
def encode_inode_tbl (tbl : List (inode × List char)) : cfFFIType.ffi :=
  encode_list (encode_pair encode_inode (cfFFIType.Str ∘ implode)) tbl

/- HOL4: Definition encode_mode_def:
  (encode_mode ReadMode = Num 0) ∧
  (encode_mode WriteMode = Num 1) -/
def encode_mode : mode → cfFFIType.ffi
  | .ReadMode => cfFFIType.Num 0
  | .WriteMode => cfFFIType.Num 1

/- HOL4: Definition encode_fds_def:
  encode_fds fds =
     encode_list (encode_pair Num (encode_pair encode_inode (encode_pair encode_mode Num))) fds -/
def encode_fds (fds : List (Nat × inode × mode × Nat)) : cfFFIType.ffi :=
  encode_list (encode_pair cfFFIType.Num (encode_pair encode_inode (encode_pair encode_mode cfFFIType.Num))) fds

/- HOL4: Definition encode_files_def:
  encode_files fs = encode_list (encode_pair Str Str) fs -/
def encode_files (fs : List (mlstring × mlstring)) : cfFFIType.ffi :=
  encode_list (encode_pair cfFFIType.Str cfFFIType.Str) fs

/- HOL4: Definition encode_def[nocompute]:
  encode fs = Cons
               (Cons
                 (cfFFIType$Cons
                  (cfFFIType$Cons
                    (encode_inode_tbl fs.inode_tbl)
                    (encode_fds fs.infds))
                  (Stream fs.numchars))
                 (encode_files fs.files))
               (Num fs.maxFD) -/
def encode (fs : IO_fs) : cfFFIType.ffi :=
  cfFFIType.Cons
    (cfFFIType.Cons
      (cfFFIType.Cons
        (cfFFIType.Cons (encode_inode_tbl fs.inode_tbl) (encode_fds fs.infds))
        (cfFFIType.Stream fs.numchars))
      (encode_files fs.files))
    (cfFFIType.Num fs.maxFD)

/- HOL4: !x y. encode_inode x = encode_inode y <=> x = y -/
theorem encode_inode_11 : ∀ x y, encode_inode x = encode_inode y ↔ x = y := by
  intro x y
  cases x <;> cases y <;> simp [encode_inode, cfFFIType.Cons_11, cfFFIType.Num_11, cfFFIType.Str_11]

/- HOL4: !xs ys. encode_inode_tbl xs = encode_inode_tbl ys <=> xs = ys -/
theorem encode_inode_tbl_11 : ∀ xs ys, encode_inode_tbl xs = encode_inode_tbl ys ↔ xs = ys := by
  intro xs ys
  refine ⟨fun h => encode_list_11 _ xs ys ⟨h, ?_⟩, fun h => h ▸ rfl⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [encode_pair, cfFFIType.Cons_11, cfFFIType.Str_11, encode_inode_11]

/- HOL4: ∀x y. encode_mode x = encode_mode y ⇔ x = y -/
theorem encode_mode_11 : ∀ x y, encode_mode x = encode_mode y ↔ x = y := by
  intro x y
  cases x <;> cases y <;> simp [encode_mode, cfFFIType.Num_11]

/- HOL4: !xs ys. encode_fds xs = encode_fds ys <=> xs = ys -/
theorem encode_fds_11 : ∀ xs ys, encode_fds xs = encode_fds ys ↔ xs = ys := by
  intro xs ys
  refine ⟨fun h => encode_list_11 _ xs ys ⟨h, ?_⟩, fun h => h ▸ rfl⟩
  rintro ⟨a,b,i,j⟩ ⟨c,d,k,l⟩
  simp [encode_pair, cfFFIType.Cons_11, cfFFIType.Num_11, encode_inode_11, encode_mode_11]

/- HOL4: !xs ys. encode_files xs = encode_files ys <=> xs = ys -/
theorem encode_files_11 : ∀ xs ys, encode_files xs = encode_files ys ↔ xs = ys := by
  intro xs ys
  refine ⟨fun h => encode_list_11 _ xs ys ⟨h, ?_⟩, fun h => h ▸ rfl⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [encode_pair, cfFFIType.Cons_11, cfFFIType.Str_11]

/- HOL4: !x y. encode x = encode y <=> x = y -/
theorem encode_11 : ∀ x y, encode x = encode y ↔ x = y := by
  intro x y
  cases x
  cases y
  simp [encode, cfFFIType.Cons_11, cfFFIType.Stream_11, cfFFIType.Num_11,
    encode_inode_tbl_11, encode_fds_11, encode_files_11]
  grind

/- HOL4: ?decode. !cls. decode (encode cls) = SOME cls -/
theorem encode_decode_exists :
    ∃ decode : cfFFIType.ffi → Option IO_fs, ∀ cls, decode (encode cls) = some cls := by
  refine ⟨fun z => if h : ∃ x, encode x = z then some h.choose else none, fun x => ?_⟩
  simp only [dif_pos (show ∃ y, encode y = encode x from ⟨x,rfl⟩)]
  exact congrArg some ((encode_11 _ _).mp (Exists.choose_spec (show ∃ y, encode y = encode x from ⟨x,rfl⟩)))

/- HOL4: new_specification("decode_encode",["decode"], ...): ∀cls. decode (encode cls) = SOME cls -/
def decode : cfFFIType.ffi → Option IO_fs :=
  (HOL.Aux.specPick fun f : cfFFIType.ffi → Option IO_fs => ∀ cls, f (encode cls) = some cls).val

/- HOL4: Definition fs_ffi_part_def:
  fs_ffi_part =
    (encode,decode,
      [(«open_in»,ffi_open_in);
       («open_out»,ffi_open_out);
       («read»,ffi_read);
       («write»,ffi_write);
       («close»,ffi_close)]) -/
def fs_ffi_part : (IO_fs → cfFFIType.ffi) × (cfFFIType.ffi → Option IO_fs) ×
    List (mlstring × (List word8 → List word8 → IO_fs → Option (cfHeapsBase.ffi_result IO_fs))) :=
  (encode, decode,
    [(mlit "open_in", ffi_open_in), (mlit "open_out", ffi_open_out), (mlit "read", ffi_read),
     (mlit "write", ffi_write), (mlit "close", ffi_close)])

end fsFFI

