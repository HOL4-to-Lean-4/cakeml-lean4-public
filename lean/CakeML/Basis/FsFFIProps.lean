-- Translation of CakeML `basis/fsFFIPropsScript.sml` (milestone 7).
import CakeML.Basis.FsFFI
import CakeML.Misc.Misc
import CakeML.Prelude.LogicalOverloads

noncomputable section
open Classical
namespace fsFFIProps
open HOL mlstring cfHeapsBase fsFFI Marshalling

/- HOL4: Overload hasFreeFD = ``λfs. CARD (set (MAP FST fs.infds)) < MIN fs.maxFD (256**8)`` -/
abbrev hasFreeFD (fs : IO_fs) : Prop := CARD (LIST_TO_SET (MAP Prod.fst fs.infds)) < MIN fs.maxFD (256 ^ 8)

/- HOL4: Definition validFileFD_def:
  validFileFD fd infds ⇔
    ∃fnm md off. ALOOKUP infds fd = SOME (File fnm, md, off) -/
def validFileFD {α β γ : Type} (fd : α) (infds : List (α × inode × β × γ)) : Prop :=
  ∃ fnm md off, ALOOKUP infds fd = some (File fnm, md, off)

/- HOL4: Definition live_numchars_def:
  live_numchars ns ⇔
    ¬LFINITE ns ∧
    always (eventually (λll. ∃k. LHD ll = SOME k ∧ k ≠ 0n)) ns -/
def live_numchars (ns : llist Nat) : Prop :=
  ¬ LFINITE ns ∧ always (eventually fun ll => ∃ k, LHD ll = some k ∧ k ≠ 0) ns

/- HOL4: Definition liveFS_def:
  liveFS fs ⇔ live_numchars fs.numchars -/
def liveFS (fs : IO_fs) : Prop := live_numchars fs.numchars

/- HOL4: Definition consistentFS_def:
  consistentFS fs = (∀fname ino. ALOOKUP fs.files fname = SOME ino ⇒
        (File ino) ∈ FDOM (alist_to_fmap fs.inode_tbl)) -/
def consistentFS (fs : IO_fs) : Prop :=
  ∀ fname ino, ALOOKUP fs.files fname = some ino → File ino ∈ FDOM (alist_to_fmap fs.inode_tbl)

/- HOL4: Definition wfFS_def:
  wfFS fs =
    ((∀fd. fd ∈ FDOM (alist_to_fmap fs.infds) ⇒
         fd <= fs.maxFD ∧
         ∃ino off. ALOOKUP fs.infds fd = SOME (ino,off) ∧
                   ino ∈ FDOM (alist_to_fmap fs.inode_tbl))∧
     consistentFS fs ∧ liveFS fs) -/
def wfFS (fs : IO_fs) : Prop :=
  (∀ fd, fd ∈ FDOM (alist_to_fmap fs.infds) →
    fd ≤ fs.maxFD ∧
    ∃ ino off, ALOOKUP fs.infds fd = some (ino, off) ∧ ino ∈ FDOM (alist_to_fmap fs.inode_tbl)) ∧
  consistentFS fs ∧ liveFS fs

/- HOL4: Definition eof_def:
  eof fd fsys =
    do
      (ino,md,pos) <- ALOOKUP fsys.infds fd ;
      contents <- ALOOKUP fsys.inode_tbl ino ;
      return (LENGTH contents <= pos)
    od -/
def eof (fd : Nat) (fsys : IO_fs) : Option Prop :=
  OPTION_BIND (ALOOKUP fsys.infds fd) fun (ino, _, pos) =>
    OPTION_BIND (ALOOKUP fsys.inode_tbl ino) fun contents => some (LENGTH contents ≤ pos)

/- HOL4: Definition inFS_fname_def:
  inFS_fname fs s = (?ino. ALOOKUP fs.files s = SOME ino) -/
def inFS_fname (fs : IO_fs) (s : mlstring) : Prop := ∃ ino, ALOOKUP fs.files s = some ino

/- HOL4: Definition fastForwardFD_def:
  fastForwardFD fs fd =
    the fs (do
      (ino,md,off) <- ALOOKUP fs.infds fd;
      content <- ALOOKUP fs.inode_tbl ino;
      SOME (fs with infds updated_by AFUPDKEY fd (I ## I ## MAX (LENGTH content)))
    od) -/
def fastForwardFD (fs : IO_fs) (fd : Nat) : IO_fs :=
  misc.the fs
    (OPTION_BIND (ALOOKUP fs.infds fd) fun (ino, _, _) =>
      OPTION_BIND (ALOOKUP fs.inode_tbl ino) fun content =>
        some { fs with infds := AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (MAX (LENGTH content)))) fs.infds })

/- HOL4: Definition forwardFD_def:
  forwardFD fs fd n =
    fs with infds updated_by AFUPDKEY fd (I ## I ## (+) n) -/
def forwardFD (fs : IO_fs) (fd n : Nat) : IO_fs :=
  { fs with infds := AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (fun m => n + m))) fs.infds }

/- HOL4: Definition lineFD_def:
  lineFD fs fd = do
    (content, pos) <- get_fd_content fs fd;
    assert (pos < LENGTH content);
    let (l,r) = SPLITP ((=)#"\n") (DROP pos content) in
      SOME(l++"\n") od -/
def lineFD (fs : IO_fs) (fd : Nat) : Option (List char) :=
  OPTION_BIND (get_fd_content fs fd) fun (content, pos) =>
    OPTION_IGNORE_BIND (OPTION_GUARD (pos < LENGTH content))
      (let (l, _) := SPLITP (fun c => chr '\n' = c) (DROP pos content)
       some (l ++ lit "\n"))

/- HOL4: Definition linesFD_def:
 linesFD fs fd =
   case get_fd_content fs fd of
   | NONE => []
   | SOME (content,pos) =>
       MAP (λx. x ++ "\n")
         (splitlines (DROP pos content)) -/
def linesFD (fs : IO_fs) (fd : Nat) : List (List char) :=
  match get_fd_content fs fd with
  | none => []
  | some (content, pos) => MAP (fun x => x ++ lit "\n") (misc.splitlines (DROP pos content))

/- HOL4: Definition lines_of_def:
  lines_of str =
    MAP (\x. strcat (implode x) (implode "\n"))
          (splitlines (explode str)) -/
def lines_of (str : mlstring) : List mlstring :=
  MAP (fun x => strcat (implode x) (implode (lit "\n"))) (misc.splitlines (explode str))

/- HOL4: Overload all_lines_inode =
  ``λfs ino. lines_of (implode (THE (ALOOKUP fs.inode_tbl ino)))`` -/
abbrev all_lines_inode (fs : IO_fs) (ino : inode) : List mlstring :=
  lines_of (implode (THE (ALOOKUP fs.inode_tbl ino)))

/- HOL4: Definition all_lines_file_def:
  all_lines_file fs fname =
    all_lines_inode fs (File (THE(ALOOKUP fs.files fname))) -/
def all_lines_file (fs : IO_fs) (fname : mlstring) : List mlstring :=
  all_lines_inode fs (File (THE (ALOOKUP fs.files fname)))

/- HOL4: Definition all_lines_stdin_def:
  all_lines_stdin fs = all_lines_inode fs (UStream «stdin») -/
def all_lines_stdin (fs : IO_fs) : List mlstring := all_lines_inode fs (UStream (mlit "stdin"))

/- HOL4: Definition all_lines_from_def:
  all_lines_from fs NONE = all_lines_stdin fs ∧
  all_lines_from fs (SOME fname) = all_lines_file fs fname -/
def all_lines_from (fs : IO_fs) : Option mlstring → List mlstring
  | none => all_lines_stdin fs
  | some fname => all_lines_file fs fname

/- HOL4: Definition lineForwardFD_def:
  lineForwardFD fs fd =
    case get_fd_content fs fd of
    | NONE => fs
    | SOME (content, pos) =>
      if pos < LENGTH content
      then let (l,r) = SPLITP ((=)#"\n") (DROP pos content) in
        forwardFD fs fd (LENGTH l + if NULL r then 0 else 1)
      else fs -/
def lineForwardFD (fs : IO_fs) (fd : Nat) : IO_fs :=
  match get_fd_content fs fd with
  | none => fs
  | some (content, pos) =>
    if pos < LENGTH content then
      let (l, r) := SPLITP (fun c => chr '\n' = c) (DROP pos content)
      forwardFD fs fd (LENGTH l + if NULL r then 0 else 1)
    else fs

/- HOL4: Definition STD_streams_def:
  STD_streams fs = ?inp out err.
    (ALOOKUP fs.inode_tbl (UStream «stdout») = SOME out) ∧
    (ALOOKUP fs.inode_tbl (UStream «stderr») = SOME err) ∧
    (∀fd md off. ALOOKUP fs.infds fd = SOME (UStream «stdin»,md,off) ⇔ fd = 0 ∧ md = ReadMode ∧ off = inp) ∧
    (∀fd md off. ALOOKUP fs.infds fd = SOME (UStream «stdout»,md,off) ⇔ fd = 1 ∧ md = WriteMode ∧ off = LENGTH out) ∧
    (∀fd md off. ALOOKUP fs.infds fd = SOME (UStream «stderr»,md,off) ⇔ fd = 2 ∧ md = WriteMode ∧ off = LENGTH err) -/
def STD_streams (fs : IO_fs) : Prop :=
  ∃ inp out err,
    ALOOKUP fs.inode_tbl (UStream (mlit "stdout")) = some out ∧
    ALOOKUP fs.inode_tbl (UStream (mlit "stderr")) = some err ∧
    (∀ fd md off, ALOOKUP fs.infds fd = some (UStream (mlit "stdin"), md, off) ↔
      fd = 0 ∧ md = ReadMode ∧ off = inp) ∧
    (∀ fd md off, ALOOKUP fs.infds fd = some (UStream (mlit "stdout"), md, off) ↔
      fd = 1 ∧ md = WriteMode ∧ off = LENGTH out) ∧
    (∀ fd md off, ALOOKUP fs.infds fd = some (UStream (mlit "stderr"), md, off) ↔
      fd = 2 ∧ md = WriteMode ∧ off = LENGTH err)

/- HOL4: Definition get_mode_def:
  get_mode fs fd =
    OPTION_MAP (FST o SND) (ALOOKUP fs.infds fd) -/
def get_mode (fs : IO_fs) (fd : Nat) : Option mode :=
  OPTION_MAP (Prod.fst ∘ Prod.snd) (ALOOKUP fs.infds fd)

/- HOL4: Overload hard_link =
  ``λfs fn1 fn2. ∃ino.  ALOOKUP fs.files fn1 = SOME ino ∧
                        ALOOKUP fs.files fn2 = SOME ino`` -/
abbrev hard_link (fs : IO_fs) (fn1 fn2 : mlstring) : Prop :=
  ∃ ino, ALOOKUP fs.files fn1 = some ino ∧ ALOOKUP fs.files fn2 = some ino

/- HOL4: Definition pipe_def:
  pipe fs (fdin, fdout) c =
    (∃ ino ipos. ALOOKUP fs.infds fdin = SOME (UStream ino, ReadMode, ipos) ∧
            ALOOKUP fs.infds fdout = SOME (UStream ino, WriteMode, LENGTH c) ∧
            ALOOKUP fs.inode_tbl (UStream ino) = SOME c) -/
def pipe (fs : IO_fs) : Nat × Nat → List char → Prop
  | (fdin, fdout), c =>
    ∃ ino ipos, ALOOKUP fs.infds fdin = some (UStream ino, ReadMode, ipos) ∧
      ALOOKUP fs.infds fdout = some (UStream ino, WriteMode, LENGTH c) ∧
      ALOOKUP fs.inode_tbl (UStream ino) = some c

end fsFFIProps

namespace Aux.M7PartB
open HOL mlstring fsFFI fsFFIProps

variable {α β : Type}

theorem dom (l : List (α × β)) (x : α) :
    x ∈ FDOM (alist_to_fmap l) ↔ ∃ y, ALOOKUP l x = some y := by
  change ((alist_to_fmap l).look x).isSome = true ↔ _
  rw [Aux.look_alist_to_fmap]
  cases ALOOKUP l x <;> simp

theorem keysUpd (k : α) (f : β → β) (l : List (α × β)) :
    List.map Prod.fst (AFUPDKEY k f l) = List.map Prod.fst l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a <;> simp [AFUPDKEY, h, MAP] at * <;> assumption

theorem domUpd (k : α) (f : β → β) (l : List (α × β)) :
    FDOM (alist_to_fmap (AFUPDKEY k f l)) = FDOM (alist_to_fmap l) := by
  funext x
  apply propext
  change x ∈ FDOM (alist_to_fmap (AFUPDKEY k f l)) ↔ x ∈ FDOM (alist_to_fmap l)
  rw [dom, dom]
  have e : ALOOKUP (AFUPDKEY k f l) x = none ↔ ALOOKUP l x = none := by
    rw [Aux.ALOOKUP_none_iff, Aux.ALOOKUP_none_iff, keysUpd]
  cases h : ALOOKUP (AFUPDKEY k f l) x <;> cases g : ALOOKUP l x <;> simp_all

theorem lookupUpd (k : α) (f : β → β) (l : List (α × β)) (q : α) :
    ALOOKUP (AFUPDKEY k f l) q =
      if k = q then OPTION_MAP f (ALOOKUP l q) else ALOOKUP l q := by
  induction l with
  | nil => simp [AFUPDKEY, ALOOKUP, OPTION_MAP]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a
    · subst a
      by_cases g : k = q <;> simp [AFUPDKEY, ALOOKUP, g, OPTION_MAP]
    · by_cases g : a = q
      · subst q; simp [AFUPDKEY, ALOOKUP, h]
      · simp [AFUPDKEY, ALOOKUP, h, g, ih]

theorem updComp (k : α) (f g : β → β) (l : List (α × β)) :
    AFUPDKEY k f (AFUPDKEY k g l) = AFUPDKEY k (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a <;> simp [AFUPDKEY, h, ih]

theorem updFixed (k : α) (f : β → β) (l : List (α × β))
    (hf : ∀ x, ALOOKUP l k = some x → f x = x) : AFUPDKEY k f l = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a
    · subst a; simp [AFUPDKEY, hf b (by simp [ALOOKUP])]
    · simp [AFUPDKEY, h, ih (by simpa [ALOOKUP, Ne.symm h] using hf)]

theorem updDel (k : α) (f : β → β) (l : List (α × β)) :
    ADELKEY k (AFUPDKEY k f l) = ADELKEY k l := by
  unfold ADELKEY
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a
    · subst a; simp [AFUPDKEY, FILTER]
    · simp [AFUPDKEY, h, FILTER, Ne.symm h, ih]

theorem delMissing (k : α) (l : List (α × β)) (h : k ∉ l.map Prod.fst) :
    ADELKEY k l = l := by
  unfold ADELKEY
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [FILTER, Ne.symm h.1, ih h.2]

theorem lookupDel (k : α) (l : List (α × β)) (q : α) :
    ALOOKUP (ADELKEY k l) q = if k = q then none else ALOOKUP l q := by
  unfold ADELKEY
  induction l with
  | nil => simp [FILTER, ALOOKUP]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a = k
    · subst a; by_cases g : k = q
      · subst q; simp [FILTER, ALOOKUP, ih]
      · simp [FILTER, ALOOKUP, g, ih]
    · by_cases g : k = q
      · subst q; simp [FILTER, ALOOKUP, h, ih]
      · simp [FILTER, ALOOKUP, h, g, ih]

theorem validUpd (fd k : Nat) (f : Nat → Nat) (l : List (Nat × inode × mode × Nat)) :
    validFileFD fd (AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) l) ↔ validFileFD fd l := by
  unfold validFileFD
  simp only [lookupUpd]
  by_cases e : k = fd
  · cases ALOOKUP l fd with
    | none => simp [e, OPTION_MAP]
    | some p =>
      rcases p with ⟨i,m,o⟩
      cases i <;> simp [e, OPTION_MAP, PAIR_MAP, I]
  · simp [e]

theorem wfPos (fs : IO_fs) (k : Nat) (f : Nat → Nat) :
    wfFS {fs with infds := AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) fs.infds} ↔ wfFS fs := by
  simp only [wfFS, domUpd, consistentFS, liveFS]
  have aux (fd : Nat) :
      (∃ i off, (if k = fd then OPTION_MAP (PAIR_MAP I (PAIR_MAP I f)) (ALOOKUP fs.infds fd)
        else ALOOKUP fs.infds fd) = some (i,off) ∧ i ∈ FDOM (alist_to_fmap fs.inode_tbl)) ↔
      (∃ i off, ALOOKUP fs.infds fd = some (i,off) ∧ i ∈ FDOM (alist_to_fmap fs.inode_tbl)) := by
    split
    · cases ALOOKUP fs.infds fd with
      | none => simp [OPTION_MAP]
      | some p => rcases p with ⟨i,m,o⟩; simp [OPTION_MAP, PAIR_MAP, I]
    · rfl
  apply and_congr_left
  intro _
  apply forall_congr'
  intro fd
  apply forall_congr'
  intro _
  apply and_congr_right
  intro _
  rw [lookupUpd]
  by_cases e : k = fd <;> simpa only [e, if_true, if_false] using aux fd

theorem content {fs : IO_fs} {fd : Nat} {c : List char} {p : Nat}
    (h : get_fd_content fs fd = some (c,p)) :
    ∃ i m, ALOOKUP fs.infds fd = some (i,m,p) ∧ ALOOKUP fs.inode_tbl i = some c := by
  cases e : ALOOKUP fs.infds fd with
  | none => simp [get_fd_content, e, OPTION_BIND] at h
  | some v =>
    rcases v with ⟨i,m,q⟩
    cases g : ALOOKUP fs.inode_tbl i <;> simp [get_fd_content, e, g, OPTION_BIND] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨i,m,rfl,g⟩

theorem fdSpec (fs : IO_fs) :
    ¬ MEM (nextFD fs) (MAP Prod.fst fs.infds) ∧
    ∀ m, m < nextFD fs → ¬ ¬ MEM m (MAP Prod.fst fs.infds) := by
  refine Aux.LEAST_spec (fun n => ¬ MEM n (MAP Prod.fst fs.infds)) ?_
  generalize MAP Prod.fst fs.infds = l
  induction l with
  | nil => exact ⟨0, by simp [MEM]⟩
  | cons a l ih =>
    refine ⟨l.sum + a + 1, ?_⟩
    simp only [MEM, List.mem_cons, not_or]
    constructor
    · omega
    · intro h
      have bound : ∀ q, q ∈ l → q ≤ l.sum := by
        clear h ih
        induction l with
        | nil => simp
        | cons y ys hy =>
          intro q hq
          simp only [List.mem_cons] at hq
          rw [List.sum_cons]
          rcases hq with rfl | hq
          · omega
          · exact Nat.le_add_left_of_le (hy q hq)
      have hle := bound _ h
      omega

theorem tailCons (x : Nat) (t : llist Nat) : LTL (LCONS x t) = some t := by
  have ok : ∀ n, (if n = 0 then some x else llist_rep t (n-1)) = none →
      (if n+1 = 0 then some x else llist_rep t (n+1-1)) = none := by
    rintro (_|n) <;> simp [llist_rep]
    exact t.ok n
  unfold LTL LHD LCONS llist_rep llist_abs
  unfold llist_rep at ok
  simp only [dif_pos ok]
  simp [llist_rep, llist_abs, t.ok]
  rw [dif_pos t.ok]

theorem liveTail {l : llist Nat} (h : live_numchars l) :
    ∃ t, LTL l = some t ∧ live_numchars t := by
  obtain ⟨nf,Q,hq,step⟩ := h
  obtain ⟨x,t,rfl,_,ht⟩ := step l hq
  exact ⟨t,tailCons x t,fun g => nf (.cons x t g),Q,ht,step⟩

theorem liveDrop (n : Nat) {l : llist Nat} (h : live_numchars l) :
    ∃ t, LDROP n l = some t ∧ live_numchars t := by
  induction n generalizing l with
  | zero => exact ⟨l, rfl, h⟩
  | succ n ih =>
    obtain ⟨t,e,g⟩ := liveTail h
    simpa [LDROP, e, OPTION_MAP, OPTION_JOIN] using ih g

theorem openEq (s : mlstring) (fs : IO_fs) (md : mode) (n : Nat) :
    openFile s fs md n =
    if nextFD fs ≤ fs.maxFD then
      match ALOOKUP fs.files s with
      | none => none
      | some i => match ALOOKUP fs.inode_tbl (File i) with
        | none => none
        | some _ => some (nextFD fs, {fs with infds := (nextFD fs,File i,md,n) :: fs.infds})
    else none := by
  by_cases a : nextFD fs ≤ fs.maxFD
  · cases e : ALOOKUP fs.files s with
    | none => simp [openFile, OPTION_IGNORE_BIND, OPTION_BIND, OPTION_GUARD, a, e]
    | some i =>
      cases g : ALOOKUP fs.inode_tbl (File i) <;>
        simp [openFile, OPTION_IGNORE_BIND, OPTION_BIND, OPTION_GUARD, a, e, g]
  · simp [openFile, OPTION_IGNORE_BIND, OPTION_BIND, OPTION_GUARD, a]

theorem fastEq (fs : IO_fs) (fd : Nat) :
    fastForwardFD fs fd =
      match get_fd_content fs fd with
      | none => fs
      | some (c,_) => {fs with infds := AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (MAX (LENGTH c)))) fs.infds} := by
  cases e : ALOOKUP fs.infds fd with
  | none => simp [fastForwardFD,get_fd_content,e,OPTION_BIND,misc.the]
  | some v =>
    rcases v with ⟨i,m,p⟩
    cases g : ALOOKUP fs.inode_tbl i <;>
      simp [fastForwardFD,get_fd_content,e,g,OPTION_BIND,misc.the]

theorem modeUpd (fs : IO_fs) (k : Nat) (f : Nat → Nat) (q : Nat) :
    get_mode {fs with infds := AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) fs.infds} q =
    get_mode fs q := by
  simp only [get_mode, lookupUpd]
  split
  · cases ALOOKUP fs.infds q <;> rfl
  · rfl

theorem fresh (fs : IO_fs) :
    (∀ f, ALOOKUP fs.files f ≠ some (fresh_iname fs.inode_tbl fs.files fs.infds)) ∧
    (∀ d i off, ALOOKUP fs.infds d = some (i,off) →
      get_iname i ≠ fresh_iname fs.inode_tbl fs.files fs.infds) := by
  have ex : ∃ f, fsFFI.Aux.fresh_iname_spec f := by
    let avoid := fun (a : List (inode × List char)) (b : List (mlstring × mlstring))
        (c : List (Nat × inode × mode × Nat)) =>
      a.map (fun x => get_iname x.1) ++ b.map Prod.snd ++ c.map (fun x => get_iname x.2.1)
    have free (l : List mlstring) : ∃ s, s ∉ l := by
      have bound : ∃ n, ∀ s ∈ l, (explode s).length < n := by
        induction l with
        | nil => exact ⟨0,by simp⟩
        | cons s l ih =>
          obtain ⟨n,h⟩ := ih
          refine ⟨n + (explode s).length + 1,?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl|g
          · omega
          · have := h t g; omega
      obtain ⟨n,h⟩ := bound
      refine ⟨implode (List.replicate n (chr 'a')), fun e => ?_⟩
      have := h _ e
      simp [explode_implode] at this
    refine ⟨fun a b c => Classical.choose (free (avoid a b c)),?_⟩
    intro a b c
    have h := Classical.choose_spec (free (avoid a b c))
    try dsimp only
    generalize Classical.choose (free (avoid a b c)) = name at h ⊢
    simp only [avoid,List.mem_append,not_or] at h
    refine ⟨?_,?_,?_,?_⟩
    · intro f e
      exact h.1.2 (List.mem_map.mpr ⟨_,Aux.ALOOKUP_some_mem _ _ _ e,rfl⟩)
    · intro fd i o e g
      exact h.2 (List.mem_map.mpr ⟨_,Aux.ALOOKUP_some_mem _ _ _ e,g⟩)
    · apply (Aux.ALOOKUP_none_iff _ _).mpr
      intro e
      obtain ⟨x,g,t⟩ := List.mem_map.mp e
      exact h.1.1 (List.mem_map.mpr ⟨x,g,by rw [t]; rfl⟩)
    · apply (Aux.ALOOKUP_none_iff _ _).mpr
      intro e
      obtain ⟨x,g,t⟩ := List.mem_map.mp e
      exact h.1.1 (List.mem_map.mpr ⟨x,g,by rw [t]; rfl⟩)
  have g := (HOL.Aux.specPick fsFFI.Aux.fresh_iname_spec).property ex fs.inode_tbl fs.files fs.infds
  exact ⟨g.1,g.2.1⟩

theorem updComm (k j : α) (f g : β → β) (l : List (α × β)) (ne : k ≠ j) :
    AFUPDKEY k f (AFUPDKEY j g l) = AFUPDKEY j g (AFUPDKEY k f l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    by_cases e : k = x
    · subst x; simp [AFUPDKEY,Ne.symm ne]
    by_cases d : j = x
    · subst x; simp [AFUPDKEY,ne]
    simp [AFUPDKEY,e,d,ih]

theorem updDelComm (k j : α) (f : β → β) (l : List (α × β)) (ne : k ≠ j) :
    AFUPDKEY k f (ADELKEY j l) = ADELKEY j (AFUPDKEY k f l) := by
  unfold ADELKEY
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    by_cases e : k = x
    · subst x; simp [AFUPDKEY, FILTER,ne]
    by_cases d : j = x
    · subst x; simp [AFUPDKEY,FILTER,ne,ih]
    simp [AFUPDKEY,FILTER,e,Ne.symm d,ih]

theorem dropAdd (k m : Nat) (l : llist Nat) (h : ¬ LFINITE l) :
    THE (LDROP m (THE (LDROP k l))) = THE (LDROP (k+m) l) := by
  induction k generalizing l with
  | zero => simp [LDROP,THE]
  | succ k ih =>
    have hc : ∃ x t, l = LCONS x t := by
      cases e : l.rep 0 with
      | none =>
        exfalso
        apply h
        have hn : ∀ n, l.rep n = none := by
          intro n; induction n with
          | zero => exact e
          | succ n ih => exact l.ok _ ih
        have he : l = LNIL := by
          unfold LNIL llist_abs
          rw [dif_pos (by simp)]
          have he := funext hn
          have ext : ∀ a b : llist Nat, a.rep = b.rep → a = b := by
            rintro ⟨a,_⟩ ⟨b,_⟩ e; cases e; rfl
          exact ext _ _ he
        rw [he]; exact .nil
      | some x =>
        let t : llist Nat := ⟨fun n => l.rep (n+1), fun n => l.ok (n+1)⟩
        refine ⟨x,t,?_⟩
        have he : (fun n => if n = 0 then some x else llist_rep t (n-1)) = l.rep := by
          funext n
          cases n <;> simp [e,t,llist_rep]
        unfold LCONS
        rw [he,llist_abs,dif_pos l.ok]
    obtain ⟨x,t,rfl⟩ := hc
    simpa [Nat.succ_add,LDROP,tailCons,OPTION_MAP,OPTION_JOIN] using
      ih t (fun g => h (.cons _ _ g))

theorem splitLength (l : List char) :
    let t := SPLITP (fun c => chr '\n' = c) l
    LENGTH t.1 + (if NULL t.2 then 0 else 1) ≤ LENGTH l := by
  rcases Aux.decomp (fun c => chr '\n' = c) l with h | ⟨x,d,y,rfl,h,g⟩
  · simp [Aux.SPLITP_noP _ _ h,NULL]
  · simp [Aux.SPLITP_split _ _ _ g _ h,NULL,LENGTH]

theorem splitDrop (l : List char) :
    let t := SPLITP (fun c => chr '\n' = c) l
    misc.splitlines (DROP (LENGTH t.1 + (if NULL t.2 then 0 else 1)) l) =
      DROP 1 (misc.splitlines l) := by
  rcases Aux.decomp (fun c => chr '\n' = c) l with h | ⟨x,d,y,rfl,h,g⟩
  · simp [Aux.SPLITP_noP _ _ h,NULL,LENGTH,DROP,Aux.splitlines_noP l h,
      misc.splitlines_eq_nil]
    split <;> simp [misc.splitlines_eq_nil]
  · simp [Aux.SPLITP_split _ _ _ g _ h,NULL,LENGTH,DROP,Aux.splitlines_split d y g x h,
      ← List.drop_drop]

theorem splitConcat (l : List char) :
    let lines := MAP (fun x => x ++ lit "\n") (misc.splitlines l)
    lines.flatten = l ∨ lines.flatten = l ++ lit "\n" := by
  rcases Aux.decomp (fun c => chr '\n' = c) l with h | ⟨x,d,y,rfl,h,g⟩
  · rw [Aux.splitlines_noP _ h]
    split <;> simp_all [MAP]
  · have ih := splitConcat y
    rw [Aux.splitlines_split d y g x h]
    change chr '\n' = d at g
    subst d
    have s : lit "\n" = [chr '\n'] := rfl
    rcases ih with a|a
    · left; simp only [MAP,List.map_cons,List.flatten_cons] at *
      rw [a,s]; simp
    · right; simp only [MAP,List.map_cons,List.flatten_cons] at *
      rw [a,s]; simp
termination_by l.length
decreasing_by subst l; simp; omega

theorem openFSEq (s : mlstring) (fs : IO_fs) (md : mode) (n : Nat) :
    openFileFS s fs md n =
    if nextFD fs ≤ fs.maxFD then
      match ALOOKUP fs.files s with
      | none => fs
      | some i => match ALOOKUP fs.inode_tbl (File i) with
        | none => fs
        | some _ => {fs with infds := (nextFD fs,File i,md,n) :: fs.infds}
    else fs := by
  simp only [openFileFS,openEq]
  by_cases a : nextFD fs ≤ fs.maxFD
  · cases e : ALOOKUP fs.files s with
    | none => simp [a,e]
    | some i => cases g : ALOOKUP fs.inode_tbl (File i) <;> simp [a,e,g]
  · simp [a]

theorem streamPos (fs : IO_fs) (k : Nat) (f : Nat → Nat)
    (s : mlstring) (n : Nat) (m : mode) (p : Nat)
    (h : ∀ d r q, ALOOKUP fs.infds d = some (UStream s,r,q) ↔ d = n ∧ r = m ∧ q = p) :
    ∀ d r q, ALOOKUP (AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) fs.infds) d =
      some (UStream s,r,q) ↔ d = n ∧ r = m ∧ q = (if k = n then f p else p) := by
  intro d r q
  rw [lookupUpd]
  by_cases a : d = n
  · subst d
    have e := (h n m p).mpr ⟨rfl,rfl,rfl⟩
    by_cases g : k = n <;> simp [g,e,OPTION_MAP,PAIR_MAP,I,eq_comm]
  · by_cases b : k = d
    · rw [if_pos b]
      cases e : ALOOKUP fs.infds d with
      | none => simp [a,OPTION_MAP]
      | some z =>
        rcases z with ⟨i,t,l⟩
        have ne : i ≠ UStream s := by
          rintro rfl
          exact a ((h _ _ _).mp e).1
        simp [a,OPTION_MAP,PAIR_MAP,I,ne]
    · simp [b,h,a]

theorem streamChange (fs : IO_fs) (k : Nat) (f : Nat → Nat)
    (ne : k ≠ 1 ∧ k ≠ 2) (h : STD_streams fs) :
    STD_streams {fs with infds := AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) fs.infds} := by
  obtain ⟨p,o,e,a,b,c,d,g⟩ := h
  refine ⟨if k = 0 then f p else p,o,e,a,b,streamPos fs k f _ _ _ _ c,?_,?_⟩
  · simpa only [if_neg ne.1] using streamPos fs k f _ _ _ _ d
  · simpa only [if_neg ne.2] using streamPos fs k f _ _ _ _ g

theorem streamIff (fs : IO_fs) (k : Nat) (f : Nat → Nat) (ne : k ≠ 1 ∧ k ≠ 2) :
    STD_streams {fs with infds := AFUPDKEY k (PAIR_MAP I (PAIR_MAP I f)) fs.infds} ↔
    STD_streams fs := by
  refine ⟨fun h => ?_,streamChange fs k f ne⟩
  let p := (THE (ALOOKUP fs.infds k)).2.2
  have t := streamChange _ k (K p) ne h
  simp only [updComp] at t
  rw [updFixed] at t
  · exact t
  · rintro ⟨i,m,q⟩ g
    simp [p,g,THE,K,PAIR_MAP,I]

theorem streamWrite (fs : IO_fs) (k pos : Nat) (c : List char) (i : inode)
    (m : mode) (p : Nat) (s : mlstring) (n : Nat) (out : List char)
    (a : ALOOKUP fs.infds k = some (i,m,p))
    (b : ALOOKUP fs.inode_tbl (UStream s) = some out)
    (h : ∀ d r q, ALOOKUP fs.infds d = some (UStream s,r,q) ↔
      d = n ∧ r = WriteMode ∧ q = LENGTH out)
    (g : k = n → LENGTH c = pos) :
    ALOOKUP (AFUPDKEY i (K c) fs.inode_tbl) (UStream s) = some (if k = n then c else out) ∧
    LENGTH (if k = n then c else out) = (if k = n then K pos (LENGTH out) else LENGTH out) := by
  by_cases e : k = n
  · have t := (h k WriteMode (LENGTH out)).mpr ⟨e,rfl,rfl⟩
    rw [a,Option.some.injEq,Prod.mk.injEq] at t
    simp [t.1,lookupUpd,b,e,g e,OPTION_MAP,K]
  · have d : i ≠ UStream s := by
      rintro rfl
      exact e ((h _ _ _).mp a).1
    simp [lookupUpd,d,b,e]

end Aux.M7PartB

namespace fsFFIProps
open HOL mlstring cfHeapsBase fsFFI Marshalling Aux.M7PartB

/- HOL4: !fs. fs = fs with numchars := fs.numchars -/
theorem numchars_self : ∀ fs : IO_fs, fs = { fs with numchars := fs.numchars } := by
  intros; rfl

/- HOL4: ¬MEM (nextFD fs) (MAP FST fs.infds) -/
theorem NOT_MEM_nextFD (fs : IO_fs) : ¬ MEM (nextFD fs) (MAP Prod.fst fs.infds) := by
  exact (fdSpec fs).1

/- HOL4: CARD (set (MAP FST fs.infds)) < x ⇒ nextFD fs < x -/
theorem nextFD_ltX (fs : IO_fs) (x : Nat) :
    CARD (LIST_TO_SET (MAP Prod.fst fs.infds)) < x → nextFD fs < x := by
  intro h
  let l := MAP Prod.fst fs.infds
  obtain ⟨u,hu,e⟩ := Aux.FINITE_list (Aux.FINITE_of_list l (LIST_TO_SET l) (fun _ => Iff.rfl))
  change CARD (LIST_TO_SET l) < x at h
  rw [Aux.CARD_eq _ _ hu e] at h
  have sub : ∀ n ∈ List.range (nextFD fs), n ∈ u := by
    intro n hn
    apply (e n).mp
    exact Classical.byContradiction ((fdSpec fs).2 n (List.mem_range.mp hn))
  have b := Aux.length_le_of_nodup_subset List.nodup_range sub
  rw [List.length_range] at b
  omega

/- HOL4: hasFreeFD fs ⇒ nextFD fs ≤ fs.maxFD -/
theorem nextFD_maxFD (fs : IO_fs) : hasFreeFD fs → nextFD fs ≤ fs.maxFD := by
  intro h
  have g := nextFD_ltX fs _ h
  unfold MIN at g
  split at g <;> omega

/- HOL4: CARD (set (MAP FST fs.infds)) ≤ x ⇒ nextFD fs ≤ x -/
theorem nextFD_leX (fs : IO_fs) (x : Nat) :
    CARD (LIST_TO_SET (MAP Prod.fst fs.infds)) ≤ x → nextFD fs ≤ x := by
  intro h
  exact Nat.le_of_lt_succ (nextFD_ltX fs _ (Nat.lt_succ_of_le h))

/- HOL4: ∀f m n fs. ¬MEM (nextFD fs,f,m,n) fs.infds -/
theorem nextFD_NOT_MEM : ∀ (f : inode) (m : mode) (n : Nat) (fs : IO_fs),
    ¬ MEM (nextFD fs, f, m, n) fs.infds := by
  intro f m n fs h
  exact NOT_MEM_nextFD fs (List.mem_map.mpr ⟨_, h, rfl⟩)

/- HOL4: !fs ll. nextFD (fs with numchars := ll) = nextFD fs -/
theorem nextFD_numchars : ∀ (fs : IO_fs) (ll : llist Nat),
    nextFD { fs with numchars := ll } = nextFD fs := by
  intros; rfl

/- HOL4: !fs fd n ll. bumpFD fd (fs with numchars := ll) n =
        (bumpFD fd fs n) with numchars := THE (LTL ll) -/
theorem bumpFD_numchars : ∀ (fs : IO_fs) (fd n : Nat) (ll : llist Nat),
    bumpFD fd { fs with numchars := ll } n =
      { bumpFD fd fs n with numchars := THE (LTL ll) } := by
  intros; rfl

/- HOL4: (bumpFD fd fs n).inode_tbl = fs.inode_tbl -/
theorem bumpFD_inode_tbl (fd : Nat) (fs : IO_fs) (n : Nat) :
    (bumpFD fd fs n).inode_tbl = fs.inode_tbl := by
  intros; rfl

/- HOL4: (bumpFD fd fs n).files = fs.files -/
theorem bumpFD_files (fd : Nat) (fs : IO_fs) (n : Nat) :
    (bumpFD fd fs n).files = fs.files := by
  intros; rfl

/- HOL4: !fs fd n1 n2.
    bumpFD fd (bumpFD fd fs n1) n2 =
    bumpFD fd fs (n1 + n2) with numchars := THE (LTL (THE (LTL fs.numchars))) -/
theorem bumpFD_o : ∀ (fs : IO_fs) (fd n1 n2 : Nat),
    bumpFD fd (bumpFD fd fs n1) n2 =
      { bumpFD fd fs (n1 + n2) with numchars := THE (LTL (THE (LTL fs.numchars))) } := by
  intro fs fd n m
  simp [bumpFD, updComp, PAIR_MAP, I, Nat.add_left_comm, Nat.add_assoc]
  rfl

/- HOL4: bumpFD fd fs 0 = fs with numchars := THE (LTL fs.numchars) -/
theorem bumpFD_0 (fd : Nat) (fs : IO_fs) :
    bumpFD fd fs 0 = { fs with numchars := THE (LTL fs.numchars) } := by
  unfold bumpFD
  rw [updFixed _ _ _ (by rintro ⟨i,m,p⟩ _; simp [PAIR_MAP,I])]

/- HOL4: !fd fs ll. validFD fd fs <=> validFD fd (fs with numchars := ll) -/
theorem validFD_numchars : ∀ (fd : Nat) (fs : IO_fs) (ll : llist Nat),
    validFD fd fs ↔ validFD fd { fs with numchars := ll } := by
  intros; rfl

/- HOL4: validFD fd' fs ⇒ validFD fd' (bumpFD fd fs n) -/
theorem validFD_bumpFD (fd' : Nat) (fs : IO_fs) (fd n : Nat) :
    validFD fd' fs → validFD fd' (bumpFD fd fs n) := by
  simp [validFD, bumpFD, domUpd]

/- HOL4: validFD fd fs ==> ?v. ALOOKUP fs.infds fd = SOME v -/
theorem validFD_ALOOKUP (fd : Nat) (fs : IO_fs) :
    validFD fd fs → ∃ v, ALOOKUP fs.infds fd = some v := by
  exact (dom _ _).mp

/- HOL4: ALOOKUP fs.infds fd = SOME (fname, md, pos) ⇒ validFD fd fs -/
theorem ALOOKUP_validFD (fs : IO_fs) (fd : Nat) (fname : inode) (md : mode) (pos : Nat) :
    ALOOKUP fs.infds fd = some (fname, md, pos) → validFD fd fs := by
  intro h
  exact (dom _ _).mpr ⟨_,h⟩

/- HOL4: ~validFD (nextFD fs) fs -/
theorem validFD_nextFD (fs : IO_fs) : ¬ validFD (nextFD fs) fs := by
  intro h
  obtain ⟨v,e⟩ := validFD_ALOOKUP _ _ h
  rw [(Aux.ALOOKUP_none_iff _ _).mpr (NOT_MEM_nextFD fs)] at e
  contradiction

/- HOL4: ∀cs. ¬MEM 0w cs ⇒ getNullTermStr (cs++(0w::ls)) = SOME (MAP (CHR o w2n) cs) -/
theorem getNullTermStr_add_null (ls : List word8) : ∀ cs : List word8,
    ¬ MEM (n2w 0) cs → getNullTermStr (cs ++ (n2w 0 :: ls)) = some (MAP (CHR ∘ w2n) cs) := by
  intro cs h
  have e : findi (n2w 0) (cs ++ (n2w 0 :: ls)) = cs.length := by
    induction cs with
    | nil => simp [findi]
    | cons a t ih =>
      simp [MEM] at h
      simp [findi, h.1, ih h.2, Nat.add_comm]
  simp [getNullTermStr, e, LENGTH, TAKE]

/- HOL4: ∀cs l. LENGTH cs < LENGTH l ∧ ¬MEM 0w cs ⇒
          getNullTermStr (insert_atI (cs++[0w]) 0 l) = SOME (MAP (CHR o w2n) cs) -/
theorem getNullTermStr_insert_atI : ∀ cs l : List word8,
    LENGTH cs < LENGTH l ∧ ¬ MEM (n2w 0) cs →
    getNullTermStr (misc.insert_atI (cs ++ [n2w 0]) 0 l) = some (MAP (CHR ∘ w2n) cs) := by
  rintro cs l ⟨_,h⟩
  simp only [misc.insert_atI, TAKE, List.take_zero, List.nil_append, List.append_assoc,
    List.cons_append, List.nil_append]
  exact getNullTermStr_add_null _ _ h

/- HOL4: consistentFS (fs with numchars := ll) ⇔ consistentFS fs -/
theorem consistentFS_with_numchars (fs : IO_fs) (ll : llist Nat) :
    consistentFS { fs with numchars := ll } ↔ consistentFS fs := by
  intros; rfl

/- HOL4: consistentFS (fs with inode_tbl updated_by AFUPDKEY k v) ⇔ consistentFS fs -/
theorem consistentFS_AFUPDKEY (fs : IO_fs) (k : inode) (v : List char → List char) :
    consistentFS { fs with inode_tbl := AFUPDKEY k v fs.inode_tbl } ↔ consistentFS fs := by
  simp [consistentFS, domUpd]

/- HOL4: !fs ll. wfFS fs ==> ¬LFINITE ll ==>
          always (eventually (λll. ∃k. LHD ll = SOME k ∧ k ≠ 0)) ll ==>
          wfFS (fs with numchars := ll) -/
theorem wfFS_numchars : ∀ (fs : IO_fs) (ll : llist Nat),
    wfFS fs → ¬ LFINITE ll →
    always (eventually fun ll => ∃ k, LHD ll = some k ∧ k ≠ 0) ll →
    wfFS { fs with numchars := ll } := by
  rintro fs ll ⟨a,b,_⟩ c d
  exact ⟨a,b,c,d⟩

/- HOL4: !fs ll. wfFS (fs with numchars := ll) ==>
          wfFS (fs with numchars := THE (LTL ll)) -/
theorem wfFS_LTL : ∀ (fs : IO_fs) (ll : llist Nat),
    wfFS { fs with numchars := ll } → wfFS { fs with numchars := THE (LTL ll) } := by
  rintro fs ll ⟨a,b,c⟩
  obtain ⟨t,e,h⟩ := liveTail c
  rw [e]
  exact ⟨a,b,h⟩

/- HOL4: wfFS fs ⇒ wfFS (openFileFS fnm fs md off) -/
theorem wfFS_openFile (fs : IO_fs) (fnm : mlstring) (md : mode) (off : Nat) :
    wfFS fs → wfFS (openFileFS fnm fs md off) := by
  intro h
  simp only [openFSEq]
  split
  · split
    · exact h
    · split
      · exact h
      · rename_i i e c j
        refine ⟨?_,h.2⟩
        simp only [dom,ALOOKUP]
        intro fd d
        by_cases b : nextFD fs = fd
        · subst fd
          exact ⟨by assumption,_,_,if_pos rfl,_,j⟩
        · simp only [if_neg b] at d ⊢
          simpa only [dom] using h.1 fd ((dom _ _).mpr d)
  · exact h

/- HOL4: wfFS fs ⇒ wfFS (fs with infds updated_by ADELKEY k) -/
theorem wfFS_ADELKEY (fs : IO_fs) (k : Nat) :
    wfFS fs → wfFS { fs with infds := ADELKEY k fs.infds } := by
  rintro ⟨a,b,c⟩
  refine ⟨?_,b,c⟩
  simp only [dom, lookupDel]
  intro fd h
  split at h
  · simp at h
  · rename_i g
    simpa [dom,lookupDel,g] using a fd ((dom _ _).mpr h)

/- HOL4: wfFS fs ==> wfFS (fs with numchars := (THE (LDROP k fs.numchars))) -/
theorem wfFS_LDROP (fs : IO_fs) (k : Nat) :
    wfFS fs → wfFS { fs with numchars := THE (LDROP k fs.numchars) } := by
  rintro ⟨a,b,c⟩
  obtain ⟨t,e,h⟩ := liveDrop k c
  rw [e]
  exact ⟨a,b,h⟩

/- HOL4: wfFS fs ⇒ wfFS (bumpFD fd fs n) -/
theorem wfFS_bumpFD (fs : IO_fs) (fd n : Nat) : wfFS fs → wfFS (bumpFD fd fs n) := by
  intro h
  have w := (wfPos fs fd (fun m => n + m)).mpr h
  obtain ⟨t,e,g⟩ := liveTail h.2.2
  exact ⟨w.1,w.2.1,by simp [liveFS,bumpFD,e,THE,g]⟩

/- HOL4: eof fd (fs with numchars := ll) = eof fd fs -/
theorem eof_numchars (fd : Nat) (fs : IO_fs) (ll : llist Nat) :
    eof fd { fs with numchars := ll } = eof fd fs := by
  intros; rfl

/- HOL4: wfFS fs ∧ validFD fd fs ⇒
   ∃b. eof fd fs = SOME b -/
theorem wfFS_eof_EQ_SOME (fs : IO_fs) (fd : Nat) :
    wfFS fs ∧ validFD fd fs → ∃ b, eof fd fs = some b := by
  rintro ⟨h,v⟩
  obtain ⟨_,i,⟨m,p⟩,e,d⟩ := h.1 fd v
  obtain ⟨c,g⟩ := (dom _ _).mp d
  simp [eof, e,g, OPTION_BIND]
  exact ⟨_,Iff.rfl⟩

/- HOL4: !fd fs n fs'. 0 < n ⇒ read fd fs n = SOME ([], fs') ⇒ eof fd fs = SOME T -/
theorem eof_read : ∀ (fd : Nat) (fs : IO_fs) (n : Nat) (fs' : IO_fs),
    0 < n → fsFFI.read fd fs n = some ([], fs') → eof fd fs = some True := by
  intro fd fs n fs' hn h
  cases e : ALOOKUP fs.infds fd with
  | none => simp [fsFFI.read,e,OPTION_BIND] at h
  | some v =>
    rcases v with ⟨i,m,p⟩
    cases g : ALOOKUP fs.inode_tbl i <;> cases j : LHD fs.numchars <;> by_cases b : m = ReadMode <;>
      simp [fsFFI.read,e,g,j,b,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD] at h
    have z := h.1
    simp [LENGTH,TAKE,DROP,MIN] at z
    simp [eof,e,g,OPTION_BIND,LENGTH]
    repeat' split at z
    all_goals omega

/- HOL4: get_fd_content fs fd = SOME (content,pos) ⇒ eof fd fs = SOME (¬(pos < LENGTH content)) -/
theorem get_fd_content_eof (fs : IO_fs) (fd : Nat) (content : List char) (pos : Nat) :
    get_fd_content fs fd = some (content, pos) →
    eof fd fs = some (¬ (pos < LENGTH content)) := by
  intro h
  obtain ⟨i,m,e,g⟩ := Aux.M7PartB.content h
  simp [eof,e,g,OPTION_BIND]

/- HOL4: ~inFS_fname fs iname ⇒ openFile iname fs md off = NONE -/
theorem not_inFS_fname_openFile (fs : IO_fs) (iname : mlstring) (md : mode) (off : Nat) :
    ¬ inFS_fname fs iname → openFile iname fs md off = none := by
  intro h
  cases e : ALOOKUP fs.files iname with
  | none =>
    unfold openFile
    simp [OPTION_IGNORE_BIND, OPTION_GUARD,e,OPTION_BIND]
    split <;> rfl
  | some x => exact False.elim (h ⟨x,e⟩)

/- HOL4: ! fs fname. consistentFS fs /\  inFS_fname fs fname ⇒
    ∃ino content.
      ALOOKUP fs.files fname = SOME ino /\
      ALOOKUP fs.inode_tbl (File ino) = SOME content -/
theorem inFS_fname_ALOOKUP_EXISTS : ∀ (fs : IO_fs) (fname : mlstring),
    consistentFS fs ∧ inFS_fname fs fname →
    ∃ ino content,
      ALOOKUP fs.files fname = some ino ∧
      ALOOKUP fs.inode_tbl (File ino) = some content := by
  rintro fs f ⟨h,i,e⟩
  obtain ⟨c,g⟩ := (dom _ _).mp (h f i e)
  exact ⟨i,c,e,g⟩

/- HOL4: ALOOKUP fs.files fnm = SOME ino ==> inFS_fname fs fnm -/
theorem ALOOKUP_SOME_inFS_fname (fs : IO_fs) (fnm ino : mlstring) :
    ALOOKUP fs.files fnm = some ino → inFS_fname fs fnm := by
  exact fun h => ⟨_, h⟩

/- HOL4: ¬inFS_fname fs f ⇔ ALOOKUP fs.files f = NONE -/
theorem not_inFS_fname_ALOOKUP (fs : IO_fs) (f : mlstring) :
    ¬ inFS_fname fs f ↔ ALOOKUP fs.files f = none := by
  unfold inFS_fname
  cases ALOOKUP fs.files f <;> simp

/- HOL4: !fs f ino off md. consistentFS fs /\ inFS_fname fs f ∧ nextFD fs <= fs.maxFD ∧
   ALOOKUP fs.files f = SOME ino
   ⇒
   ALOOKUP (openFileFS f fs md off).infds (nextFD fs) = SOME (File ino,md,off) -/
theorem ALOOKUP_inFS_fname_openFileFS_nextFD :
    ∀ (fs : IO_fs) (f ino : mlstring) (off : Nat) (md : mode),
      consistentFS fs ∧ inFS_fname fs f ∧ nextFD fs ≤ fs.maxFD ∧ ALOOKUP fs.files f = some ino →
      ALOOKUP (openFileFS f fs md off).infds (nextFD fs) = some (File ino, md, off) := by
  rintro fs f i p m ⟨h,_,a,e⟩
  obtain ⟨c,g⟩ := (dom _ _).mp (h _ _ e)
  simp [openFileFS,openFile,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_GUARD,a,e,g,ALOOKUP]

/- HOL4: !s fs ll. inFS_fname (fs with numchars := ll) s = inFS_fname fs s -/
theorem inFS_fname_numchars : ∀ (s : mlstring) (fs : IO_fs) (ll : llist Nat),
    inFS_fname { fs with numchars := ll } s ↔ inFS_fname fs s := by
  intros; rfl

/- HOL4: ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs') ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_open_in_length (conf bytes : List word8) (fs : IO_fs) (bytes' : List word8) (fs' : IO_fs) :
    ffi_open_in conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes := by
  intro h
  unfold ffi_open_in at h
  by_cases a : 9 ≤ LENGTH bytes
  · have b : 0 < LENGTH bytes := by omega
    cases e : getNullTermStr conf with
    | none =>
      simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,OPTION_BIND,OPTION_CHOICE] at h
      rw [← h.1]; cases bytes <;> rfl
    | some n =>
      cases g : openFile (implode n) fs ReadMode 0 with
      | none =>
        simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,g,OPTION_BIND,OPTION_CHOICE] at h
        rw [← h.1]; cases bytes <;> rfl
      | some v =>
        rcases v with ⟨fd,s⟩
        simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,g,OPTION_BIND,OPTION_CHOICE] at h
        rw [← h.1]
        simp [LENGTH,n2w8,DROP] at *
        omega
  · by_cases b : 0 < LENGTH bytes <;>
      simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND,OPTION_CHOICE] at h
    rw [← h.1]; cases bytes <;> rfl

/- HOL4: ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs') ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_open_out_length (conf bytes : List word8) (fs : IO_fs) (bytes' : List word8) (fs' : IO_fs) :
    ffi_open_out conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes := by
  intro h
  unfold ffi_open_out at h
  by_cases a : 9 ≤ LENGTH bytes
  · have b : 0 < LENGTH bytes := by omega
    cases e : getNullTermStr conf with
    | none =>
      simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,OPTION_BIND,OPTION_CHOICE] at h
      rw [← h.1]; cases bytes <;> rfl
    | some n =>
      cases g : openFile_truncate (implode n) fs WriteMode with
      | none =>
        simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,g,OPTION_BIND,OPTION_CHOICE] at h
        rw [← h.1]; cases bytes <;> rfl
      | some v =>
        rcases v with ⟨fd,s⟩
        simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,e,g,OPTION_BIND,OPTION_CHOICE] at h
        rw [← h.1]
        simp [LENGTH,n2w8,DROP] at *
        omega
  · by_cases b : 0 < LENGTH bytes <;>
      simp [a,b,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND,OPTION_CHOICE] at h
    rw [← h.1]; cases bytes <;> rfl

/- HOL4: read fd fs k = SOME (l, fs') ==> LENGTH l <= k -/
theorem read_length (fd : Nat) (fs : IO_fs) (k : Nat) (l : List char) (fs' : IO_fs) :
    fsFFI.read fd fs k = some (l, fs') → LENGTH l ≤ k := by
  intro h
  unfold fsFFI.read at h
  generalize ALOOKUP fs.infds fd = v at h
  cases v with
  | none => contradiction
  | some v =>
    rcases v with ⟨i,m,p⟩
    cases e : ALOOKUP fs.inode_tbl i <;> cases j : LHD fs.numchars <;> by_cases g : m = ReadMode <;>
      simp [OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD,g,e,j] at h
    rw [← h.1]
    simp [LENGTH,TAKE,MIN]
    repeat' split
    all_goals omega

/- HOL4: ffi_read conf bytes fs = SOME (FFIreturn bytes' fs') ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_read_length (conf bytes : List word8) (fs : IO_fs) (bytes' : List word8) (fs' : IO_fs) :
    ffi_read conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes := by
  intro h
  rcases bytes with _|⟨a,bytes⟩
  · contradiction
  rcases bytes with _|⟨b,bytes⟩
  · contradiction
  rcases bytes with _|⟨c,bytes⟩
  · contradiction
  rcases bytes with _|⟨d,bytes⟩
  · contradiction
  by_cases g : LENGTH conf = 8
  · by_cases k : LENGTH bytes ≥ w22n [a,b]
    · cases e : fsFFI.read (w82n conf) fs (w22n [a,b]) with
      | none =>
        simp [ffi_read,g,k,e,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
        rw [← h.1]; rfl
      | some v =>
        rcases v with ⟨l,s⟩
        simp [ffi_read,g,k,e,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
        rw [← h.1]
        have t := read_length _ _ _ _ _ e
        simp [LENGTH,MAP,n2w2,DROP] at *
        omega
    · simp [ffi_read,g,k,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
      rw [← h.1]; rfl
  · simp [ffi_read,g,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
    rw [← h.1]; rfl

/- HOL4: ffi_write conf bytes fs = SOME (FFIreturn bytes' fs') ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_write_length (conf bytes : List word8) (fs : IO_fs) (bytes' : List word8) (fs' : IO_fs) :
    ffi_write conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes := by
  intro h
  rcases bytes with _|⟨a,bytes⟩
  · contradiction
  rcases bytes with _|⟨b,bytes⟩
  · contradiction
  rcases bytes with _|⟨c,bytes⟩
  · contradiction
  rcases bytes with _|⟨d,bytes⟩
  · contradiction
  by_cases g : LENGTH conf = 8
  · by_cases k : LENGTH bytes ≥ w22n [c,d]
    · cases e : fsFFI.write (w82n conf) (w22n [a,b]) (MAP (CHR ∘ w2n) (DROP (w22n [c,d]) bytes)) fs with
      | none =>
        simp [-List.map_drop,ffi_write,g,k,e,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
        rw [← h.1]; rfl
      | some v =>
        rcases v with ⟨l,s⟩
        simp [-List.map_drop,ffi_write,g,k,e,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
        rw [← h.1]
        rfl
    · simp [-List.map_drop,ffi_write,g,k,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
      rw [← h.1]; rfl
  · simp [-List.map_drop,ffi_write,g,OPTION_CHOICE,OPTION_IGNORE_BIND,OPTION_GUARD,OPTION_BIND] at h
    rw [← h.1]; rfl

/- HOL4: ffi_close conf bytes fs = SOME (FFIreturn bytes' fs') ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_close_length (conf bytes : List word8) (fs : IO_fs) (bytes' : List word8) (fs' : IO_fs) :
    ffi_close conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes := by
  intro h
  by_cases a : LENGTH bytes ≥ 1 <;> by_cases b : LENGTH conf = 8 <;>
    simp [ffi_close,a,b,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND] at h
  cases e : closeFD (w82n conf) fs with
  | none =>
    simp [e,OPTION_BIND,OPTION_CHOICE] at h
    rw [← h.1]; cases bytes <;> rfl
  | some v =>
    rcases v with ⟨u,s⟩
    simp [e,OPTION_BIND,OPTION_CHOICE] at h
    rw [← h.1]; cases bytes <;> rfl

/- HOL4: validFD fd (fastForwardFD fs fd) = validFD fd fs -/
theorem validFD_fastForwardFD (fd : Nat) (fs : IO_fs) :
    validFD fd (fastForwardFD fs fd) ↔ validFD fd fs := by
  rw [fastEq]
  split <;> simp [validFD,domUpd]

/- HOL4: validFileFD fd (fastForwardFD fs x).infds ⇔ validFileFD fd fs.infds -/
theorem validFileFD_fastForwardFD (fd : Nat) (fs : IO_fs) (x : Nat) :
    validFileFD fd (fastForwardFD fs x).infds ↔ validFileFD fd fs.infds := by
  rw [fastEq]
  split <;> simp [validUpd]

/- HOL4: (fastForwardFD fs fd).inode_tbl = fs.inode_tbl -/
theorem fastForwardFD_inode_tbl (fs : IO_fs) (fd : Nat) :
    (fastForwardFD fs fd).inode_tbl = fs.inode_tbl := by
  rw [fastEq]
  split <;> rfl

/- HOL4: !fs fd. (fastForwardFD fs fd).files = fs.files -/
theorem fastForwardFD_files : ∀ (fs : IO_fs) (fd : Nat),
    (fastForwardFD fs fd).files = fs.files := by
  intro fs fd
  rw [fastEq]
  split <;> rfl

/- HOL4: ADELKEY fd (fastForwardFD fs fd).infds = ADELKEY fd fs.infds -/
theorem ADELKEY_fastForwardFD_elim (fd : Nat) (fs : IO_fs) :
    ADELKEY fd (fastForwardFD fs fd).infds = ADELKEY fd fs.infds := by
  rw [fastEq]
  split <;> simp [updDel]

/- HOL4: fastForwardFD fs fd with infds updated_by ADELKEY fd =
   fs with infds updated_by ADELKEY fd -/
theorem fastForwardFD_ADELKEY_same (fs : IO_fs) (fd : Nat) :
    { fastForwardFD fs fd with infds := ADELKEY fd (fastForwardFD fs fd).infds } =
      { fs with infds := ADELKEY fd fs.infds } := by
  rw [fastEq]
  split <;> simp [updDel]

/- HOL4: (∀content pos. get_fd_content fs fd = SOME (content,pos) ⇒ LENGTH content ≤ pos) ⇒
   fastForwardFD fs fd = fs -/
theorem fastForwardFD_0 (fs : IO_fs) (fd : Nat) :
    (∀ content pos, get_fd_content fs fd = some (content, pos) → LENGTH content ≤ pos) →
    fastForwardFD fs fd = fs := by
  intro h
  rw [fastEq]
  split
  · rfl
  · rename_i c p e
    obtain ⟨i,m,g,_⟩ := Aux.M7PartB.content e
    rw [updFixed]
    intro x hx
    rw [g, Option.some.injEq] at hx
    subst x
    have b := h c p e
    simp [PAIR_MAP,I,MAX]
    omega

/- HOL4: fastForwardFD (fs with numchars := ns) fd = fastForwardFD fs fd with numchars := ns -/
theorem fastForwardFD_with_numchars (fs : IO_fs) (ns : llist Nat) (fd : Nat) :
    fastForwardFD { fs with numchars := ns } fd = { fastForwardFD fs fd with numchars := ns } := by
  rw [fastEq,fastEq]
  have e : get_fd_content {fs with numchars := ns} fd = get_fd_content fs fd := rfl
  rw [e]
  split <;> rfl

/- HOL4: (fastForwardFD fs fd).numchars = fs.numchars -/
theorem fastForwardFD_numchars (fs : IO_fs) (fd : Nat) :
    (fastForwardFD fs fd).numchars = fs.numchars := by
  rw [fastEq]
  split <;> rfl

/- HOL4: (fastForwardFD fs fd).maxFD = fs.maxFD -/
theorem fastForwardFD_maxFD (fs : IO_fs) (fd : Nat) :
    (fastForwardFD fs fd).maxFD = fs.maxFD := by
  rw [fastEq]
  split <;> rfl

/- HOL4: !fs fd. validFD fd fs /\ wfFS fs ==> wfFS (fastForwardFD fs fd) -/
theorem wfFS_fastForwardFD : ∀ (fs : IO_fs) (fd : Nat),
    validFD fd fs ∧ wfFS fs → wfFS (fastForwardFD fs fd) := by
  rintro fs fd ⟨_,h⟩
  rw [fastEq]
  split
  · exact h
  · exact (wfPos _ _ _).mpr h

/- HOL4: ∀fs fd1 fd2 k p c .
     ALOOKUP fs.infds fd1 = SOME(ino1,r,pos1) /\
     ALOOKUP fs.infds fd2 = SOME(ino2,r',pos2) /\
     ALOOKUP fs.inode_tbl ino1 = SOME content1 /\
     ALOOKUP fs.inode_tbl ino2 = SOME content2 /\
     ino1 ≠ ino2 ⇒
         fsupdate (fastForwardFD fs fd1) fd2 k p c =
         fastForwardFD (fsupdate fs fd2 k p c) fd1 -/
theorem fsupdate_fastForwardFD_comm (ino1 ino2 : inode) (r r' : mode) (pos1 pos2 : Nat)
    (content1 content2 : List char) :
    ∀ (fs : IO_fs) (fd1 fd2 k p : Nat) (c : List char),
      ALOOKUP fs.infds fd1 = some (ino1, r, pos1) ∧
      ALOOKUP fs.infds fd2 = some (ino2, r', pos2) ∧
      ALOOKUP fs.inode_tbl ino1 = some content1 ∧
      ALOOKUP fs.inode_tbl ino2 = some content2 ∧
      ino1 ≠ ino2 →
      fsupdate (fastForwardFD fs fd1) fd2 k p c = fastForwardFD (fsupdate fs fd2 k p c) fd1 := by
  rintro fs fd1 fd2 k p c ⟨a,b,d,e,ne⟩
  have g : fd1 ≠ fd2 := by
    rintro rfl; rw [a,Option.some.injEq] at b; exact ne (congrArg Prod.fst b)
  simp only [fastForwardFD,fsupdate,a,b,d,OPTION_BIND,misc.the,lookupUpd,if_neg g,
    if_neg (Ne.symm g),if_neg (Ne.symm ne)]
  rw [updComm fd1 fd2 _ _ _ g]

/- HOL4: ! fs fd content pos k. wfFS fs ==> MEM fd (MAP FST fs.infds) ==>
                            wfFS (fsupdate fs fd k pos content) -/
theorem wfFS_fsupdate : ∀ (fs : IO_fs) (fd : Nat) (content : List char) (pos k : Nat),
    wfFS fs → MEM fd (MAP Prod.fst fs.infds) → wfFS (fsupdate fs fd k pos content) := by
  intro fs fd c pos k h _
  have w := wfFS_LDROP fs k h
  unfold fsupdate
  split
  · exact h
  · have t := (wfPos _ fd (K pos)).mpr w
    simpa only [wfFS,domUpd,consistentFS,liveFS] using t

/- HOL4: get_fd_content fs fd = SOME(content, pos) ==>
    fsupdate fs fd 0 pos content = fs -/
theorem fsupdate_unchanged (fs : IO_fs) (fd : Nat) (content : List char) (pos : Nat) :
    get_fd_content fs fd = some (content, pos) → fsupdate fs fd 0 pos content = fs := by
  intro h
  obtain ⟨i,m,e,g⟩ := Aux.M7PartB.content h
  simp only [fsupdate,e,LDROP,THE]
  rw [updFixed i, updFixed fd]
  · intro x hx; rw [e,Option.some.injEq] at hx; subst x; rfl
  · intro x hx; rw [g,Option.some.injEq] at hx; subst x; rfl

/- HOL4: liveFS fs ==>
   fsupdate (fsupdate fs fd k1 pos1 c1) fd k2 pos2 c2 =
   fsupdate fs fd (k1+k2) pos2 c2 -/
theorem fsupdate_o (fs : IO_fs) (fd k1 pos1 : Nat) (c1 : List char) (k2 pos2 : Nat) (c2 : List char) :
    liveFS fs →
    fsupdate (fsupdate fs fd k1 pos1 c1) fd k2 pos2 c2 = fsupdate fs fd (k1 + k2) pos2 c2 := by
  intro h
  cases e : ALOOKUP fs.infds fd with
  | none => simp [fsupdate,e]
  | some v =>
    rcases v with ⟨i,m,p⟩
    simp [fsupdate,e,lookupUpd,OPTION_MAP,updComp,PAIR_MAP,I,K,dropAdd _ _ _ h.1]
    exact ⟨rfl,rfl⟩

/- HOL4: fsupdate (fsupdate fs fd 0 pos1 c1) fd 0 pos2 c2 =
   fsupdate fs fd 0 pos2 c2 -/
theorem fsupdate_o_0 (fs : IO_fs) (fd pos1 : Nat) (c1 : List char) (pos2 : Nat) (c2 : List char) :
    fsupdate (fsupdate fs fd 0 pos1 c1) fd 0 pos2 c2 = fsupdate fs fd 0 pos2 c2 := by
  cases e : ALOOKUP fs.infds fd with
  | none => simp [fsupdate,e]
  | some v =>
    rcases v with ⟨i,m,p⟩
    simp [fsupdate,e,lookupUpd,OPTION_MAP,updComp,PAIR_MAP,I,K,LDROP,THE]
    exact ⟨rfl,rfl⟩

/- HOL4: !fs fd1 fd2 k1 p1 c1 fnm1 pos1 k2 p2 c2 fnm2 pos2.
     ALOOKUP fs.infds fd1 = SOME(fnm1, pos1) /\
     ALOOKUP fs.infds fd2 = SOME(fnm2, pos2) /\
  fnm1 <> fnm2 /\ fd1 <> fd2 /\ ¬ LFINITE fs.numchars ==>
  fsupdate (fsupdate fs fd1 k1 p1 c1) fd2 k2 p2 c2 =
  fsupdate (fsupdate fs fd2 k2 p2 c2) fd1 k1 p1 c1 -/
theorem fsupdate_comm : ∀ (fs : IO_fs) (fd1 fd2 k1 p1 : Nat) (c1 : List char) (fnm1 : inode)
    (pos1 : mode × Nat) (k2 p2 : Nat) (c2 : List char) (fnm2 : inode) (pos2 : mode × Nat),
    ALOOKUP fs.infds fd1 = some (fnm1, pos1) ∧
    ALOOKUP fs.infds fd2 = some (fnm2, pos2) ∧
    fnm1 ≠ fnm2 ∧ fd1 ≠ fd2 ∧ ¬ LFINITE fs.numchars →
    fsupdate (fsupdate fs fd1 k1 p1 c1) fd2 k2 p2 c2 =
      fsupdate (fsupdate fs fd2 k2 p2 c2) fd1 k1 p1 c1 := by
  rintro fs fd1 fd2 k1 p1 c1 i o k2 p2 c2 j q ⟨e,g,ne,d,h⟩
  simp only [fsupdate,e,g,lookupUpd,if_neg d,if_neg (Ne.symm d),dropAdd _ _ _ h]
  rw [updComm i j _ _ _ ne, updComm fd1 fd2 _ _ _ d, Nat.add_comm k1]

/- HOL4: MAP FST (fsupdate fs fd k pos c).infds = MAP FST fs.infds -/
theorem fsupdate_MAP_FST_infds (fs : IO_fs) (fd k pos : Nat) (c : List char) :
    MAP Prod.fst (fsupdate fs fd k pos c).infds = MAP Prod.fst fs.infds := by
  intros
  unfold fsupdate
  split <;> simp [keysUpd]

/- HOL4: MAP FST (fsupdate fs fd k pos c).inode_tbl = MAP FST fs.inode_tbl -/
theorem fsupdate_MAP_FST_inode_tbl (fs : IO_fs) (fd k pos : Nat) (c : List char) :
    MAP Prod.fst (fsupdate fs fd k pos c).inode_tbl = MAP Prod.fst fs.inode_tbl := by
  intros
  unfold fsupdate
  split <;> simp [keysUpd]

/- HOL4: MAP FST (fsupdate fs fd k pos c).files = MAP FST fs.files -/
theorem fsupdate_MAP_FST_files (fs : IO_fs) (fd k pos : Nat) (c : List char) :
    MAP Prod.fst (fsupdate fs fd k pos c).files = MAP Prod.fst fs.files := by
  intros
  unfold fsupdate
  split <;> rfl

/- HOL4: validFD fd (fsupdate fs fd' x y z) ⇔ validFD fd fs -/
theorem validFD_fsupdate (fd : Nat) (fs : IO_fs) (fd' x y : Nat) (z : List char) :
    validFD fd (fsupdate fs fd' x y z) ↔ validFD fd fs := by
  intros
  unfold fsupdate
  split <;> simp [validFD,domUpd]

/- HOL4: validFileFD fd (fsupdate fs fd' x y z).infds ⇔ validFileFD fd fs.infds -/
theorem validFileFD_fsupdate (fd : Nat) (fs : IO_fs) (fd' x y : Nat) (z : List char) :
    validFileFD fd (fsupdate fs fd' x y z).infds ↔ validFileFD fd fs.infds := by
  intros
  unfold fsupdate
  split <;> simp [validUpd]

/- HOL4: !fs fd k p c ll. fsupdate fs fd k p c with numchars := ll =
                    fsupdate (fs with numchars := ll) fd 0 p c -/
theorem fsupdate_numchars : ∀ (fs : IO_fs) (fd k p : Nat) (c : List char) (ll : llist Nat),
    { fsupdate fs fd k p c with numchars := ll } =
      fsupdate { fs with numchars := ll } fd 0 p c := by
  intro fs fd k p c ll
  cases e : ALOOKUP fs.infds fd <;> simp [fsupdate,e,THE,LDROP]

/- HOL4: fd ≠ fd' ⇒
   fsupdate (fs with infds updated_by ADELKEY fd') fd k pos content =
   fsupdate fs fd k pos content with infds updated_by ADELKEY fd' -/
theorem fsupdate_ADELKEY (fd fd' : Nat) (fs : IO_fs) (k pos : Nat) (content : List char) :
    fd ≠ fd' →
    fsupdate { fs with infds := ADELKEY fd' fs.infds } fd k pos content =
      { fsupdate fs fd k pos content with
        infds := ADELKEY fd' (fsupdate fs fd k pos content).infds } := by
  intro ne
  simp only [fsupdate,lookupDel,if_neg (Ne.symm ne)]
  split
  · rfl
  · simp [updDelComm _ _ _ _ ne]

/- HOL4: IS_SOME (ALOOKUP fs.infds fd) ⇒
   fsupdate fs fd n pos content =
   fsupdate (fs with numchars := THE (LDROP n fs.numchars)) fd 0 pos content -/
theorem fsupdate_0_numchars (fs : IO_fs) (fd n pos : Nat) (content : List char) :
    IS_SOME (ALOOKUP fs.infds fd) →
    fsupdate fs fd n pos content =
      fsupdate { fs with numchars := THE (LDROP n fs.numchars) } fd 0 pos content := by
  intro h
  cases e : ALOOKUP fs.infds fd <;> simp [fsupdate,e,IS_SOME,THE,LDROP] at *

/- HOL4: !fs fd k pos content.
   (fsupdate fs fd k pos content).maxFD = fs.maxFD -/
theorem fsupdate_maxFD : ∀ (fs : IO_fs) (fd k pos : Nat) (content : List char),
    (fsupdate fs fd k pos content).maxFD = fs.maxFD := by
  intros
  unfold fsupdate
  split <;> rfl

/- HOL4: !fs fd. get_fd_content fs fd =
              get_fd_content (fs with numchars := ll) fd -/
theorem get_fd_content_numchars (ll : llist Nat) : ∀ (fs : IO_fs) (fd : Nat),
    get_fd_content fs fd = get_fd_content { fs with numchars := ll } fd := by
  intros; rfl

/- HOL4: get_fd_content fs fd = SOME(c,p) ⇒ validFD fd fs -/
theorem get_fd_content_validFD (fs : IO_fs) (fd : Nat) (c : List char) (p : Nat) :
    get_fd_content fs fd = some (c, p) → validFD fd fs := by
  intro h
  obtain ⟨i,m,e,_⟩ := Aux.M7PartB.content h
  exact ALOOKUP_validFD _ _ _ _ _ e

/- HOL4: !fs fd x i c u. get_fd_content fs fd = SOME u ⇒
  get_fd_content (fsupdate fs fd x i c) fd = SOME(c,i) -/
theorem get_fd_content_fsupdate :
    ∀ (fs : IO_fs) (fd x i : Nat) (c : List char) (u : List char × Nat),
      get_fd_content fs fd = some u → get_fd_content (fsupdate fs fd x i c) fd = some (c, i) := by
  rintro fs fd x p c ⟨d,q⟩ h
  obtain ⟨i,m,e,g⟩ := Aux.M7PartB.content h
  simp [fsupdate,e,get_fd_content,lookupUpd,OPTION_MAP,OPTION_BIND,PAIR_MAP,I,K,g]

/- HOL4: !fs fd u fnm pos fd' fnm' pos' x i c.
   get_fd_content fs fd = SOME u ⇒
   ALOOKUP fs.infds fd = SOME (fnm,pos) ⇒
   ALOOKUP fs.infds fd' = SOME (fnm',pos') ⇒ fnm ≠ fnm' ⇒
  get_fd_content (fsupdate fs fd' x i c) fd = SOME u -/
theorem get_fd_content_fsupdate_unchanged :
    ∀ (fs : IO_fs) (fd : Nat) (u : List char × Nat) (fnm : inode) (pos : mode × Nat)
      (fd' : Nat) (fnm' : inode) (pos' : mode × Nat) (x i : Nat) (c : List char),
      get_fd_content fs fd = some u →
      ALOOKUP fs.infds fd = some (fnm, pos) →
      ALOOKUP fs.infds fd' = some (fnm', pos') → fnm ≠ fnm' →
      get_fd_content (fsupdate fs fd' x i c) fd = some u := by
  intro fs fd u i p fd' j q x k c h e g ne
  have d : fd' ≠ fd := by
    rintro rfl
    rw [e,Option.some.injEq] at g
    exact ne (congrArg Prod.fst g)
  simpa [fsupdate,g,get_fd_content,lookupUpd,d,e,OPTION_BIND,Ne.symm ne] using h

/- HOL4: !fs fd c pos n.
   get_fd_content (bumpFD fd fs n) fd =
   OPTION_MAP (I ## (+) n) (get_fd_content fs fd) -/
theorem get_fd_content_bumpFD {α β : Type} :
    ∀ (fs : IO_fs) (fd : Nat) (_c : α) (_pos : β) (n : Nat),
      get_fd_content (bumpFD fd fs n) fd =
        OPTION_MAP (PAIR_MAP I (fun m => n + m)) (get_fd_content fs fd) := by
  intro fs fd _ _ n
  cases e : ALOOKUP fs.infds fd with
  | none => simp [bumpFD,get_fd_content,lookupUpd,e,OPTION_MAP,OPTION_BIND]
  | some v =>
    rcases v with ⟨i,m,p⟩
    cases g : ALOOKUP fs.inode_tbl i <;>
      simp [bumpFD,get_fd_content,lookupUpd,e,g,OPTION_MAP,OPTION_BIND,PAIR_MAP,I]

/- HOL4: liveFS fs ⇒ liveFS (openFileFS s fs md n) -/
theorem liveFS_openFileFS (fs : IO_fs) (s : mlstring) (md : mode) (n : Nat) :
    liveFS fs → liveFS (openFileFS s fs md n) := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: liveFS fs ⇒ liveFS (fsupdate fs fd n k c) -/
theorem liveFS_fsupdate (fs : IO_fs) (fd n k : Nat) (c : List char) :
    liveFS fs → liveFS (fsupdate fs fd n k c) := by
  intro h
  obtain ⟨t,e,g⟩ := liveDrop n h
  unfold fsupdate
  split
  · exact h
  · simpa [liveFS,e,THE] using g

/- HOL4: liveFS fs ⇒ liveFS (bumpFD fd fs k) -/
theorem liveFS_bumpFD (fs : IO_fs) (fd k : Nat) : liveFS fs → liveFS (bumpFD fd fs k) := by
  intro h
  obtain ⟨t,e,g⟩ := liveTail h
  simpa [liveFS,bumpFD,e,THE] using g

/- HOL4: !s fs k ll fd fs'. openFile s (fs with numchars := ll) md k =
      case openFile s fs md k of
        SOME (fd, fs') => SOME (fd, fs' with numchars := ll)
      | NONE => NONE -/
theorem openFile_fupd_numchars {α β : Type} (md : mode) :
    ∀ (s : mlstring) (fs : IO_fs) (k : Nat) (ll : llist Nat) (_fd : α) (_fs' : β),
      openFile s { fs with numchars := ll } md k =
        match openFile s fs md k with
        | some (fd, fs') => some (fd, { fs' with numchars := ll })
        | none => none := by
  intros
  simp only [openEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !s fs k. (openFileFS s fs md k).numchars = fs.numchars -/
theorem openFileFS_numchars (md : mode) : ∀ (s : mlstring) (fs : IO_fs) (k : Nat),
    (openFileFS s fs md k).numchars = fs.numchars := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !s fs k md. (openFileFS s fs md k).inode_tbl = fs.inode_tbl -/
theorem openFileFS_inode_tbl : ∀ (s : mlstring) (fs : IO_fs) (k : Nat) (md : mode),
    (openFileFS s fs md k).inode_tbl = fs.inode_tbl := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !s fs k md. (openFileFS s fs md k).files = fs.files -/
theorem openFileFS_files : ∀ (s : mlstring) (fs : IO_fs) (k : Nat) (md : mode),
    (openFileFS s fs md k).files = fs.files := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !f fs k md. CARD (FDOM (alist_to_fmap fs.infds)) <= fs.maxFD /\ wfFS fs ==>
                   wfFS (openFileFS f fs md k) -/
theorem wfFS_openFileFS : ∀ (f : mlstring) (fs : IO_fs) (k : Nat) (md : mode),
    CARD (FDOM (alist_to_fmap fs.infds)) ≤ fs.maxFD ∧ wfFS fs →
    wfFS (openFileFS f fs md k) := by
  rintro f fs k md ⟨_,h⟩
  exact wfFS_openFile _ _ _ _ h

/- HOL4: liveFS (fs with inode_tbl updated_by AFUPDKEY k v) ⇔ liveFS fs -/
theorem liveFS_AFUPDKEY (fs : IO_fs) (k : inode) (v : List char → List char) :
    liveFS { fs with inode_tbl := AFUPDKEY k v fs.inode_tbl } ↔ liveFS fs := by
  intros; rfl

/- HOL4: (openFileFS f fs md pos).maxFD = fs.maxFD -/
theorem openFileFS_maxFD (f : mlstring) (fs : IO_fs) (md : mode) (pos : Nat) :
    (openFileFS f fs md pos).maxFD = fs.maxFD := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !s fs k ll. openFileFS s (fs with numchars := ll) md k =
              (openFileFS s fs md k with numchars := ll) -/
theorem openFileFS_fupd_numchars (md : mode) :
    ∀ (s : mlstring) (fs : IO_fs) (k : Nat) (ll : llist Nat),
      openFileFS s { fs with numchars := ll } md k =
        { openFileFS s fs md k with numchars := ll } := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split

/- HOL4: !fs f off md. consistentFS fs ∧ inFS_fname fs f ∧ nextFD fs ≤ fs.maxFD
   ⇒ IS_SOME (get_fd_content (openFileFS f fs md off) (nextFD fs)) -/
theorem IS_SOME_get_fd_content_openFileFS_nextFD :
    ∀ (fs : IO_fs) (f : mlstring) (off : Nat) (md : mode),
      consistentFS fs ∧ inFS_fname fs f ∧ nextFD fs ≤ fs.maxFD →
      IS_SOME (get_fd_content (openFileFS f fs md off) (nextFD fs)) := by
  rintro fs f p m ⟨h,hf,b⟩
  obtain ⟨i,c,e,g⟩ := inFS_fname_ALOOKUP_EXISTS fs f ⟨h,hf⟩
  have a := ALOOKUP_inFS_fname_openFileFS_nextFD fs f i p m ⟨h,hf,b,e⟩
  simp [get_fd_content,a,openFileFS_inode_tbl,g,OPTION_BIND,IS_SOME]

/- HOL4: nextFD fs <= fs.maxFD ⇒
   ADELKEY (nextFD fs) (openFileFS f fs md off).infds = fs.infds -/
theorem ADELKEY_nextFD_openFileFS (fs : IO_fs) (f : mlstring) (md : mode) (off : Nat) :
    nextFD fs ≤ fs.maxFD →
    ADELKEY (nextFD fs) (openFileFS f fs md off).infds = fs.infds := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split
  all_goals
    have d := delMissing _ _ (NOT_MEM_nextFD fs)
    unfold ADELKEY at *
    simp [FILTER,d]

/- HOL4: nextFD fs ≤ fs.maxFD ⇒
   openFileFS f fs md off with infds updated_by ADELKEY (nextFD fs) = fs -/
theorem openFileFS_ADELKEY_nextFD (fs : IO_fs) (f : mlstring) (md : mode) (off : Nat) :
    nextFD fs ≤ fs.maxFD →
    { openFileFS f fs md off with
      infds := ADELKEY (nextFD fs) (openFileFS f fs md off).infds } = fs := by
  intros
  simp only [openFSEq,nextFD_numchars]
  repeat' first | rfl | assumption | split
  all_goals
    have d := delMissing _ _ (NOT_MEM_nextFD fs)
    unfold ADELKEY at *
    simp [FILTER,d]

/- HOL4: (forwardFD fs fd n).files = fs.files ∧
   (forwardFD fs fd n).inode_tbl = fs.inode_tbl ∧
   (forwardFD fs fd n).numchars = fs.numchars ∧
   (forwardFD fs fd n).maxFD = fs.maxFD -/
theorem forwardFD_const (fs : IO_fs) (fd n : Nat) :
    (forwardFD fs fd n).files = fs.files ∧
    (forwardFD fs fd n).inode_tbl = fs.inode_tbl ∧
    (forwardFD fs fd n).numchars = fs.numchars ∧
    (forwardFD fs fd n).maxFD = fs.maxFD := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/- HOL4: forwardFD (forwardFD fs fd n) fd m = forwardFD fs fd (n+m) -/
theorem forwardFD_o (fs : IO_fs) (fd n m : Nat) :
    forwardFD (forwardFD fs fd n) fd m = forwardFD fs fd (n + m) := by
  simp [forwardFD, updComp, PAIR_MAP, I, Nat.add_left_comm, Nat.add_assoc]
  rfl

/- HOL4: forwardFD fs fd 0 = fs -/
theorem forwardFD_0 (fs : IO_fs) (fd : Nat) : forwardFD fs fd 0 = fs := by
  unfold forwardFD
  rw [updFixed _ _ _ (by rintro ⟨i,m,p⟩ _; simp [PAIR_MAP,I])]

/- HOL4: forwardFD (fs with numchars := ll) fd n = forwardFD fs fd n with numchars := ll -/
theorem forwardFD_numchars (fs : IO_fs) (ll : llist Nat) (fd n : Nat) :
    forwardFD { fs with numchars := ll } fd n = { forwardFD fs fd n with numchars := ll } := by
  intros; rfl

/- HOL4: liveFS (forwardFD fs fd n) = liveFS fs -/
theorem liveFS_forwardFD (fs : IO_fs) (fd n : Nat) :
    liveFS (forwardFD fs fd n) ↔ liveFS fs := by
  intros; rfl

/- HOL4: MAP FST (forwardFD fs fd n).infds = MAP FST fs.infds -/
theorem MAP_FST_forwardFD_infds (fs : IO_fs) (fd n : Nat) :
    MAP Prod.fst (forwardFD fs fd n).infds = MAP Prod.fst fs.infds := by
  exact keysUpd _ _ _

/- HOL4: validFD fd (forwardFD fs fd n)= validFD fd fs -/
theorem validFD_forwardFD (fd : Nat) (fs : IO_fs) (n : Nat) :
    validFD fd (forwardFD fs fd n) ↔ validFD fd fs := by
  simp [validFD,forwardFD,domUpd]

/- HOL4: wfFS (forwardFD fs fd n) = wfFS fs -/
theorem wfFS_forwardFD (fs : IO_fs) (fd n : Nat) :
    wfFS (forwardFD fs fd n) ↔ wfFS fs := by
  exact wfPos _ _ _

/- HOL4: !fs fd c pos n.
    get_fd_content (forwardFD fs fd n) fd =
    OPTION_MAP (I ## (+) n) (get_fd_content fs fd) -/
theorem get_fd_content_forwardFD {α β : Type} :
    ∀ (fs : IO_fs) (fd : Nat) (_c : α) (_pos : β) (n : Nat),
      get_fd_content (forwardFD fs fd n) fd =
        OPTION_MAP (PAIR_MAP I (fun m => n + m)) (get_fd_content fs fd) := by
  intro fs fd c p n
  exact get_fd_content_bumpFD fs fd c p n

/- HOL4: bumpFD fd fs n = forwardFD fs fd n with numchars := THE (LTL fs.numchars) -/
theorem bumpFD_forwardFD (fd : Nat) (fs : IO_fs) (n : Nat) :
    bumpFD fd fs n = { forwardFD fs fd n with numchars := THE (LTL fs.numchars) } := by
  intros; rfl

/- HOL4: get_fd_content fs fd = SOME (content,pos) ∧ pos + n ≤ LENGTH content ⇒
   fastForwardFD (forwardFD fs fd n) fd = fastForwardFD fs fd -/
theorem fastForwardFD_forwardFD (fs : IO_fs) (fd : Nat) (content : List char) (pos n : Nat) :
    get_fd_content fs fd = some (content, pos) ∧ pos + n ≤ LENGTH content →
    fastForwardFD (forwardFD fs fd n) fd = fastForwardFD fs fd := by
  rintro ⟨e,b⟩
  obtain ⟨i,m,g,t⟩ := Aux.M7PartB.content e
  rw [fastEq,fastEq,get_fd_content_forwardFD _ _ () (),e]
  simp only [OPTION_MAP, forwardFD, PAIR_MAP,I,updComp]
  have a : MAX (LENGTH content) (n + pos) = MAX (LENGTH content) pos := by
    unfold MAX; split <;> split <;> omega
  have t1 : AFUPDKEY fd (fun x : inode × mode × Nat => (x.1,x.2.1,MAX (LENGTH content) (n+x.2.2))) fs.infds =
      AFUPDKEY fd (PAIR_MAP I (PAIR_MAP I (MAX (LENGTH content)))) fs.infds := by
    generalize fs.infds = l at g ⊢
    clear e
    induction l with
    | nil => contradiction
    | cons v l ih =>
      rcases v with ⟨q,y⟩
      by_cases d : q = fd
      · subst q; simp [ALOOKUP] at g; subst y; simp [AFUPDKEY,PAIR_MAP,I,a]
      · simp [ALOOKUP,d] at g
        simp [AFUPDKEY,Ne.symm d,ih g]
  rw [t1]

/- HOL4: forwardFD fs fd n with infds updated_by ADELKEY fd = fs with infds updated_by ADELKEY fd -/
theorem forwardFD_ADELKEY_same (fs : IO_fs) (fd n : Nat) :
    { forwardFD fs fd n with infds := ADELKEY fd (forwardFD fs fd n).infds } =
      { fs with infds := ADELKEY fd fs.infds } := by
  simp [forwardFD,updDel]

/- HOL4: linesFD fs fd = [] ⇔ lineFD fs fd = NONE -/
theorem linesFD_nil_lineFD_NONE (fs : IO_fs) (fd : Nat) :
    linesFD fs fd = [] ↔ lineFD fs fd = none := by
  cases e : get_fd_content fs fd with
  | none => simp [linesFD,lineFD,e,OPTION_BIND]
  | some v =>
    rcases v with ⟨c,p⟩
    by_cases g : p < LENGTH c <;>
      simp [linesFD,lineFD,e,OPTION_BIND,OPTION_GUARD,OPTION_IGNORE_BIND,g,MAP,
        misc.splitlines_eq_nil,DROP,List.drop_eq_nil_iff] <;> simp [LENGTH] at * <;> omega

/- HOL4: !s. concat (lines_of s) = s ∨
        concat (lines_of s) = s ^ toString #"\n" -/
theorem concat_lines_of : ∀ s : mlstring,
    mlstring.concat (lines_of s) = s ∨
    mlstring.concat (lines_of s) = mlstring.strcat s (chr_to_str (chr '\n')) := by
  intro s
  have e : lit "\n" = [chr '\n'] := rfl
  have h := splitConcat (explode s)
  rw [← explode_11 (mlstring.concat _) s,← explode_11 (mlstring.concat _) (mlstring.strcat _ _)]
  simpa [lines_of,concat_thm,explode_implode,explode_strcat,explode_toString,MAP,
    Function.comp_def,Aux.FLAT_eq,e] using h

/- HOL4: concat (all_lines_file fs fname) = implode (THE (ALOOKUP fs.inode_tbl (File (THE (ALOOKUP fs.files fname))))) ∨
   concat (all_lines_file fs fname) = implode (THE (ALOOKUP fs.inode_tbl (File (THE (ALOOKUP fs.files fname))))) ^ toString #"\n" -/
theorem concat_all_lines_file (fs : IO_fs) (fname : mlstring) :
    mlstring.concat (all_lines_file fs fname) =
      implode (THE (ALOOKUP fs.inode_tbl (File (THE (ALOOKUP fs.files fname))))) ∨
    mlstring.concat (all_lines_file fs fname) =
      mlstring.strcat (implode (THE (ALOOKUP fs.inode_tbl (File (THE (ALOOKUP fs.files fname))))))
        (chr_to_str (chr '\n')) := by
  exact concat_lines_of _

/- HOL4: all_lines_file (fs with numchars := ns) = all_lines_file fs -/
theorem all_lines_file_with_numchars (fs : IO_fs) (ns : llist Nat) :
    all_lines_file { fs with numchars := ns } = all_lines_file fs := by
  intros; rfl

/- HOL4: file_content fs f = SOME c ⇒
  all_lines_file fs f = lines_of (strlit c) -/
theorem all_lines_file_lines_of (fs : IO_fs) (f : mlstring) (c : List char) :
    file_content fs f = some c → all_lines_file fs f = lines_of (strlit c) := by
  unfold file_content
  split
  · intro h; contradiction
  · rename_i i e
    intro h
    simp [all_lines_file,all_lines_inode,e,THE,h,strlit]

/- HOL4: consistentFS fs ∧ inFS_fname fs f ∧ nextFD fs ≤ fs.maxFD ⇒
   linesFD (openFileFS f fs md 0) (nextFD fs) = MAP explode (all_lines_file fs f) -/
theorem linesFD_openFileFS_nextFD (fs : IO_fs) (f : mlstring) (md : mode) :
    consistentFS fs ∧ inFS_fname fs f ∧ nextFD fs ≤ fs.maxFD →
    linesFD (openFileFS f fs md 0) (nextFD fs) = MAP explode (all_lines_file fs f) := by
  rintro ⟨h,hf,b⟩
  obtain ⟨i,c,e,g⟩ := inFS_fname_ALOOKUP_EXISTS fs f ⟨h,hf⟩
  have a := ALOOKUP_inFS_fname_openFileFS_nextFD fs f i 0 md ⟨h,hf,b,e⟩
  simp [linesFD,get_fd_content,a,openFileFS_inode_tbl,g,OPTION_BIND,all_lines_file,
    all_lines_inode,e,THE,lines_of,explode_implode,DROP,MAP,Function.comp_def,explode_strcat]

/- HOL4: fastForwardFD (lineForwardFD fs fd) fd = fastForwardFD fs fd -/
theorem fastForwardFD_lineForwardFD (fs : IO_fs) (fd : Nat) :
    fastForwardFD (lineForwardFD fs fd) fd = fastForwardFD fs fd := by
  unfold lineForwardFD
  split
  · rfl
  · rename_i c p e
    split
    · rename_i g
      apply fastForwardFD_forwardFD _ _ c p
      have a := splitLength (DROP p c)
      simp only [LENGTH,DROP,List.length_drop] at a g ⊢
      exact ⟨e,by omega⟩
    · rfl

/- HOL4: IS_SOME (get_fd_content (lineForwardFD fs fd) fd) =
   IS_SOME (get_fd_content fs fd) -/
theorem IS_SOME_get_fd_content_lineForwardFD (fs : IO_fs) (fd : Nat) :
    IS_SOME (get_fd_content (lineForwardFD fs fd) fd) ↔ IS_SOME (get_fd_content fs fd) := by
  unfold lineForwardFD
  cases h : get_fd_content fs fd with
  | none => simp [h]
  | some v =>
    rcases v with ⟨c,p⟩
    by_cases g : p < LENGTH c <;>
      simp [g,get_fd_content_forwardFD fs fd () (),h,OPTION_MAP,IS_SOME]

/- HOL4: lineFD fs fd = NONE ⇒
   lineForwardFD fs fd = fastForwardFD fs fd -/
theorem lineFD_NONE_lineForwardFD_fastForwardFD (fs : IO_fs) (fd : Nat) :
    lineFD fs fd = none → lineForwardFD fs fd = fastForwardFD fs fd := by
  intro h
  cases e : get_fd_content fs fd with
  | none => simp [lineForwardFD,fastEq,e]
  | some v =>
    rcases v with ⟨c,p⟩
    by_cases g : p < LENGTH c
    · simp [lineFD,e,g,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD] at h
    · rw [fastForwardFD_0]
      · simp [lineForwardFD,e,g]
      · intro d q t
        rw [e,Option.some.injEq,Prod.mk.injEq] at t
        rw [← t.1,← t.2]
        exact Nat.le_of_not_gt g

/- HOL4: linesFD fs fd = ln::ls ⇒
   lineFD fs fd = SOME ln ∧
   linesFD (lineForwardFD fs fd) fd = ls -/
theorem linesFD_cons_imp (fs : IO_fs) (fd : Nat) (ln : List char) (ls : List (List char)) :
    linesFD fs fd = ln :: ls →
    lineFD fs fd = some ln ∧ linesFD (lineForwardFD fs fd) fd = ls := by
  intro h
  cases e : get_fd_content fs fd with
  | none => simp [linesFD,e] at h
  | some v =>
    rcases v with ⟨c,p⟩
    have g : lineFD fs fd ≠ none := fun q => by
      have a := (linesFD_nil_lineFD_NONE fs fd).mpr q
      rw [a] at h; contradiction
    have b : p < LENGTH c := by
      apply Classical.byContradiction
      intro k
      exact g (by simp [lineFD,e,k,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD])
    simp only [lineForwardFD,e,if_pos b]
    simp only [linesFD,e,MAP] at h
    cases a : misc.splitlines (DROP p c) with
    | nil => simp [a] at h
    | cons x y =>
      simp only [a,List.map_cons,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      constructor
      · simp [lineFD,e,b,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,
          misc.splitlines_CONS_FST_SPLITP _ _ _ a]
      · have d := splitDrop (DROP p c)
        rw [a] at d
        simp only [linesFD,get_fd_content_forwardFD fs fd () (),e,OPTION_MAP,PAIR_MAP,I]
        unfold DROP at d ⊢
        rw [Nat.add_comm _ p, ← List.drop_drop]
        rw [d]
        rfl

/- HOL4: linesFD (lineForwardFD fs fd) fd' =
   if fd = fd' then
     DROP 1 (linesFD fs fd)
   else linesFD fs fd' -/
theorem linesFD_lineForwardFD (fs : IO_fs) (fd fd' : Nat) :
    linesFD (lineForwardFD fs fd) fd' =
      if fd = fd' then DROP 1 (linesFD fs fd) else linesFD fs fd' := by
  by_cases b : fd = fd'
  · subst fd'
    rw [if_pos rfl]
    cases a : linesFD fs fd with
    | cons x t => exact (linesFD_cons_imp _ _ _ _ a).2
    | nil =>
      have g := (linesFD_nil_lineFD_NONE fs fd).mp a
      unfold lineForwardFD
      split
      · exact a
      · rename_i c p e
        split
        · rename_i h; simp [lineFD,e,h,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD] at g
        · exact a
  · rw [if_neg b]
    unfold lineForwardFD
    split
    · rfl
    · split
      · simp [linesFD,get_fd_content,forwardFD,lookupUpd,b]
      · rfl

/- HOL4: ∀fs fd. ∃n. lineForwardFD fs fd = forwardFD fs fd n -/
theorem lineForwardFD_forwardFD : ∀ (fs : IO_fs) (fd : Nat),
    ∃ n, lineForwardFD fs fd = forwardFD fs fd n := by
  intro fs fd
  unfold lineForwardFD
  split
  · exact ⟨0,(forwardFD_0 _ _).symm⟩
  · split
    · exact ⟨_,rfl⟩
    · exact ⟨0,(forwardFD_0 _ _).symm⟩

/- HOL4: ∀fs fd. get_fd_content fs fd = SOME (x,pos) ⇒
     lineForwardFD fs fd = forwardFD fs fd (LENGTH(FST(SPLITP((=)#"\n")(DROP pos x))) +
                                            if NULL(SND(SPLITP((=)#"\n")(DROP pos x))) then 0 else 1) -/
theorem get_fd_content_lineForwardFD_forwardFD (x : List char) (pos : Nat) :
    ∀ (fs : IO_fs) (fd : Nat), get_fd_content fs fd = some (x, pos) →
      lineForwardFD fs fd =
        forwardFD fs fd (LENGTH (SPLITP (fun c => chr '\n' = c) (DROP pos x)).1 +
          if NULL (SPLITP (fun c => chr '\n' = c) (DROP pos x)).2 then 0 else 1) := by
  intro fs fd h
  simp only [lineForwardFD,h]
  split
  · rfl
  · rename_i g
    have e : DROP pos x = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt g)
    simp [e,SPLITP,LENGTH,NULL,forwardFD_0]

/- HOL4: ! fs fd k pos c.
   ((fd = 1 \/ fd = 2) ==> LENGTH c = pos) /\
   (*
   (fd >= 3 ==> (FST(THE (ALOOKUP fs.infds fd)) <> UStream «stdout» /\
                 FST(THE (ALOOKUP fs.infds fd)) <> UStream «stderr»)) /\
   *)
    STD_streams fs ==>
    STD_streams (fsupdate fs fd k pos c) -/
theorem STD_streams_fsupdate : ∀ (fs : IO_fs) (fd k pos : Nat) (c : List char),
    ((fd = 1 ∨ fd = 2) → LENGTH c = pos) ∧ STD_streams fs →
    STD_streams (fsupdate fs fd k pos c) := by
  rintro fs k n pos c ⟨len,h⟩
  cases a : ALOOKUP fs.infds k with
  | none => simpa [fsupdate,a] using h
  | some z =>
    rcases z with ⟨i,m,p⟩
    obtain ⟨q,o,e,b,d,u,v,w⟩ := h
    obtain ⟨x,g⟩ := streamWrite fs k pos c i m p _ 1 o a b v (fun t => len (.inl t))
    obtain ⟨y,j⟩ := streamWrite fs k pos c i m p _ 2 e a d w (fun t => len (.inr t))
    simp only [fsupdate,a]
    refine ⟨if k = 0 then pos else q,_,_,x,y,streamPos fs k (K pos) _ _ _ _ u,?_,?_⟩
    · rw [g]; exact streamPos fs k (K pos) _ _ _ _ v
    · rw [j]; exact streamPos fs k (K pos) _ _ _ _ w

/- HOL4: !fs s k. STD_streams fs ==> STD_streams (openFileFS s fs md k) -/
theorem STD_streams_openFileFS (md : mode) : ∀ (fs : IO_fs) (s : mlstring) (k : Nat),
    STD_streams fs → STD_streams (openFileFS s fs md k) := by
  intro fs s k h
  rw [openFSEq]
  split
  · split
    · exact h
    · split
      · exact h
      · obtain ⟨q,o,e,b,d,u,v,w⟩ := h
        refine ⟨q,o,e,b,d,?_,?_,?_⟩ <;> intro fd r p <;>
          simp only [ALOOKUP] <;> split
        · rename_i a
          rw [← a]
          have j := (Aux.ALOOKUP_none_iff _ _).mpr (NOT_MEM_nextFD fs)
          rw [← u,j]; simp
        · exact u _ _ _
        · rename_i a
          rw [← a,← v,(Aux.ALOOKUP_none_iff _ _).mpr (NOT_MEM_nextFD fs)]
          simp
        · exact v _ _ _
        · rename_i a
          rw [← a,← w,(Aux.ALOOKUP_none_iff _ _).mpr (NOT_MEM_nextFD fs)]
          simp
        · exact w _ _ _
  · exact h

/- HOL4: !fs ll. STD_streams fs = STD_streams (fs with numchars := ll) -/
theorem STD_streams_numchars : ∀ (fs : IO_fs) (ll : llist Nat),
    STD_streams fs ↔ STD_streams { fs with numchars := ll } := by
  intros; rfl

/- HOL4: UStream «stdin» ≠ UStream «stdout» ∧
   UStream «stdin» ≠ UStream «stderr» ∧
   UStream «stdout» ≠ UStream «stderr» -/
theorem «lemma» :
    UStream (mlit "stdin") ≠ UStream (mlit "stdout") ∧
    UStream (mlit "stdin") ≠ UStream (mlit "stderr") ∧
    UStream (mlit "stdout") ≠ UStream (mlit "stderr") := by
  have aux (a b : String) (h : lit a ≠ lit b) : UStream (mlit a) ≠ UStream (mlit b) := by
    intro e
    injection e with g
    have k := congrArg explode g
    simp [mlit,explode_implode] at k
    exact h k
  exact ⟨aux _ _ (by decide),aux _ _ (by decide),aux _ _ (by decide)⟩

/- HOL4: fd ≠ 1 ∧ fd ≠ 2 ⇒
   (STD_streams (forwardFD fs fd n) = STD_streams fs) -/
theorem STD_streams_forwardFD (fd : Nat) (fs : IO_fs) (n : Nat) :
    fd ≠ 1 ∧ fd ≠ 2 → (STD_streams (forwardFD fs fd n) ↔ STD_streams fs) := by
  exact streamIff fs fd _

/- HOL4: fd ≠ 1 ∧ fd ≠ 2 ⇒
   (STD_streams (bumpFD fd fs n) = STD_streams fs) -/
theorem STD_streams_bumpFD (fd : Nat) (fs : IO_fs) (n : Nat) :
    fd ≠ 1 ∧ fd ≠ 2 → (STD_streams (bumpFD fd fs n) ↔ STD_streams fs) := by
  exact STD_streams_forwardFD fd fs n

/- HOL4: STD_streams fs ⇒ 3 ≤ nextFD fs -/
theorem STD_streams_nextFD (fs : IO_fs) : STD_streams fs → 3 ≤ nextFD fs := by
  rintro ⟨i,o,e,_,_,a,b,c⟩
  have d := validFD_nextFD fs
  apply Classical.byContradiction
  intro h
  have v : nextFD fs = 0 ∨ nextFD fs = 1 ∨ nextFD fs = 2 := by omega
  rcases v with v|v|v <;> rw [v] at d
  · exact d (ALOOKUP_validFD _ _ _ _ _ ((a _ _ _).mpr ⟨rfl,rfl,rfl⟩))
  · exact d (ALOOKUP_validFD _ _ _ _ _ ((b _ _ _).mpr ⟨rfl,rfl,rfl⟩))
  · exact d (ALOOKUP_validFD _ _ _ _ _ ((c _ _ _).mpr ⟨rfl,rfl,rfl⟩))

/- HOL4: fd ≠ 1 ∧ fd ≠ 2 ⇒
   (STD_streams (lineForwardFD fs fd) ⇔ STD_streams fs) -/
theorem STD_streams_lineForwardFD (fd : Nat) (fs : IO_fs) :
    fd ≠ 1 ∧ fd ≠ 2 → (STD_streams (lineForwardFD fs fd) ↔ STD_streams fs) := by
  obtain ⟨n,e⟩ := lineForwardFD_forwardFD fs fd
  rw [e]
  exact STD_streams_forwardFD fd fs n

/- HOL4: fd ≠ 1 ∧ fd ≠ 2 ⇒
   (STD_streams (fastForwardFD fs fd) ⇔ STD_streams fs) -/
theorem STD_streams_fastForwardFD (fd : Nat) (fs : IO_fs) :
    fd ≠ 1 ∧ fd ≠ 2 → (STD_streams (fastForwardFD fs fd) ↔ STD_streams fs) := by
  intro h
  rw [fastEq]
  split
  · rfl
  · exact streamIff fs fd _ h

/- HOL4: STD_streams fs ⇒
  ∃content pos. get_fd_content fs 1 = SOME (content, pos) -/
theorem get_fd_content_stdout (fs : IO_fs) :
    STD_streams fs → ∃ content pos, get_fd_content fs 1 = some (content, pos) := by
  rintro ⟨i,o,e,f,g,_,b,c⟩
  have h := (b 1 WriteMode (LENGTH o)).mpr ⟨rfl,rfl,rfl⟩
  simp [get_fd_content,h,f,OPTION_BIND]

/- HOL4: STD_streams fs ⇒
  ∃content pos. get_fd_content fs 2 = SOME (content, pos) -/
theorem get_fd_content_stderr (fs : IO_fs) :
    STD_streams fs → ∃ content pos, get_fd_content fs 2 = some (content, pos) := by
  rintro ⟨i,o,e,f,g,_,b,c⟩
  have h := (c 2 WriteMode (LENGTH e)).mpr ⟨rfl,rfl,rfl⟩
  simp [get_fd_content,h,g,OPTION_BIND]

/- HOL4: file_content fs name = SOME content ∧ hasFreeFD fs ∧ fd = nextFD fs ⇒
  get_fd_content (openFileFS name fs mode pos) fd = SOME (content, pos) -/
theorem get_fd_content_openFileFS_nextFD (fs : IO_fs) (name : mlstring) (content : List char)
    (fd : Nat) (mode : fsFFI.mode) (pos : Nat) :
    file_content fs name = some content ∧ hasFreeFD fs ∧ fd = nextFD fs →
    get_fd_content (openFileFS name fs mode pos) fd = some (content, pos) := by
  rintro ⟨h,b,d⟩
  subst fd
  have k := nextFD_maxFD fs b
  unfold file_content at h
  split at h
  · contradiction
  · rename_i i e
    simp [get_fd_content,openFileFS,openFile,k,e,h,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD,ALOOKUP]

/- HOL4: get_mode (fs with numchars := ll) fd = get_mode fs fd -/
theorem get_mode_with_numchars (fs : IO_fs) (ll : llist Nat) (fd : Nat) :
    get_mode { fs with numchars := ll } fd = get_mode fs fd := by
  intros; rfl

/- HOL4: get_mode (fs with files := n) fd = get_mode fs fd -/
theorem get_mode_with_files (fs : IO_fs) (n : List (mlstring × mlstring)) (fd : Nat) :
    get_mode { fs with files := n } fd = get_mode fs fd := by
  intros; rfl

/- HOL4: get_mode (fsupdate fs fd' k pos content) fd = get_mode fs fd -/
theorem get_mode_fsupdate (fs : IO_fs) (fd' k pos : Nat) (content : List char) (fd : Nat) :
    get_mode (fsupdate fs fd' k pos content) fd = get_mode fs fd := by
  unfold fsupdate
  split
  · rfl
  · exact modeUpd _ _ _ _

/- HOL4: get_mode (forwardFD fs fd n) fd' = get_mode fs fd' -/
theorem get_mode_forwardFD (fs : IO_fs) (fd n fd' : Nat) :
    get_mode (forwardFD fs fd n) fd' = get_mode fs fd' := by
  exact modeUpd _ _ _ _

/- HOL4: get_mode (lineForwardFD fs fd) fd' = get_mode fs fd' -/
theorem get_mode_lineForwardFD (fs : IO_fs) (fd fd' : Nat) :
    get_mode (lineForwardFD fs fd) fd' = get_mode fs fd' := by
  obtain ⟨n,e⟩ := lineForwardFD_forwardFD fs fd
  rw [e,get_mode_forwardFD]

/- HOL4: STD_streams fs ⇒
   (get_mode fs 0 = SOME ReadMode) ∧
   (get_mode fs 1 = SOME WriteMode) ∧
   (get_mode fs 2 = SOME WriteMode) -/
theorem STD_streams_get_mode (fs : IO_fs) :
    STD_streams fs →
    get_mode fs 0 = some ReadMode ∧ get_mode fs 1 = some WriteMode ∧
    get_mode fs 2 = some WriteMode := by
  rintro ⟨i,o,e,_,_,a,b,c⟩
  have x := (a 0 ReadMode i).mpr ⟨rfl,rfl,rfl⟩
  have y := (b 1 WriteMode (LENGTH o)).mpr ⟨rfl,rfl,rfl⟩
  have z := (c 2 WriteMode (LENGTH e)).mpr ⟨rfl,rfl,rfl⟩
  simp [get_mode,x,y,z,OPTION_MAP]

/- HOL4: file_content fs name = SOME content ∧ hasFreeFD fs ∧ fd = nextFD fs ⇒
  get_mode (openFileFS name fs mode pos) fd = SOME mode -/
theorem get_mode_openFileFS_nextFD (fs : IO_fs) (name : mlstring) (content : List char)
    (fd : Nat) (mode : fsFFI.mode) (pos : Nat) :
    file_content fs name = some content ∧ hasFreeFD fs ∧ fd = nextFD fs →
    get_mode (openFileFS name fs mode pos) fd = some mode := by
  rintro ⟨h,b,d⟩
  subst fd
  have k := nextFD_maxFD fs b
  unfold file_content at h
  split at h
  · contradiction
  · rename_i i e
    simp [get_mode,OPTION_MAP,openFileFS,openFile,k,e,h,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD,ALOOKUP]

/- HOL4: validFileFD fd (forwardFD fs x y).infds <=> validFileFD fd fs.infds -/
theorem validFileFD_forwardFD (fd : Nat) (fs : IO_fs) (x y : Nat) :
    validFileFD fd (forwardFD fs x y).infds ↔ validFileFD fd fs.infds := by
  exact validUpd _ _ _ _

/- HOL4: fd = nextFD fs ∧ inFS_fname fs f /\ consistentFS fs /\ nextFD fs ≤ fs.maxFD ==>
  validFileFD fd (openFileFS f fs mode pos).infds -/
theorem validFileFD_openFileFS (fd : Nat) (fs : IO_fs) (f : mlstring) (mode : fsFFI.mode) (pos : Nat) :
    fd = nextFD fs ∧ inFS_fname fs f ∧ consistentFS fs ∧ nextFD fs ≤ fs.maxFD →
    validFileFD fd (openFileFS f fs mode pos).infds := by
  rintro ⟨d,h,c,b⟩
  subst fd
  obtain ⟨i,e⟩ := h
  exact ⟨i,mode,pos,ALOOKUP_inFS_fname_openFileFS_nextFD fs f i pos mode ⟨c,⟨i,e⟩,b,e⟩⟩

/- HOL4: inFS_fname fs f /\ consistentFS fs /\ nextFD fs ≤ fs.maxFD ==>
  validFileFD (nextFD fs) (openFileFS f fs mode 0).infds -/
theorem validFileFD_nextFD (fs : IO_fs) (f : mlstring) (mode : fsFFI.mode) :
    inFS_fname fs f ∧ consistentFS fs ∧ nextFD fs ≤ fs.maxFD →
    validFileFD (nextFD fs) (openFileFS f fs mode 0).infds := by
  intro h
  exact validFileFD_openFileFS _ _ _ _ _ ⟨rfl,h⟩

/- HOL4: (write_file fs fname content).infds = fs.infds ∧
  (write_file fs fname content).numchars = fs.numchars ∧
  (write_file fs fname content).maxFD = fs.maxFD -/
theorem write_file_IO_fs_eq (fs : IO_fs) (fname : mlstring) (content : List char) :
    (write_file fs fname content).infds = fs.infds ∧
    (write_file fs fname content).numchars = fs.numchars ∧
    (write_file fs fname content).maxFD = fs.maxFD := by
  unfold write_file
  split <;> exact ⟨rfl,rfl,rfl⟩

/- HOL4: nextFD (write_file fs fname content) = nextFD fs -/
theorem nextFD_write_file (fs : IO_fs) (fname : mlstring) (content : List char) :
    nextFD (write_file fs fname content) = nextFD fs := by
  simp [nextFD,(write_file_IO_fs_eq fs fname content).1]

/- HOL4: ALOOKUP (write_file fs fname content).inode_tbl (UStream nm)
  =
  ALOOKUP fs.inode_tbl (UStream nm) -/
theorem write_file_UStream (fs : IO_fs) (fname : mlstring) (content : List char) (nm : mlstring) :
    ALOOKUP (write_file fs fname content).inode_tbl (UStream nm) =
      ALOOKUP fs.inode_tbl (UStream nm) := by
  unfold write_file
  split <;> simp [lookupUpd,ALOOKUP]

/- HOL4: consistentFS fs ⇒
  ∃iname.
    ALOOKUP (write_file fs s content).files s = SOME iname ∧
    ALOOKUP (write_file fs s content).inode_tbl (File iname) = SOME content -/
theorem ALOOKUP_write_file_SOME (fs : IO_fs) (s : mlstring) (content : List char) :
    consistentFS fs →
    ∃ iname,
      ALOOKUP (write_file fs s content).files s = some iname ∧
      ALOOKUP (write_file fs s content).inode_tbl (File iname) = some content := by
  intro h
  cases e : ALOOKUP fs.files s with
  | none =>
    refine ⟨fresh_iname fs.inode_tbl fs.files fs.infds,?_⟩
    simp [write_file,e,ALOOKUP]
  | some i =>
    obtain ⟨c,g⟩ := (dom _ _).mp (h _ _ e)
    exact ⟨i,by simp [write_file,e],by simp [write_file,e,lookupUpd,g,OPTION_MAP,K]⟩

/- HOL4: liveFS (write_file fs s content) ⇔ liveFS fs -/
theorem liveFS_write_file (fs : IO_fs) (s : mlstring) (content : List char) :
    liveFS (write_file fs s content) ↔ liveFS fs := by
  simp [liveFS,(write_file_IO_fs_eq fs s content).2.1]

/- HOL4: consistentFS (write_file fs s content) ⇔ consistentFS fs -/
theorem consistentFS_write_file (fs : IO_fs) (s : mlstring) (content : List char) :
    consistentFS (write_file fs s content) ↔ consistentFS fs := by
  unfold write_file
  split
  · exact consistentFS_AFUPDKEY _ _ _
  · rename_i e
    constructor
    · intro h f i g
      have ne : s ≠ f := by rintro rfl; rw [e] at g; contradiction
      have a := h f i (by simp [ALOOKUP,ne,g])
      have d : fresh_iname fs.inode_tbl fs.files fs.infds ≠ i := by
        rintro rfl; exact (fresh fs).1 f g
      simpa [dom,ALOOKUP,d] using a
    · intro h f i g
      simp only [ALOOKUP] at g
      apply (dom _ _).mpr
      by_cases a : s = f
      · simp [a] at g; subst i; simp [ALOOKUP]
      · rw [if_neg a] at g
        obtain ⟨v,d⟩ := (dom _ _).mp (h _ _ g)
        simp only [ALOOKUP,d]
        split <;> exact ⟨_,rfl⟩

/- HOL4: wfFS (fs with inode_tbl updated_by AFUPDKEY k v) ⇔ wfFS fs -/
theorem wfFS_updated_by (fs : IO_fs) (k : inode) (v : List char → List char) :
    wfFS { fs with inode_tbl := AFUPDKEY k v fs.inode_tbl } ↔ wfFS fs := by
  simp [wfFS,domUpd,consistentFS,liveFS]

/- HOL4: wfFS (write_file fs s content) ⇔ wfFS fs -/
theorem wfFS_write_file (fs : IO_fs) (s : mlstring) (content : List char) :
    wfFS (write_file fs s content) ↔ wfFS fs := by
  simp only [wfFS,consistentFS_write_file,liveFS_write_file,(write_file_IO_fs_eq fs s content).1,
    (write_file_IO_fs_eq fs s content).2.2]
  have eq (fd : Nat) (i : inode) (o : mode × Nat) (e : ALOOKUP fs.infds fd = some (i,o)) :
      i ∈ FDOM (alist_to_fmap (write_file fs s content).inode_tbl) ↔
      i ∈ FDOM (alist_to_fmap fs.inode_tbl) := by
    unfold write_file
    split
    · simp [domUpd]
    · have ne : File (fresh_iname fs.inode_tbl fs.files fs.infds) ≠ i := by
        rintro rfl
        exact (fresh fs).2 _ _ _ e rfl
      simp [dom,ALOOKUP,ne]
  constructor <;> rintro ⟨h,t⟩ <;> refine ⟨fun fd d => ?_,t⟩ <;>
    obtain ⟨a,i,o,e,g⟩ := h fd d <;> exact ⟨a,i,o,e,by simpa [eq _ _ _ e] using g⟩

/- HOL4: inFS_fname (write_file fs s content) s -/
theorem inFS_fname_write_file (fs : IO_fs) (s : mlstring) (content : List char) :
    inFS_fname (write_file fs s content) s := by
  unfold inFS_fname
  cases e : ALOOKUP fs.files s <;> simp [write_file,e,ALOOKUP]

/- HOL4: STD_streams (write_file fs s content) ⇔ STD_streams fs -/
theorem STD_streams_write_file (fs : IO_fs) (s : mlstring) (content : List char) :
    STD_streams (write_file fs s content) ↔ STD_streams fs := by
  simp only [STD_streams,write_file_UStream,(write_file_IO_fs_eq fs s content).1]

/- HOL4: write_file (fs with numchars := ll) s content =
  (write_file fs s content) with numchars := ll -/
theorem write_file_with_numchars (fs : IO_fs) (ll : llist Nat) (s : mlstring) (content : List char) :
    write_file { fs with numchars := ll } s content =
      { write_file fs s content with numchars := ll } := by
  cases e : ALOOKUP fs.files s <;> simp [write_file,e]

/- HOL4: consistentFS fs ⇒
  file_content (write_file fs name content) name = SOME content -/
theorem file_content_write_file (fs : IO_fs) (name : mlstring) (content : List char) :
    consistentFS fs → file_content (write_file fs name content) name = some content := by
  intro h
  obtain ⟨i,e,g⟩ := ALOOKUP_write_file_SOME fs name content h
  simp [file_content,e,g]

/- HOL4: (emptyFile fs fname).infds = fs.infds ∧
  (emptyFile fs fname).numchars = fs.numchars ∧
  (emptyFile fs fname).maxFD = fs.maxFD -/
theorem emptyFile_IO_fs_eq (fs : IO_fs) (fname : mlstring) :
    (emptyFile fs fname).infds = fs.infds ∧
    (emptyFile fs fname).numchars = fs.numchars ∧
    (emptyFile fs fname).maxFD = fs.maxFD := by
  exact write_file_IO_fs_eq fs fname []

/- HOL4: ALOOKUP (emptyFile fs fname).inode_tbl (UStream nm)
  =
  ALOOKUP fs.inode_tbl (UStream nm) -/
theorem emptyFile_UStream (fs : IO_fs) (fname nm : mlstring) :
    ALOOKUP (emptyFile fs fname).inode_tbl (UStream nm) =
      ALOOKUP fs.inode_tbl (UStream nm) := by
  exact write_file_UStream fs fname [] nm

/- HOL4: nextFD (emptyFile fs s) = nextFD fs -/
theorem nextFD_emptyFile (fs : IO_fs) (s : mlstring) :
    nextFD (emptyFile fs s) = nextFD fs := by
  exact nextFD_write_file fs s []

/- HOL4: consistentFS fs ⇒
  ∃iname.
    ALOOKUP (emptyFile fs s).files s = SOME iname ∧
    ALOOKUP (emptyFile fs s).inode_tbl (File iname) = SOME "" -/
theorem ALOOKUP_emptyFile_SOME (fs : IO_fs) (s : mlstring) :
    consistentFS fs →
    ∃ iname,
      ALOOKUP (emptyFile fs s).files s = some iname ∧
      ALOOKUP (emptyFile fs s).inode_tbl (File iname) = some [] := by
  exact ALOOKUP_write_file_SOME fs s []

/- HOL4: consistentFS (emptyFile fs s) ⇔ consistentFS fs -/
theorem consistentFS_emptyFile (fs : IO_fs) (s : mlstring) :
    consistentFS (emptyFile fs s) ↔ consistentFS fs := by
  exact consistentFS_write_file fs s []

/- HOL4: wfFS (emptyFile fs s) ⇔ wfFS fs -/
theorem wfFS_emptyFile (fs : IO_fs) (s : mlstring) :
    wfFS (emptyFile fs s) ↔ wfFS fs := by
  exact wfFS_write_file fs s []

/- HOL4: inFS_fname (emptyFile fs s) s -/
theorem inFS_fname_emptyFile (fs : IO_fs) (s : mlstring) :
    inFS_fname (emptyFile fs s) s := by
  exact inFS_fname_write_file fs s []

/- HOL4: STD_streams (emptyFile fs s) ⇔ STD_streams fs -/
theorem STD_streams_emptyFile (fs : IO_fs) (s : mlstring) :
    STD_streams (emptyFile fs s) ↔ STD_streams fs := by
  exact STD_streams_write_file fs s []

/- HOL4: emptyFile (fs with numchars := ll) s =
  (emptyFile fs s) with numchars := ll -/
theorem emptyFile_with_numchars (fs : IO_fs) (ll : llist Nat) (s : mlstring) :
    emptyFile { fs with numchars := ll } s = { emptyFile fs s with numchars := ll } := by
  exact write_file_with_numchars fs ll s []

/- HOL4: consistentFS fs ⇒
  file_content (emptyFile fs name) name = SOME "" -/
theorem file_content_emptyFile (fs : IO_fs) (name : mlstring) :
    consistentFS fs → file_content (emptyFile fs name) name = some [] := by
  exact file_content_write_file fs name []

end fsFFIProps

