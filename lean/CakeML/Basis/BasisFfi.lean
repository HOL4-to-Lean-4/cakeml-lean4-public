import CakeML.Basis.CommandLineProof
import CakeML.Basis.RuntimeProof
import CakeML.Basis.TextIOProof
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace basis_ffi
open HOL
open CommandLineProof (COMMANDLINE)
open RuntimeProof (RUNTIME)
open TextIOProof (STDIO)
open cfApp (app)
open cfFFIType (ffi)
open cfHeapsBase (POSTf POSTv ffi_result heap_part mk_proj1 mk_proj2 res)
open clFFI (cl_ffi_part ffi_get_arg ffi_get_arg_count ffi_get_arg_length)
open ffi (ExtCall FFI_diverged FFI_failed IO_event Oracle_final Oracle_return SharedMem ffi_outcome ffi_state ffiname io_event oracle_result shmem_op)
open fsFFI (IO_fs ffi_close ffi_open_in ffi_open_out ffi_read ffi_write fs_ffi_part)
open ml_translator (UNIT_TYPE)
open mlstring (implode mlstring)
open runtimeFFI (ffi_exit runtime_ffi_part)
open semanticPrimitives (Conv W8array stamp store_v v)
open set_sep (SEP_EXISTS STAR)

/- HOL4: ∀ext.
    basis_ffi_oracle ext =
    (λname (cls,fs) conf bytes.
       if name = ExtCall «write» then
         case ffi_write conf bytes fs of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes fs) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «read» then
         case ffi_read conf bytes fs of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes fs) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «get_arg_count» then
         case ffi_get_arg_count conf bytes cls of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes cls) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «get_arg_length» then
         case ffi_get_arg_length conf bytes cls of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes cls) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «get_arg» then
         case ffi_get_arg conf bytes cls of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes cls) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «open_in» then
         case ffi_open_in conf bytes fs of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes fs) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «open_out» then
         case ffi_open_out conf bytes fs of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes fs) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «close» then
         case ffi_close conf bytes fs of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn bytes fs) => Oracle_return (cls,fs) bytes
         | SOME FFIdiverge => Oracle_final FFI_failed
       else if name = ExtCall «exit» then
         case ffi_exit conf bytes () of
           NONE => Oracle_final FFI_failed
         | SOME (FFIreturn v1 v2) => Oracle_return (cls,fs) v1
         | SOME FFIdiverge => Oracle_final FFI_diverged
       else ext name (cls,fs) conf bytes) -/
def basis_ffi_oracle (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs) :=
  fun name (cls, fs) => fun conf bytes =>
    if name = ExtCall (implode (lit "write")) then
      match ffi_write conf bytes fs with
      | none => Oracle_final FFI_failed
      | some v1 =>
        match v1 with
        | .FFIreturn bytes fs => Oracle_return (cls, fs) bytes
        | .FFIdiverge => Oracle_final FFI_failed
    else
      if name = ExtCall (implode (lit "read")) then
        match ffi_read conf bytes fs with
        | none => Oracle_final FFI_failed
        | some v1 =>
          match v1 with
          | .FFIreturn bytes fs => Oracle_return (cls, fs) bytes
          | .FFIdiverge => Oracle_final FFI_failed
      else
        if name = ExtCall (implode (lit "get_arg_count")) then
          match ffi_get_arg_count conf bytes cls with
          | none => Oracle_final FFI_failed
          | some v1 =>
            match v1 with
            | .FFIreturn bytes cls => Oracle_return (cls, fs) bytes
            | .FFIdiverge => Oracle_final FFI_failed
        else
          if name = ExtCall (implode (lit "get_arg_length")) then
            match ffi_get_arg_length conf bytes cls with
            | none => Oracle_final FFI_failed
            | some v1 =>
              match v1 with
              | .FFIreturn bytes cls => Oracle_return (cls, fs) bytes
              | .FFIdiverge => Oracle_final FFI_failed
          else
            if name = ExtCall (implode (lit "get_arg")) then
              match ffi_get_arg conf bytes cls with
              | none => Oracle_final FFI_failed
              | some v1 =>
                match v1 with
                | .FFIreturn bytes cls => Oracle_return (cls, fs) bytes
                | .FFIdiverge => Oracle_final FFI_failed
            else
              if name = ExtCall (implode (lit "open_in")) then
                match ffi_open_in conf bytes fs with
                | none => Oracle_final FFI_failed
                | some v1 =>
                  match v1 with
                  | .FFIreturn bytes fs => Oracle_return (cls, fs) bytes
                  | .FFIdiverge => Oracle_final FFI_failed
              else
                if name = ExtCall (implode (lit "open_out")) then
                  match ffi_open_out conf bytes fs with
                  | none => Oracle_final FFI_failed
                  | some v1 =>
                    match v1 with
                    | .FFIreturn bytes fs => Oracle_return (cls, fs) bytes
                    | .FFIdiverge => Oracle_final FFI_failed
                else
                  if name = ExtCall (implode (lit "close")) then
                    match ffi_close conf bytes fs with
                    | none => Oracle_final FFI_failed
                    | some v1 =>
                      match v1 with
                      | .FFIreturn bytes fs => Oracle_return (cls, fs) bytes
                      | .FFIdiverge => Oracle_final FFI_failed
                  else
                    if name = ExtCall (implode (lit "exit")) then
                      match ffi_exit conf bytes PUnit.unit with
                      | none => Oracle_final FFI_failed
                      | some v =>
                        match v with
                        | .FFIreturn v1 _ => Oracle_return (cls, fs) v1
                        | .FFIdiverge => Oracle_final FFI_diverged
                    else ext name (cls, fs) conf bytes

/- HOL4: ∀name.
    is_basis_ffi_name name ⇔
    name ∈ {«write»; «read»; «get_arg_count»; «get_arg_length»; «get_arg»; «open_in»; «open_out»; «close»; «exit»} -/
def is_basis_ffi_name (name : mlstring) : Prop :=
  IN name
    (INSERT (implode (lit "write"))
      (INSERT (implode (lit "read"))
        (INSERT (implode (lit "get_arg_count"))
          (INSERT (implode (lit "get_arg_length"))
            (INSERT (implode (lit "get_arg"))
              (INSERT (implode (lit "open_in"))
                (INSERT (implode (lit "open_out"))
                  (INSERT (implode (lit "close")) (INSERT (implode (lit "exit")) EMPTY)))))))))

/- HOL4: ∀ext cl fs. basis_ffi ext cl fs = <|oracle := basis_ffi_oracle ext; ffi_state := (cl,fs); io_events := []|> -/
def basis_ffi (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) : ffi_state (List mlstring × IO_fs) :=
  { io_events := [], ffi_state := (cl, fs), oracle := basis_ffi_oracle ext : ffi_state (List mlstring × IO_fs) }

/- HOL4: no_ext = (λname st conf bytes. Oracle_final FFI_failed) -/
def no_ext {α : Type} : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result α :=
  fun name st conf bytes => Oracle_final FFI_failed

/- HOL4: basis_proj1 =
  (λ(cls,fs). FEMPTY |++ (mk_proj1 cl_ffi_part cls ++ mk_proj1 fs_ffi_part fs ++ mk_proj1 runtime_ffi_part ())) -/
def basis_proj1 : List mlstring × IO_fs → fmap mlstring ffi :=
  fun (cls, fs) =>
    FUPDATE_LIST FEMPTY
      (APPEND (APPEND (mk_proj1 cl_ffi_part cls) (mk_proj1 fs_ffi_part fs)) (mk_proj1 runtime_ffi_part PUnit.unit))

/- HOL4: basis_proj2 = [mk_proj2 cl_ffi_part; mk_proj2 fs_ffi_part; mk_proj2 runtime_ffi_part] -/
def basis_proj2 : List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi))) :=
  [mk_proj2 cl_ffi_part, mk_proj2 fs_ffi_part, mk_proj2 runtime_ffi_part]

/- HOL4: (∀st ext. extract_fs_with_numchars ext st [] = SOME st) ∧
  (∀xs st name ext conf bytes.
     extract_fs_with_numchars ext st (IO_event (ExtCall name) conf bytes::xs) =
     case ALOOKUP (SND (SND fs_ffi_part)) name of
       NONE =>
         if is_basis_ffi_name name then extract_fs_with_numchars ext st xs
         else
           (case ext (ExtCall name) st conf (MAP FST bytes) of
              Oracle_return st' bytes' => if bytes' = MAP SND bytes then extract_fs_with_numchars ext st' xs else NONE
            | Oracle_final v2 => NONE)
     | SOME ffi_fun =>
       case ffi_fun conf (MAP FST bytes) (SND st) of
         NONE => NONE
       | SOME (FFIreturn bytes' fs') =>
         if bytes' = MAP SND bytes then extract_fs_with_numchars ext (FST st,fs') xs else NONE
       | SOME FFIdiverge => NONE) ∧
  ∀xs st op ext conf bytes.
    extract_fs_with_numchars ext st (IO_event (SharedMem op) conf bytes::xs) =
    case ext (SharedMem op) st conf (MAP FST bytes) of
      Oracle_return st' bytes' => if bytes' = MAP SND bytes then extract_fs_with_numchars ext st' xs else NONE
    | Oracle_final v2 => NONE -/
def extract_fs_with_numchars : (ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) → List mlstring × IO_fs → List io_event → Option (List mlstring × IO_fs)
  | ext, st, [] => some st
  | ext, st, IO_event (ExtCall name) conf bytes :: xs =>
    match ALOOKUP (Prod.snd (Prod.snd fs_ffi_part)) name with
    | none =>
      (if is_basis_ffi_name name then extract_fs_with_numchars ext st xs
      else
        match ext (ExtCall name) st conf (MAP Prod.fst bytes) with
        | .Oracle_return st' bytes' => if bytes' = MAP Prod.snd bytes then extract_fs_with_numchars ext st' xs else none
        | .Oracle_final _ => none)
    | some ffi_fun =>
      match ffi_fun conf (MAP Prod.fst bytes) (Prod.snd st) with
      | none => none
      | some v1 =>
        match v1 with
        | .FFIreturn bytes' fs' =>
          if bytes' = MAP Prod.snd bytes then extract_fs_with_numchars ext (Prod.fst st, fs') xs else none
        | .FFIdiverge => none
  | ext, st, IO_event (SharedMem op) conf bytes :: xs =>
    match ext (SharedMem op) st conf (MAP Prod.fst bytes) with
    | .Oracle_return st' bytes' => if bytes' = MAP Prod.snd bytes then extract_fs_with_numchars ext st' xs else none
    | .Oracle_final _ => none

/- HOL4: ∀ext st events.
    extract_fs ext st events =
    OPTION_MAP (numchars_fupd (K (SND st).numchars) ∘ SND) (extract_fs_with_numchars ext st events) -/
def extract_fs (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : List mlstring × IO_fs) (events : List io_event) : Option IO_fs :=
  OPTION_MAP (IO_fs.numchars_fupd (K (IO_fs.numchars (Prod.snd st))) ∘ Prod.snd)
    (extract_fs_with_numchars ext st events)

/- HOL4: ∀fv cl fs sprop post.
    whole_prog_spec fv cl fs sprop post ⇔
    ∃fs'.
      app (basis_proj1,basis_proj2) fv [Conv NONE []]
        (COMMANDLINE cl * STDIO fs * case sprop of NONE => &T | SOME p => p) (POSTv uv. &UNIT_TYPE () uv * STDIO fs') ∧
      post (fs' with numchars := fs.numchars) -/
def whole_prog_spec (fv : v) (cl : List mlstring) (fs : IO_fs) (sprop : Option ((heap_part → Prop) → Prop)) (post : IO_fs → Prop) : Prop :=
  ∃ fs',
    app (basis_proj1, basis_proj2) fv [Conv none []]
        (STAR (STAR (COMMANDLINE cl) (STDIO fs))
          (match sprop with
          | none => set_sep.cond True
          | some p => p))
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE PUnit.unit uv)) (STDIO fs')) ∧
      post (IO_fs.numchars_fupd (K (IO_fs.numchars fs)) fs')

/- HOL4: ∀fv cl fs post.
    whole_prog_ffidiv_spec fv cl fs post ⇔
    ∃fs' n' c' b'.
      app (basis_proj1,basis_proj2) fv [Conv NONE []] (COMMANDLINE cl * STDIO fs * RUNTIME)
        (POSTf n. (λc b. STDIO fs' * RUNTIME * &(n = n' ∧ c = c' ∧ b = b'))) ∧
      post n' c' b' (fs' with numchars := fs.numchars) -/
def whole_prog_ffidiv_spec (fv : v) (cl : List mlstring) (fs : IO_fs) (post : mlstring → List (word (Fin 8)) → List (word (Fin 8)) → IO_fs → Prop) : Prop :=
  ∃ fs' n' c' b',
    app (basis_proj1, basis_proj2) fv [Conv none []] (STAR (STAR (COMMANDLINE cl) (STDIO fs)) RUNTIME)
        (POSTf fun n c b => STAR (STAR (STDIO fs') RUNTIME) (set_sep.cond (n = n' ∧ c = c' ∧ b = b'))) ∧
      post n' c' b' (IO_fs.numchars_fupd (K (IO_fs.numchars fs)) fs')

/- HOL4: ∀fv cl fs sprop post.
    whole_prog_spec2 fv cl fs sprop post ⇔
    app (basis_proj1,basis_proj2) fv [Conv NONE []] (COMMANDLINE cl * STDIO fs * case sprop of NONE => &T | SOME p => p)
      (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS fs'. STDIO fs' * &post (fs' with numchars := fs.numchars)) -/
def whole_prog_spec2 (fv : v) (cl : List mlstring) (fs : IO_fs) (sprop : Option ((heap_part → Prop) → Prop)) (post : IO_fs → Prop) : Prop :=
  app (basis_proj1, basis_proj2) fv [Conv none []]
    (STAR (STAR (COMMANDLINE cl) (STDIO fs))
      (match sprop with
      | none => set_sep.cond True
      | some p => p))
    (POSTv fun uv =>
      STAR (set_sep.cond (UNIT_TYPE PUnit.unit uv))
        (SEP_EXISTS fun fs' =>
          STAR (STDIO fs') (set_sep.cond (post (IO_fs.numchars_fupd (K (IO_fs.numchars fs)) fs')))))

/- HOL4: ∀refs. is_refs_basis refs ⇔ ∃bs1 bs2 rest. refs = W8array bs1::W8array bs2::rest ∧ 2052 ≤ LENGTH bs2 -/
def is_refs_basis {α : Type} (refs : List (store_v α)) : Prop :=
  ∃ bs1 bs2 rest, refs = W8array bs1 :: W8array bs2 :: rest ∧ 2052 ≤ LENGTH bs2

end basis_ffi

namespace Aux.M16PartQ
open HOL set_sep

theorem star_cond {α : Type} (P : (α → Prop) → Prop) (c : Prop) (s : α → Prop) :
    STAR P (set_sep.cond c) s ↔ P s ∧ c := by
  constructor
  · rintro ⟨t,u,⟨he,_⟩,ht,rfl,hc⟩
    change UNION t EMPTY = s at he
    have e : t = s := by rw [← he]; funext x; exact (or_false _).symm
    exact ⟨e ▸ ht, hc⟩
  · exact fun h => ⟨s, EMPTY, ⟨by funext x; exact or_false _, by funext x; exact and_false _⟩,
      h.1, rfl, h.2⟩

theorem cond_star {α : Type} (c : Prop) (P : (α → Prop) → Prop) (s : α → Prop) :
    STAR (set_sep.cond c) P s ↔ c ∧ P s := by
  constructor
  · rintro ⟨t,u,⟨he,_⟩,⟨rfl,hc⟩,hu⟩
    change UNION EMPTY u = s at he
    have e : u = s := by rw [← he]; funext x; exact (false_or _).symm
    exact ⟨hc, e ▸ hu⟩
  · exact fun h => ⟨EMPTY, s, ⟨by funext x; exact false_or _, by funext x; exact false_and _⟩,
      ⟨rfl, h.1⟩, h.2⟩


theorem bind_some {α β : Type} (x : Option α) (f : α → Option β) (b : β) :
    OPTION_BIND x f = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp [OPTION_BIND]

theorem choice_some {α : Type} (x y : Option α) (b : α) :
    OPTION_CHOICE x y = some b ↔ x = some b ∨ x = none ∧ y = some b := by
  cases x <;> simp [OPTION_CHOICE]


open fsFFI mlstring cfHeapsBase Aux.M7PartB

def streams (s t : IO_fs) : Prop :=
  ∀ d n m q, ALOOKUP t.infds d = some (UStream n,m,q) →
    ∃ p, ALOOKUP s.infds d = some (UStream n,m,p) ∧ p ≤ q ∧
      ∀ c, (ALOOKUP s.inode_tbl (UStream n) = some c ∧ p = LENGTH c ∧
        ∀ d' m' p', ALOOKUP s.infds d' = some (UStream n,m',p') → d = d') →
      ∃ w, ALOOKUP t.inode_tbl (UStream n) = some (c ++ w) ∧ q = p + LENGTH w

theorem streams_trans {s t u : IO_fs} (a : streams s t) (b : streams t u) : streams s u := by
  intro d n m q h
  obtain ⟨r,hr,le₂,b'⟩ := b d n m q h
  obtain ⟨p,hp,le₁,a'⟩ := a d n m r hr
  refine ⟨p,hp,Nat.le_trans le₁ le₂,?_⟩
  rintro c ⟨hc,e,uniq⟩
  obtain ⟨w,hw,ew⟩ := a' c ⟨hc,e,uniq⟩
  have un : ∀ k i j, ALOOKUP t.infds k = some (UStream n,i,j) → d = k := by
    intro k i j hk
    obtain ⟨v,hv,_⟩ := a k n i j hk
    exact uniq k i v hv
  obtain ⟨z,hz,ez⟩ := b' _ ⟨hw,by simp [LENGTH,ew,e],un⟩
  exact ⟨w ++ z, by simpa using hz, by simp [LENGTH,ez,ew,Nat.add_assoc]⟩

theorem still (s t : IO_fs)
    (a : ∀ d n m q, ALOOKUP t.infds d = some (UStream n,m,q) →
      ALOOKUP s.infds d = some (UStream n,m,q))
    (b : ∀ n, ALOOKUP t.inode_tbl (UStream n) = ALOOKUP s.inode_tbl (UStream n)) :
    streams s t := by
  intro d n m q h
  exact ⟨q,a d n m q h,Nat.le_refl _,fun c hc => ⟨[], by simp [b,hc.1],rfl⟩⟩

theorem stays (s : IO_fs) : streams s s :=
  still s s (fun _ _ _ _ h => h) (fun _ => rfl)

theorem open_ok {s : IO_fs} {name : mlstring} {m : mode} {pos : Nat} {r : Nat × IO_fs}
    (h : openFile name s m pos = some r) : streams s r.2 := by
  simp only [openFile, OPTION_IGNORE_BIND, bind_some, Option.some.injEq] at h
  obtain ⟨_,_,i,_,_,_,rfl⟩ := h
  apply still
  · intro d n md q he
    simp only [ALOOKUP] at he
    split at he <;> first | cases he | assumption
    all_goals rfl
  · intro; rfl

theorem trunc_ok {s : IO_fs} {name : mlstring} {m : mode} {r : Nat × IO_fs}
    (h : openFile_truncate name s m = some r) : streams s r.2 := by
  refine streams_trans (t := emptyFile s name) ?_ (open_ok (pos := 0) (name := name) (m := m) h)
  apply still
  · have e : (emptyFile s name).infds = s.infds := by unfold emptyFile write_file; split <;> rfl
    simp only [e]; intros; assumption
  · exact fsFFIProps.emptyFile_UStream s name

theorem close_ok {s : IO_fs} {k : Nat} {r : Unit × IO_fs}
    (h : closeFD k s = some r) : streams s r.2 := by
  simp only [closeFD, OPTION_IGNORE_BIND, bind_some, Option.some.injEq] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  apply still
  · intro d n md q he
    simp only [lookupDel] at he
    split at he <;> first | assumption | contradiction
  · intro; rfl

theorem read_ok {s : IO_fs} {k a : Nat} {r : List char × IO_fs}
    (h : read k s a = some r) : streams s r.2 := by
  simp only [fsFFI.read, OPTION_IGNORE_BIND, bind_some, Option.some.injEq] at h
  obtain ⟨⟨i,md,p⟩,hi,_,_,c,hc,b,_,rfl⟩ := h
  intro d n m q ht
  simp only [bumpFD,lookupUpd] at ht
  by_cases e : k = d
  · subst d
    simp [hi,OPTION_MAP,PAIR_MAP,I] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    refine ⟨p,hi,Nat.le_add_left ..,?_⟩
    rintro l ⟨hl,hp,_⟩
    rw [hc] at hl
    cases hl
    exact ⟨[], by simpa using hc, by simp [hp,MIN,LENGTH]⟩
  · rw [if_neg e] at ht
    exact ⟨q,ht,Nat.le_refl _,fun l hl => ⟨[],by simpa using hl.1,rfl⟩⟩

theorem write_ok {s : IO_fs} {k a : Nat} {cs : List char} {r : Nat × IO_fs}
    (h : write k a cs s = some r) : streams s r.2 := by
  simp only [write, OPTION_IGNORE_BIND, bind_some, Option.some.injEq] at h
  obtain ⟨⟨i,md,p⟩,hi,_,_,c,hc,_,ha,_,_,b,_,rfl⟩ := h
  have bound : a ≤ cs.length := by
    simp only [OPTION_GUARD] at ha
    split at ha <;> first | assumption | contradiction
  intro d n m q ht
  simp only [fsupdate,hi,lookupUpd] at ht ⊢
  by_cases e : k = d
  · subst d
    simp [hi,OPTION_MAP,PAIR_MAP,I,K] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    refine ⟨p,hi,Nat.le_add_right ..,?_⟩
    rintro l ⟨hl,hp,_⟩
    rw [hc] at hl
    cases hl
    refine ⟨TAKE (MIN a b) cs, ?_, ?_⟩
    · simp [hc,OPTION_MAP,K,TAKE,DROP,hp,LENGTH,List.drop_eq_nil_of_le]
    · simp [LENGTH,TAKE,MIN]; split <;> omega
  · rw [if_neg e] at ht
    refine ⟨q,ht,Nat.le_refl _,?_⟩
    rintro l ⟨hl,_,uniq⟩
    have ne : i ≠ UStream n := by
      rintro rfl
      exact e (uniq _ _ _ hi).symm
    exact ⟨[],by simp [ne,hl],rfl⟩


theorem fs_step {s t : IO_fs} {name : mlstring} {f : List word8 → List word8 →
    IO_fs → Option (ffi_result IO_fs)} {c b z : List word8}
    (look : ALOOKUP fs_ffi_part.2.2 name = some f) (h : f c b s = some (FFIreturn z t)) :
    streams s t := by
  simp only [fs_ffi_part,ALOOKUP] at look
  repeat' first | split at look | cases look
  all_goals
    simp only [ffi_open_in,ffi_open_out,ffi_read,ffi_write,ffi_close] at h
    try split at h
  all_goals
    try simp only [OPTION_IGNORE_BIND,choice_some,bind_some,Option.some.injEq,
         ffi_result.FFIreturn.injEq] at h
  all_goals
    grind [→ open_ok, → trunc_ok, → close_ok, → read_ok, → write_ok, stays]

open basis_ffi
theorem replay (ls : List ffi.io_event) (x y : List mlstring × IO_fs)
    (h : extract_fs_with_numchars no_ext x ls = some y) : streams x.2 y.2 := by
  induction ls generalizing x with
  | nil =>
    simp [extract_fs_with_numchars] at h
    subst y; apply stays
  | cons e es ih =>
    cases e with
    | IO_event n c b =>
      cases n <;> simp only [extract_fs_with_numchars,no_ext] at h
      all_goals repeat' first | contradiction | apply ih x h | split at h
      exact streams_trans (fs_step (by assumption) (by assumption)) (ih _ h)


open ffi (ffiname oracle_result ExtCall SharedMem Oracle_return IO_event)
abbrev world := List mlstring × IO_fs
abbrev oracle := ffiname → world → List word8 → List word8 → oracle_result world

theorem zip_eq (a b : List word8) (h : LENGTH b = LENGTH a) :
    MAP Prod.fst (ZIP (a,b)) = a ∧ MAP Prod.snd (ZIP (a,b)) = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [LENGTH,ZIP,MAP]
  | cons x xs ih =>
    cases b with
    | nil => simp [LENGTH] at h
    | cons y ys =>
      obtain ⟨l,r⟩ := ih ys (Nat.succ.inj h)
      simp only [ZIP,MAP,List.map_cons,List.cons.injEq,true_and]
      exact ⟨l,r⟩

theorem event_ok (ext : oracle) (n : ffiname) (x y : world) (c b z : List word8)
    (h : basis_ffi_oracle ext n x c b = Oracle_return y z) (len : LENGTH z = LENGTH b) :
    extract_fs_with_numchars ext x [IO_event n c (ZIP (b,z))] = some y := by
  obtain ⟨l,r⟩ := zip_eq b z len
  cases n with
  | SharedMem op =>
    simp [basis_ffi_oracle] at h
    simp only [extract_fs_with_numchars,l,r,h,if_true]
  | ExtCall m =>
    by_cases hm : is_basis_ffi_name m
    · simp only [is_basis_ffi_name,IN,INSERT,EMPTY,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals
        simp +decide [basis_ffi_oracle,clFFI.ffi_get_arg_count,clFFI.ffi_get_arg_length,
          clFFI.ffi_get_arg,runtimeFFI.ffi_exit] at h
      all_goals
        simp +decide [extract_fs_with_numchars,l,r,fs_ffi_part,ALOOKUP,mlit,
          is_basis_ffi_name,IN,INSERT,EMPTY]
        repeat' first | split at h | cases h
        all_goals simp_all
        all_goals rename_i he; rw [← he.2.2]
    · simp only [is_basis_ffi_name,IN,INSERT,EMPTY,not_or] at hm
      simp [basis_ffi_oracle,hm] at h
      simp only [extract_fs_with_numchars,l,r,fs_ffi_part,ALOOKUP,mlit]
      simp [eq_comm (b := m),hm,h,is_basis_ffi_name,IN,INSERT,EMPTY]


open cfStore
open TextIOProof (STDIO IOFS)
open semanticPrimitives (state)
open cfHeapsBase (heap SPLIT3)

theorem has_stdio (fs : IO_fs) : cfMain.FFI_part_hprop (STDIO fs) :=
  cfMain.FFI_part_hprop_STAR _ _ (.inl (cfMain.FFI_part_hprop_SEP_EXISTS _
    (fun _ => TextIOProof.IOFS_FFI_part_hprop _)))

theorem split_sub {s a b : heap} (h : SPLIT s (a,b)) : SUBSET a s := by
  have e : UNION a b = s := h.1
  rw [← e]
  exact fun _ hx => Or.inl hx

theorem split3_sub {s a b c : heap} (h : SPLIT3 s (a,b,c)) : SUBSET a s := by
  rw [← h.1]
  exact fun _ hx => Or.inl (Or.inl hx)

theorem fs_lookup (x : world) (n : mlstring) (hn : n ∈ (mk_proj2 fs_ffi_part).1) :
    FLOOKUP (basis_proj1 x) n = some (fsFFI.encode x.2) := by
  simp only [mk_proj2,fs_ffi_part,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [basis_proj1,FLOOKUP,FUPDATE_LIST,FUPDATE,mk_proj1,APPEND,
      clFFI.cl_ffi_part,fs_ffi_part,runtimeFFI.runtime_ffi_part,mlit]

theorem heap_fs (st : state world) (fs : IO_fs) (h : heap)
    (hs : SUBSET h (st2heap (basis_proj1,basis_proj2) st)) (io : STDIO fs h) :
    ∃ ll, st.ffi.ffi_state.2 = {fs with numchars := ll} := by
  obtain ⟨⟨ll,io⟩,_⟩ := (star_cond ..).mp io
  obtain ⟨⟨u,v,split,⟨ev,hu⟩,_⟩,_⟩ := (star_cond ..).mp io
  have eq := ((star_cond ..).mp hu).1
  let f := {fs with numchars := ll}
  let ns := (mk_proj2 fs_ffi_part).1
  let part := FFI_part (fsFFI.encode f) (mk_ffi_next fs_ffi_part) ns ev
  have mem : u part := by rw [show u = INSERT part EMPTY from eq]; exact Or.inl rfl
  have hpart := hs _ (split_sub split _ mem)
  rcases hpart with hstore|hffi
  · exact False.elim ((FFI_part_NOT_IN_store2heap _ _ _ _ [] _).2.1 hstore)
  · unfold ffi2heap at hffi
    split at hffi
    · rcases hffi with bad|⟨s,a,n,e,he,_,_,_,look⟩
      · unfold part at bad; cases bad
      · change part = FFI_part s a n e at he
        simp only [part,heap_part.FFI_part.injEq] at he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        have hw : mlit "write" ∈ ns := by simp [ns,mk_proj2,fs_ffi_part]
        have hl := look _ hw
        rw [fs_lookup _ _ hw] at hl
        exact ⟨ll, (fsFFI.encode_11 ..).mp (Option.some.inj hl)⟩
    · rcases hffi with bad|bad
      · unfold part at bad; cases bad
      · exact False.elim bad

theorem finish_fs (ext : oracle) (cl : List mlstring) (fs : IO_fs) (st : state world)
    (g : IO_fs) (h : heap)
    (he : extract_fs_with_numchars ext (cl,fs) st.ffi.io_events = some st.ffi.ffi_state)
    (hs : SUBSET h (st2heap (basis_proj1,basis_proj2) st)) (io : STDIO g h) :
    extract_fs ext (cl,fs) st.ffi.io_events = some (IO_fs.numchars_fupd (K fs.numchars) g) := by
  obtain ⟨ll,e⟩ := heap_fs st g h hs io
  simp only [extract_fs,he,OPTION_MAP,Function.comp_apply,e]
  rfl


open clFFI (cl_ffi_part ffi_get_arg_count ffi_get_arg_length ffi_get_arg)
open runtimeFFI (runtime_ffi_part)
open cfFFIType (ffi)
open ffi (Oracle_final FFI_diverged)

theorem cl_lookup (x : world) (n : mlstring) (hn : n ∈ (mk_proj2 cl_ffi_part).1) :
    FLOOKUP (basis_proj1 x) n = some (clFFI.encode x.1) := by
  simp only [mk_proj2,cl_ffi_part,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;>
    simp +decide [basis_proj1,FLOOKUP,FUPDATE_LIST,FUPDATE,mk_proj1,APPEND,
      cl_ffi_part,fs_ffi_part,runtime_ffi_part,mlit]

theorem rt_lookup (x : world) (n : mlstring) (hn : n ∈ (mk_proj2 runtime_ffi_part).1) :
    FLOOKUP (basis_proj1 x) n = some (runtimeFFI.encode ()) := by
  simp [mk_proj2,runtime_ffi_part] at hn
  subst n
  simp [basis_proj1,FLOOKUP,FUPDATE_LIST,FUPDATE,mk_proj1,APPEND,runtime_ffi_part]

theorem apply_lookup {x : world} {n : mlstring} {s : ffi}
    (h : FLOOKUP (basis_proj1 x) n = some s) : FAPPLY (basis_proj1 x) n = s := by
  unfold FLOOKUP at h
  simp [FAPPLY,h]

theorem map_ext {a b : fmap mlstring ffi} (h : ∀ n, FLOOKUP a n = FLOOKUP b n) : a = b := by
  cases a; cases b
  congr
  exact funext h

theorem look_updates (ns : List mlstring) (a : fmap mlstring ffi) (s : ffi) (n : mlstring) :
    FLOOKUP (FUPDATE_LIST a (ns.map fun k => (k,s))) n =
      if n ∈ ns then some s else FLOOKUP a n := by
  induction ns generalizing a with
  | nil => simp [FUPDATE_LIST]
  | cons k ks ih =>
    change FLOOKUP (FUPDATE_LIST (FUPDATE a (k,s)) (ks.map fun v => (v,s))) n = _
    rw [ih]
    by_cases e : n ∈ ks <;> simp [e,FLOOKUP,FUPDATE]

theorem update_cl (x : world) (l : List mlstring) :
    FUPDATE_LIST (basis_proj1 x) ((mk_proj2 cl_ffi_part).1.map fun k => (k,clFFI.encode l)) =
      basis_proj1 (l,x.2) := by
  apply map_ext
  intro n
  rw [look_updates]
  split
  · exact (cl_lookup (l,x.2) n (by assumption)).symm
  · rename_i hn
    simp [mk_proj2,cl_ffi_part] at hn
    simp [basis_proj1,FLOOKUP,FUPDATE_LIST,FUPDATE,mk_proj1,APPEND,
      cl_ffi_part,fs_ffi_part,runtime_ffi_part,hn]

theorem update_fs (x : world) (s : IO_fs) :
    FUPDATE_LIST (basis_proj1 x) ((mk_proj2 fs_ffi_part).1.map fun k => (k,fsFFI.encode s)) =
      basis_proj1 (x.1,s) := by
  apply map_ext
  intro n
  rw [look_updates]
  split
  · exact (fs_lookup (x.1,s) n (by assumption)).symm
  · rename_i hn
    simp [mk_proj2,fs_ffi_part] at hn
    simp [basis_proj1,FLOOKUP,FUPDATE_LIST,FUPDATE,mk_proj1,APPEND,
      cl_ffi_part,fs_ffi_part,runtime_ffi_part,hn]

theorem fs_decode (s : IO_fs) : fsFFI.decode (fsFFI.encode s) = some s :=
  (HOL.Aux.specPick fun f : ffi → Option IO_fs => ∀ t, f (fsFFI.encode t) = some t).property
    fsFFI.encode_decode_exists s

theorem cl_decode (l : List mlstring) : clFFI.decode (clFFI.encode l) = some l :=
  Classical.epsilon_spec clFFI.encode_decode_exists l


theorem fs_total (conf bytes : List word8) (fs : IO_fs) :
    (ffi_open_in conf bytes fs = some FFIdiverge → False) ∧
      (ffi_open_out conf bytes fs = some FFIdiverge → False) ∧
        (ffi_read conf bytes fs = some FFIdiverge → False) ∧
          (ffi_close conf bytes fs = some FFIdiverge → False) ∧ (ffi_write conf bytes fs = some FFIdiverge → False) := by
  rcases bytes with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;>
    simp [ffi_open_in, ffi_open_out, ffi_read, ffi_close, ffi_write, OPTION_IGNORE_BIND,
      bind_some, choice_some]

theorem cl_total (conf bytes : List word8) (cls : List mlstring) :
    (ffi_get_arg_count conf bytes cls = some FFIdiverge → False) ∧
      (ffi_get_arg_length conf bytes cls = some FFIdiverge → False) ∧
        (ffi_get_arg conf bytes cls = some FFIdiverge → False) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [ffi_get_arg_count, ffi_get_arg_length, ffi_get_arg] at h <;>
    split at h <;> cases h

def agreement (x : world) (ns : List mlstring) (b : List word8) (o : oracle_result world) :
    Option (ffi_result ffi) → Prop
  | none => True
  | some FFIdiverge => o = Oracle_final FFI_diverged
  | some (FFIreturn z w) => z.length = b.length ∧ ∃ y,
      o = Oracle_return y z ∧ FUPDATE_LIST (basis_proj1 x) (ns.map fun k => (k,w)) = basis_proj1 y

theorem simulation (ext : oracle) (x : world) (c b : List word8) (m : mlstring)
    (ns : List mlstring) (u : ffi_next) (hm : (ns,u) ∈ basis_proj2) (hn : m ∈ ns) :
    agreement x ns b (basis_ffi_oracle ext (ExtCall m) x c b) (u m c b (FAPPLY (basis_proj1 x) m)) := by
  simp only [basis_proj2,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [apply_lookup (cl_lookup x m hn)]
    simp only [cl_ffi_part,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    obtain ⟨nd₁,nd₂,nd₃⟩ := cl_total c b x.1
    rcases hn with rfl|rfl|rfl
    all_goals
      simp +decide [cl_ffi_part,mk_ffi_next,ALOOKUP,mlit,basis_ffi_oracle,cl_decode]
    · cases h : ffi_get_arg_count c b x.1 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₁ h).elim
        | FFIreturn z l => exact ⟨clFFI.ffi_get_arg_count_length _ _ _ _ _ h, _, rfl, update_cl x l⟩
    · cases h : ffi_get_arg_length c b x.1 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₂ h).elim
        | FFIreturn z l => exact ⟨clFFI.ffi_get_arg_length_length _ _ _ _ _ h, _, rfl, update_cl x l⟩
    · cases h : ffi_get_arg c b x.1 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₃ h).elim
        | FFIreturn z l => exact ⟨clFFI.ffi_get_arg_length_thm _ _ _ _ _ h, _, rfl, update_cl x l⟩

  · rw [apply_lookup (fs_lookup x m hn)]
    simp only [fs_ffi_part,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    obtain ⟨nd₁,nd₂,nd₃,nd₅,nd₄⟩ := fs_total c b x.2
    rcases hn with rfl|rfl|rfl|rfl|rfl
    all_goals
      simp +decide [fs_ffi_part,mk_ffi_next,ALOOKUP,mlit,basis_ffi_oracle,fs_decode]
    · cases h : ffi_open_in c b x.2 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₁ h).elim
        | FFIreturn z l => exact ⟨fsFFIProps.ffi_open_in_length _ _ _ _ _ h, _, rfl, update_fs x l⟩
    · cases h : ffi_open_out c b x.2 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₂ h).elim
        | FFIreturn z l => exact ⟨fsFFIProps.ffi_open_out_length _ _ _ _ _ h, _, rfl, update_fs x l⟩
    · cases h : ffi_read c b x.2 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₃ h).elim
        | FFIreturn z l => exact ⟨fsFFIProps.ffi_read_length _ _ _ _ _ h, _, rfl, update_fs x l⟩
    · cases h : ffi_write c b x.2 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₄ h).elim
        | FFIreturn z l => exact ⟨fsFFIProps.ffi_write_length _ _ _ _ _ h, _, rfl, update_fs x l⟩
    · cases h : ffi_close c b x.2 with
      | none => trivial
      | some r =>
        cases r with
        | FFIdiverge => exact (nd₅ h).elim
        | FFIreturn z l => exact ⟨fsFFIProps.ffi_close_length _ _ _ _ _ h, _, rfl, update_fs x l⟩
  · rw [apply_lookup (rt_lookup x m hn)]
    simp [runtime_ffi_part] at hn
    subst m
    simp +decide [runtime_ffi_part,mk_ffi_next,ALOOKUP,mlit,basis_ffi_oracle,
      runtimeFFI.decode,runtimeFFI.ffi_exit,agreement,ffi_resultMAP]


def cl_cell (cl : List mlstring) : heap_part :=
  FFI_part (clFFI.encode cl) (mk_ffi_next cl_ffi_part) (mk_proj2 cl_ffi_part).1 []

def fs_cell (fs : IO_fs) : heap_part :=
  FFI_part (fsFFI.encode fs) (mk_ffi_next fs_ffi_part) (mk_proj2 fs_ffi_part).1 []

def rt_cell : heap_part :=
  FFI_part (runtimeFFI.encode ()) (mk_ffi_next runtime_ffi_part) (mk_proj2 runtime_ffi_part).1 []

theorem cl_fs_ne (cl : List mlstring) (fs : IO_fs) : cl_cell cl ≠ fs_cell fs := by
  intro he
  have hn := (heap_part.FFI_part.inj he).2.2.1
  have hl := congrArg List.length hn
  exact absurd hl (by decide)

theorem cl_rt_ne (cl : List mlstring) : cl_cell cl ≠ rt_cell := by
  intro he
  have hn := (heap_part.FFI_part.inj he).2.2.1
  have hl := congrArg List.length hn
  exact absurd hl (by decide)

theorem fs_rt_ne (fs : IO_fs) : fs_cell fs ≠ rt_cell := by
  intro he
  have hn := (heap_part.FFI_part.inj he).2.2.1
  have hl := congrArg List.length hn
  exact absurd hl (by decide)

theorem init_cells (ext : oracle) (cl : List mlstring) (fs : IO_fs)
    (ok : parts_ok (basis_ffi ext cl fs) (basis_proj1,basis_proj2)) :
    let h := ffi2heap (basis_proj1,basis_proj2) (basis_ffi ext cl fs)
    h (cl_cell cl) ∧ h (fs_cell fs) ∧ h rt_cell := by
  simp only [ffi2heap,if_pos ok]
  exact ⟨Or.inr ⟨_,_,_,_,rfl,.head _,by simp [mk_proj2,cl_ffi_part],rfl,cl_lookup (cl,fs)⟩,
    Or.inr ⟨_,_,_,_,rfl,.tail _ (.head _),by simp [mk_proj2,fs_ffi_part],rfl,fs_lookup (cl,fs)⟩,
    Or.inr ⟨_,_,_,_,rfl,.tail _ (.tail _ (.head _)),by simp [mk_proj2,runtime_ffi_part],rfl,rt_lookup (cl,fs)⟩⟩

open CommandLineProof (COMMANDLINE wfcl)
open semanticPrimitives (W8array)

theorem base_heap (st : state world) (ext : oracle) (cl : List mlstring) (fs : IO_fs)
    (a b : List word8) (tail : List (semanticPrimitives.store_v semanticPrimitives.v))
    (p : heap → Prop) (other : heap)
    (ok : parts_ok (basis_ffi ext cl fs) (basis_proj1,basis_proj2))
    (ffi_eq : st.ffi = basis_ffi ext cl fs) (wc : wfcl cl)
    (refs : st.refs = W8array a :: W8array b :: tail)
    (io : STDIO fs (UNION (INSERT (fs_cell fs) EMPTY) (INSERT (Mem 1 (W8array b)) EMPTY)))
    (hp : p other) (sub : SUBSET other (st2heap (basis_proj1,basis_proj2) st))
    (noc : ¬other (cl_cell cl)) (nof : ¬other (fs_cell fs)) (nom : ¬other (Mem 1 (W8array b))) :
    ∃ t, SUBSET t (st2heap (basis_proj1,basis_proj2) st) ∧ STAR (STAR (COMMANDLINE cl) (STDIO fs)) p t := by
  let cmd := INSERT (cl_cell cl) EMPTY
  let files := UNION (INSERT (fs_cell fs) EMPTY) (INSERT (Mem 1 (W8array b)) EMPTY)
  have cmd_ok : COMMANDLINE cl cmd := by
    apply (star_cond ..).mpr
    refine ⟨⟨[], (star_cond ..).mpr ⟨rfl,?_⟩⟩,wc⟩
    simp [cl_ffi_part,mlit,lit]
  have cf := cl_fs_ne cl fs
  have cm : cl_cell cl ≠ Mem 1 (W8array b) := by unfold cl_cell; intro h; cases h
  refine ⟨UNION (UNION cmd files) other, ?_, UNION cmd files, other, ⟨rfl,?_⟩,
    ⟨cmd, files, ⟨rfl,?_⟩,cmd_ok,io⟩,hp⟩
  · intro x hx
    obtain ⟨hc,hf,_⟩ := init_cells ext cl fs ok
    rcases hx with hx | hx
    · unfold st2heap
      rw [ffi_eq,refs]
      simp only [cmd,files,UNION,INSERT,EMPTY,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact Or.inr hc
      · exact Or.inr hf
      · exact Or.inl (Or.inr (Or.inl rfl))
    · exact sub x hx
  · funext x
    simp [INTER,cmd,files,UNION,INSERT,EMPTY]
    grind
  · funext x
    simp [INTER,cmd,files,UNION,INSERT,EMPTY]
    grind

end Aux.M16PartQ

namespace basis_ffi
open Aux.M16PartQ
open HOL
open CharProg (some_chars_vector_refs)
open CommandLineProof (COMMANDLINE wfcl)
open DoubleProg (flt_max_refs maxulp_refs neginf64_refs posinf64_refs posmin64_refs poszero64_refs twicemaxulp_refs)
open IntProg (exp_for_dec_enc_refs maxsmall_dec_refs padlen_dec_refs)
open MapProg (empty_refs)
open PrettyPrinterProg (pp_fun_refs)
open RuntimeProof (RUNTIME)
open SetProg (empty_1_refs)
open TextIOProg (TextIOProg_st_9 iobuff_loc raw_stdin_refs stderr_refs stdout_refs)
open TextIOProof (IOFS STDIO)
open ast (App Con Dlet Ident NoLocs Opapp Pcon dec exp locs op pat)
open cfFFIType (ffi)
open cfHeapsBase (FFI_part FFIdiverge FFIreturn Mem ffi_result heap_part mk_ffi_next)
open cfStore (parts_ok st2heap store2heap_aux)
open clFFI (cl_ffi_part ffi_get_arg ffi_get_arg_count ffi_get_arg_length)
open evaluateProps (call_FFI_rel)
open evaluate_dec (semantics_dec_list)
open ffi (ExtCall FFI_diverged FFI_outcome Final_event Oracle_final Oracle_return SharedMem Success Terminate behaviour ffi_outcome ffi_state ffiname final_event io_event oracle_result outcome shmem_op)
open fsFFI (IO_fs UStream ffi_close ffi_open_in ffi_open_out ffi_read ffi_write fs_ffi_part inode mode)
open fsFFIProps (STD_streams wfFS)
open ml_prog (Decls init_env init_state lookup_var)
open mlstring (implode mlstring)
open runtimeFFI (ffi_exit runtime_ffi_part)
open semanticPrimitives (Loc W8array sem_env source_eval_state state store_v v)
open semanticsProps (sem_satisfies)
open set_sep (SPLIT STAR)

/- HOL4: ¬is_basis_ffi_name nm ⇒ basis_ffi_oracle ext (ExtCall nm) st conf bs = ext (ExtCall nm) st conf bs -/
theorem basis_ffi_oracle_ext (nm : mlstring) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : List mlstring × IO_fs) (conf : List (word (Fin 8))) (bs : List (word (Fin 8))) :
    ¬is_basis_ffi_name nm → basis_ffi_oracle ext (ExtCall nm) st conf bs = ext (ExtCall nm) st conf bs := by
  intro h
  simp only [is_basis_ffi_name, IN, INSERT, EMPTY, not_or] at h
  simp [basis_ffi_oracle, h]

/- HOL4: basis_ffi_oracle ext (SharedMem sop) st conf bs = ext (SharedMem sop) st conf bs -/
theorem basis_ffi_oracle_SharedMem (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (sop : shmem_op) (st : List mlstring × IO_fs) (conf : List (word (Fin 8))) (bs : List (word (Fin 8))) :
    basis_ffi_oracle ext (SharedMem sop) st conf bs = ext (SharedMem sop) st conf bs := by
  simp [basis_ffi_oracle]

/- HOL4: is_basis_ffi_name nm ⇒ basis_ffi_oracle ext (ExtCall nm) st conf bs = basis_ffi_oracle ext' (ExtCall nm) st conf bs -/
theorem basis_ffi_oracle_is_basis_ffi_name (nm : mlstring) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : List mlstring × IO_fs) (conf : List (word (Fin 8))) (bs : List (word (Fin 8))) (ext' : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) :
    is_basis_ffi_name nm → basis_ffi_oracle ext (ExtCall nm) st conf bs = basis_ffi_oracle ext' (ExtCall nm) st conf bs := by
  intro h
  simp only [is_basis_ffi_name, IN, INSERT, EMPTY, or_false] at h
  unfold basis_ffi_oracle
  simp only [ffi.ffiname.ExtCall.injEq]
  repeat' first | rfl | split <;> first | rfl | skip
  grind

/- HOL4: (basis_proj1 ffi)⟨«write»⟩ = encode (SND ffi) -/
theorem basis_proj1_write (ffi : List mlstring × IO_fs) :
    FAPPLY (basis_proj1 ffi) (implode (lit "write")) = fsFFI.encode (Prod.snd ffi) := by
  simp +decide [basis_proj1, FAPPLY, FUPDATE_LIST, FUPDATE, cfHeapsBase.mk_proj1, APPEND,
    cl_ffi_part, fs_ffi_part, runtime_ffi_part, mlstring.mlit]

/- HOL4: ∀xs ys ext st.
    extract_fs_with_numchars ext st (xs ++ ys) =
    case extract_fs_with_numchars ext st xs of NONE => NONE | SOME st' => extract_fs_with_numchars ext st' ys -/
theorem extract_fs_with_numchars_APPEND (xs : List io_event) (ys : List io_event) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : List mlstring × IO_fs) :
    extract_fs_with_numchars ext st (APPEND xs ys) =
      match extract_fs_with_numchars ext st xs with
      | none => none
      | some st' => extract_fs_with_numchars ext st' ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | IO_event n c b =>
      cases n <;> simp only [APPEND, List.cons_append, extract_fs_with_numchars]
      all_goals repeat' first | rfl | apply ih | split

/- HOL4: ∀ls cls fs cls' fs' off.
    extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') ∧ ALOOKUP fs'.infds fd = SOME (UStream nm,md,off) ⇒
    ∃off'.
      ALOOKUP fs.infds fd = SOME (UStream nm,md,off') ∧ off' ≤ off ∧
      ∀content.
        ALOOKUP fs.inode_tbl (UStream nm) = SOME content ∧ off' = STRLEN content ∧
        (∀fd' md' off'. ALOOKUP fs.infds fd' = SOME (UStream nm,md',off') ⇒ fd = fd') ⇒
        ∃written. ALOOKUP fs'.inode_tbl (UStream nm) = SOME (STRCAT content written) ∧ off = off' + STRLEN written -/
theorem extract_fs_with_numchars_keeps_iostreams (fd : Nat) (nm : mlstring) (md : mode) (ls : List io_event) (cls : List mlstring) (fs : IO_fs) (cls' : List mlstring) (fs' : IO_fs) (off : Nat) :
    extract_fs_with_numchars no_ext (cls, fs) ls = some (cls', fs') ∧
        ALOOKUP (IO_fs.infds fs') fd = some (UStream nm, md, off) →
      ∃ off',
        ALOOKUP (IO_fs.infds fs) fd = some (UStream nm, md, off') ∧
          off' ≤ off ∧
            ∀ (content : List char),
              (ALOOKUP (IO_fs.inode_tbl fs) (UStream nm) = some content ∧
                  off' = LENGTH content ∧
                    ∀ (fd' : Nat) (md' : mode) (off' : Nat),
                      ALOOKUP (IO_fs.infds fs) fd' = some (UStream nm, md', off') → fd = fd') →
                ∃ written,
                  ALOOKUP (IO_fs.inode_tbl fs') (UStream nm) = some (APPEND content written) ∧ off = off' + LENGTH written := by
  rintro ⟨h,a⟩
  exact replay ls _ _ h fd nm md off a

/- HOL4: ∀ls cls fs cls' fs' fd nm off.
    extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') ∧
    (∀fd off. ALOOKUP fs.infds fd ≠ SOME (UStream nm,md,off)) ⇒
    ALOOKUP fs'.infds fd ≠ SOME (UStream nm,md,off) -/
theorem extract_fs_with_numchars_closes_iostreams (md : mode) (ls : List io_event) (cls : List mlstring) (fs : IO_fs) (cls' : List mlstring) (fs' : IO_fs) (fd : Nat) (nm : mlstring) (off : Nat) :
    (extract_fs_with_numchars no_ext (cls, fs) ls = some (cls', fs') ∧
        ∀ (fd off : Nat), ¬ALOOKUP (IO_fs.infds fs) fd = some (UStream nm, md, off)) →
      ¬ALOOKUP (IO_fs.infds fs') fd = some (UStream nm, md, off) := by
  rintro ⟨h,hn⟩ a
  obtain ⟨p,hp,_⟩ := extract_fs_with_numchars_keeps_iostreams fd nm md ls cls fs cls' fs' off ⟨h,a⟩
  exact hn fd p hp

/- HOL4: ∀st0 ext st st'.
    call_FFI_rel꙳ st st' ⇒
    st.oracle = basis_ffi_oracle ext ⇒
    extract_fs_with_numchars ext st0 st.io_events = SOME st.ffi_state ⇒
    extract_fs_with_numchars ext st0 st'.io_events = SOME st'.ffi_state -/
theorem RTC_call_FFI_rel_IMP_basis_events (st0 : List mlstring × IO_fs) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : ffi_state (List mlstring × IO_fs)) (st' : ffi_state (List mlstring × IO_fs)) :
    RTC call_FFI_rel st st' →
      ffi_state.oracle st = basis_ffi_oracle ext →
        extract_fs_with_numchars ext st0 (ffi_state.io_events st) = some (ffi_state.ffi_state st) →
          extract_fs_with_numchars ext st0 (ffi_state.io_events st') = some (ffi_state.ffi_state st') := by
  intro hr
  induction hr with
  | refl => exact fun _ h => h
  | step x y z step _ ih =>
    intro ho he
    apply ih ((evaluateProps.call_FFI_rel_consts x y step).trans ho)
    obtain ⟨n,c,b,t,h⟩ := step
    unfold ffi.call_FFI at h
    rw [ho] at h
    split at h
    · split at h
      · rename_i s a hor
        split at h
        · rename_i hl
          have app := extract_fs_with_numchars_APPEND x.io_events [ffi.IO_event n c (ZIP (b,a))] ext st0
          rw [he] at app
          cases h
          refine app.trans ?_
          exact event_ok ext n _ _ _ _ _ hor hl
        · cases h
      · cases h
    · cases h; exact he

/- HOL4: extract_fs_with_numchars ext (basis_ffi ext cls fs).ffi_state (basis_ffi ext cls fs).io_events =
  SOME (basis_ffi ext cls fs).ffi_state -/
theorem extract_fs_basis_ffi (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cls : List mlstring) (fs : IO_fs) :
    extract_fs_with_numchars ext (ffi_state.ffi_state (basis_ffi ext cls fs))
        (ffi_state.io_events (basis_ffi ext cls fs)) =
      some (ffi_state.ffi_state (basis_ffi ext cls fs)) := by
  rfl

/- HOL4: A s1 ∧ B s2 ⇒ DISJOINT s1 s2 ⇒ (A * B) (s1 ∪ s2) -/
theorem append_hprop {α : Type} (A : (α → Prop) → Prop) (s1 : α → Prop) (B : (α → Prop) → Prop) (s2 : α → Prop) :
    A s1 ∧ B s2 → DISJOINT s1 s2 → STAR A B (UNION s1 s2) := by
  exact fun h hd => ⟨s1, s2, ⟨rfl, hd⟩, h⟩

/- HOL4:  [..]
IOFS fs
    ({FFI_part (encode fs) (mk_ffi_next fs_ffi_part) (MAP FST (SND (SND fs_ffi_part))) events} ∪ {Mem 1 (W8array v)}) -/
theorem IOFS_precond (fs : IO_fs) (v : List (word (Fin 8))) (events : List io_event) :
    wfFS fs →
      LENGTH v ≥ 2052 →
        IOFS fs
          (UNION
            (INSERT
              (FFI_part (fsFFI.encode fs) (mk_ffi_next fs_ffi_part) (MAP Prod.fst (Prod.snd (Prod.snd fs_ffi_part)))
                events)
              EMPTY)
            (INSERT (Mem 1 (W8array v)) EMPTY)) := by
  intro hw hl
  apply (star_cond ..).mpr
  refine ⟨⟨_, _, ⟨rfl, ?_⟩, ⟨events, (star_cond ..).mpr ⟨rfl, ?_⟩⟩,
    ⟨v, (star_cond ..).mpr ⟨⟨1, (cond_star ..).mpr ⟨rfl, rfl⟩⟩, hl⟩⟩⟩, hw⟩
  · funext x
    simp [INTER, EMPTY]
    grind
  · simp [fs_ffi_part, mlstring.mlit, lit]

/- HOL4:  [...]
STDIO fs
    ({FFI_part (encode fs) (mk_ffi_next fs_ffi_part) (MAP FST (SND (SND fs_ffi_part))) events} ∪ {Mem 1 (W8array v)}) -/
theorem STDIO_precond (fs : IO_fs) (v : List (word (Fin 8))) (events : List io_event) :
    STD_streams fs →
      wfFS fs →
        LENGTH v ≥ 2052 →
          STDIO fs
            (UNION
              (INSERT
                (FFI_part (fsFFI.encode fs) (mk_ffi_next fs_ffi_part) (MAP Prod.fst (Prod.snd (Prod.snd fs_ffi_part)))
                  events)
                EMPTY)
              (INSERT (Mem 1 (W8array v)) EMPTY)) := by
  exact fun hs hw hl => (star_cond ..).mpr ⟨⟨fs.numchars, IOFS_precond fs v events hw hl⟩, hs⟩

/- HOL4: RUNTIME {FFI_part (encode ()) (mk_ffi_next runtime_ffi_part) (MAP FST (SND (SND runtime_ffi_part))) events} -/
theorem RUNTIME_precond (events : List io_event) :
    RUNTIME
      (INSERT
        (FFI_part (runtimeFFI.encode ()) (mk_ffi_next runtime_ffi_part)
          (MAP Prod.fst (Prod.snd (Prod.snd runtime_ffi_part))) events)
        EMPTY) := by
  exact ⟨events, (star_cond ..).mpr ⟨rfl, by simp [runtime_ffi_part, mlstring.mlit, lit]⟩⟩

/- HOL4: sem_satisfies s P ⇒ (∀behavior. P behavior ⇒ Q behavior) ⇒ sem_satisfies s Q -/
theorem sem_satisfies_imp (s : behaviour → Prop) (P : behaviour → Prop) (Q : behaviour → Prop) :
    sem_satisfies s P → (∀ (behavior : behaviour), P behavior → Q behavior) → sem_satisfies s Q := by
  exact fun h pq => ⟨h.1, fun b hb => pq b (h.2 b hb)⟩

/- HOL4: ∀fname fv.
    Decls env1 (init_state (basis_ffi ext cl fs) with eval_state := es) prog env2 st2 ⇒
    lookup_var fname env2 = SOME fv ⇒
    whole_prog_spec2 fv cl fs sprop Q ⇒
    (∃h1 h2.
       SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) ∧
       (COMMANDLINE cl * STDIO fs * case sprop of NONE => &T | SOME Q => Q) h1) ⇒
    sem_satisfies
      (semantics_dec_list (init_state (basis_ffi ext cl fs) with eval_state := es) env1
         (SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []])) prog))
      (λbehavior.
         ∃io_events fs'. behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME fs' ∧ Q fs') -/
theorem whole_prog_spec2_semantics_prog (env1 : sem_env v) (es : Option source_eval_state) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) (prog : List dec) (env2 : sem_env v) (st2 : state (List mlstring × IO_fs)) (sprop : Option ((heap_part → Prop) → Prop)) (Q : IO_fs → Prop) (fname : mlstring) (fv : v) :
    Decls env1 { init_state (basis_ffi ext cl fs) with eval_state := es } prog env2 st2 →
      lookup_var fname env2 = some fv →
        whole_prog_spec2 fv cl fs sprop Q →
          (∃ h1 h2,
              SPLIT (st2heap (basis_proj1, basis_proj2) st2) (h1, h2) ∧
                STAR (STAR (COMMANDLINE cl) (STDIO fs))
                  (match sprop with
                  | none => set_sep.cond True
                  | some Q => Q)
                  h1) →
            sem_satisfies
              (semantics_dec_list { init_state (basis_ffi ext cl fs) with eval_state := es } env1
                (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short fname), Con none []])) prog))
              fun behavior =>
              ∃ io_events fs',
                behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some fs' ∧ Q fs' := by
  rintro decs lk spec ⟨h,k,split⟩
  refine sem_satisfies_imp _ _ _ (cfMain.call_main_thm2 _ _ _ _ _ _ _ basis_proj1 basis_proj2 _
    (set_sep.SEP_EXISTS fun g => STAR (STDIO g) (set_sep.cond (Q (IO_fs.numchars_fupd (K fs.numchars) g)))) h k decs lk spec (cfMain.FFI_part_hprop_SEP_EXISTS _ (fun g =>
      cfMain.FFI_part_hprop_STAR _ _ (.inl (has_stdio g)))) split) ?_
  rintro b ⟨st,hb,⟨a,d,hs,io⟩,rtc⟩
  have he := RTC_call_FFI_rel_IMP_basis_events (cl,fs) ext (basis_ffi ext cl fs) st.ffi rtc rfl rfl
  obtain ⟨g,io⟩ := io
  obtain ⟨hg,hq⟩ := (star_cond ..).mp io
  exact ⟨_,_,hb,finish_fs ext cl fs st g a he (split3_sub hs) hg,hq⟩

/- HOL4: ∀fname fv.
    Decls env1 (init_state (basis_ffi ext cl fs) with eval_state := es) prog env2 st2 ⇒
    lookup_var fname env2 = SOME fv ⇒
    whole_prog_spec fv cl fs sprop Q ⇒
    (∃h1 h2.
       SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) ∧
       (COMMANDLINE cl * STDIO fs * case sprop of NONE => &T | SOME Q => Q) h1) ⇒
    sem_satisfies
      (semantics_dec_list (init_state (basis_ffi ext cl fs) with eval_state := es) env1
         (SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []])) prog))
      (λbehavior.
         ∃io_events fs'. behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME fs' ∧ Q fs') -/
theorem whole_prog_spec_semantics_prog (env1 : sem_env v) (es : Option source_eval_state) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) (prog : List dec) (env2 : sem_env v) (st2 : state (List mlstring × IO_fs)) (sprop : Option ((heap_part → Prop) → Prop)) (Q : IO_fs → Prop) (fname : mlstring) (fv : v) :
    Decls env1 { init_state (basis_ffi ext cl fs) with eval_state := es } prog env2 st2 →
      lookup_var fname env2 = some fv →
        whole_prog_spec fv cl fs sprop Q →
          (∃ h1 h2,
              SPLIT (st2heap (basis_proj1, basis_proj2) st2) (h1, h2) ∧
                STAR (STAR (COMMANDLINE cl) (STDIO fs))
                  (match sprop with
                  | none => set_sep.cond True
                  | some Q => Q)
                  h1) →
            sem_satisfies
              (semantics_dec_list { init_state (basis_ffi ext cl fs) with eval_state := es } env1
                (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short fname), Con none []])) prog))
              fun behavior =>
              ∃ io_events fs',
                behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some fs' ∧ Q fs' := by
  rintro decs lk ⟨g,spec,hq⟩ ⟨h,k,split⟩
  refine sem_satisfies_imp _ _ _ (cfMain.call_main_thm2 _ _ _ _ _ _ _ basis_proj1 basis_proj2 _
    (STDIO g) h k decs lk spec (has_stdio g) split) ?_
  rintro b ⟨st,hb,⟨a,d,hs,io⟩,rtc⟩
  have he := RTC_call_FFI_rel_IMP_basis_events (cl,fs) ext (basis_ffi ext cl fs) st.ffi rtc rfl rfl
  exact ⟨_,_,hb,finish_fs ext cl fs st g a he (split3_sub hs) io,hq⟩

/- HOL4: ∀fname fv.
    Decls env1 (init_state (basis_ffi ext cl fs) with eval_state := es) prog env2 st2 ⇒
    lookup_var fname env2 = SOME fv ⇒
    whole_prog_ffidiv_spec fv cl fs Q ⇒
    (∃h1 h2. SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) ∧ (COMMANDLINE cl * STDIO fs * RUNTIME) h1) ⇒
    sem_satisfies
      (semantics_dec_list (init_state (basis_ffi ext cl fs) with eval_state := es) env1
         (SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []])) prog))
      (λbehavior.
         ∃io_events fs' n c b.
           behavior = Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events ∧
           extract_fs ext (cl,fs) io_events = SOME fs' ∧ Q n c b fs') -/
theorem whole_prog_spec_semantics_prog_ffidiv (env1 : sem_env v) (es : Option source_eval_state) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) (prog : List dec) (env2 : sem_env v) (st2 : state (List mlstring × IO_fs)) (Q : mlstring → List (word (Fin 8)) → List (word (Fin 8)) → IO_fs → Prop) (fname : mlstring) (fv : v) :
    Decls env1 { init_state (basis_ffi ext cl fs) with eval_state := es } prog env2 st2 →
      lookup_var fname env2 = some fv →
        whole_prog_ffidiv_spec fv cl fs Q →
          (∃ h1 h2,
              SPLIT (st2heap (basis_proj1, basis_proj2) st2) (h1, h2) ∧
                STAR (STAR (COMMANDLINE cl) (STDIO fs)) RUNTIME h1) →
            sem_satisfies
              (semantics_dec_list { init_state (basis_ffi ext cl fs) with eval_state := es } env1
                (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short fname), Con none []])) prog))
              fun behavior =>
              ∃ io_events fs' n c b,
                behavior = Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events ∧
                  extract_fs ext (cl, fs) io_events = some fs' ∧ Q n c b fs' := by
  rintro decs lk ⟨g,n,c,t,spec,hq⟩ ⟨h,k,split⟩
  refine sem_satisfies_imp _ _ _ (cfMain.call_main_thm2_ffidiv _ _ _ _ _ _ _ basis_proj1 basis_proj2 _
    (fun m u v => STAR (STAR (STDIO g) RUNTIME) (set_sep.cond (m = n ∧ u = c ∧ v = t)))
    h k decs lk spec split) ?_
  rintro b ⟨st,m,u,v,hb,⟨a,d,hs,io⟩,rtc⟩
  have he := RTC_call_FFI_rel_IMP_basis_events (cl,fs) ext (basis_ffi ext cl fs) st.ffi rtc rfl rfl
  obtain ⟨⟨p,q,sp,hg,_⟩,rfl,rfl,rfl⟩ := (star_cond ..).mp io
  exact ⟨_,_,_,_,_,hb,finish_fs ext cl fs st g p he
    (fun x hx => split3_sub hs x (split_sub sp x hx)) hg,hq⟩

/- HOL4: (ffi_write conf bytes fs = SOME (FFIreturn bytes' fs') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_read conf bytes fs = SOME (FFIreturn bytes' fs') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_close conf bytes fs = SOME (FFIreturn bytes' fs') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_get_arg_count conf bytes args = SOME (FFIreturn bytes' args') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_get_arg_length conf bytes args = SOME (FFIreturn bytes' args') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_get_arg conf bytes args = SOME (FFIreturn bytes' args') ⇒ LENGTH bytes' = LENGTH bytes) ∧
  (ffi_exit conf bytes u = SOME (FFIreturn bytes' args') ⇒ LENGTH bytes' = LENGTH bytes) -/
theorem basis_ffi_length_thms {α : Type} (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) (bytes' : List (word (Fin 8))) (fs' : IO_fs) (args : List α) (args' : List α) :
    ∀ (args_1 args'_1 : List mlstring) (u args'_2 : Unit),
      (ffi_write conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes) ∧
        (ffi_read conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes) ∧
          (ffi_open_in conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes) ∧
            (ffi_open_out conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes) ∧
              (ffi_close conf bytes fs = some (FFIreturn bytes' fs') → LENGTH bytes' = LENGTH bytes) ∧
                (ffi_get_arg_count conf bytes args = some (FFIreturn bytes' args') → LENGTH bytes' = LENGTH bytes) ∧
                  (ffi_get_arg_length conf bytes args_1 = some (FFIreturn bytes' args'_1) →
                      LENGTH bytes' = LENGTH bytes) ∧
                    (ffi_get_arg conf bytes args_1 = some (FFIreturn bytes' args'_1) → LENGTH bytes' = LENGTH bytes) ∧
                      (ffi_exit conf bytes u = some (FFIreturn bytes' args'_2) → LENGTH bytes' = LENGTH bytes) := by
  intro a a' u u'
  exact ⟨fsFFIProps.ffi_write_length _ _ _ _ _, fsFFIProps.ffi_read_length _ _ _ _ _,
    fsFFIProps.ffi_open_in_length _ _ _ _ _, fsFFIProps.ffi_open_out_length _ _ _ _ _, fsFFIProps.ffi_close_length _ _ _ _ _,
    clFFI.ffi_get_arg_count_length _ _ _ _ _, clFFI.ffi_get_arg_length_length _ _ _ _ _, clFFI.ffi_get_arg_length_thm _ _ _ _ _,
    runtimeFFI.ffi_exit_length _ _ _ _ _⟩

/- HOL4: fs_ffi_part =
  (encode,decode,
   [(«open_in»,ffi_open_in); («open_out»,ffi_open_out); («read»,ffi_read); («write»,ffi_write); («close»,ffi_close)]) ∧
  cl_ffi_part =
  (encode,decode,[(«get_arg_count»,ffi_get_arg_count); («get_arg_length»,ffi_get_arg_length); («get_arg»,ffi_get_arg)]) ∧
  runtime_ffi_part = (encode,decode,[(«exit»,ffi_exit)]) -/
theorem basis_ffi_part_defs :
    fs_ffi_part =
        (fsFFI.encode, fsFFI.decode,
          [(implode (lit "open_in"), ffi_open_in), (implode (lit "open_out"), ffi_open_out),
            (implode (lit "read"), ffi_read), (implode (lit "write"), ffi_write), (implode (lit "close"), ffi_close)]) ∧
      cl_ffi_part =
          (clFFI.encode, clFFI.decode,
            [(implode (lit "get_arg_count"), ffi_get_arg_count), (implode (lit "get_arg_length"), ffi_get_arg_length),
              (implode (lit "get_arg"), ffi_get_arg)]) ∧
        runtime_ffi_part = (runtimeFFI.encode, runtimeFFI.decode, [(implode (lit "exit"), ffi_exit)]) := by
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: ∀st.
    st.ffi.oracle = basis_ffi_oracle ext ∧ MEM (ns,u) basis_proj2 ∧ MEM m ns ∧
    u m conf bytes (basis_proj1 x)⟨m⟩ = SOME (FFIreturn new_bytes w) ⇒
    ∃y. st.ffi.oracle (ExtCall m) x conf bytes = Oracle_return y new_bytes ∧
        basis_proj1 x |++ MAP (λn. (n,w)) ns = basis_proj1 y -/
theorem oracle_parts (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (ns : List mlstring) (u : mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)) (m : mlstring) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (x : List mlstring × IO_fs) (new_bytes : List (word (Fin 8))) (w : ffi) (st : state (List mlstring × IO_fs)) :
    ffi_state.oracle (state.ffi st) = basis_ffi_oracle ext ∧
        MEM (ns, u) basis_proj2 ∧
          MEM m ns ∧ u m conf bytes (FAPPLY (basis_proj1 x) m) = some (FFIreturn new_bytes w) →
      ∃ y,
        ffi_state.oracle (state.ffi st) (ExtCall m) x conf bytes = Oracle_return y new_bytes ∧
          FUPDATE_LIST (basis_proj1 x) (MAP (fun n => (n, w)) ns) = basis_proj1 y := by
  rintro ⟨ho,hp,hn,hr⟩
  rw [ho]
  have h := simulation ext x conf bytes m ns u hp hn
  rw [hr] at h
  exact h.2

/- HOL4: (ffi_open_in conf bytes fs = SOME FFIdiverge ⇒ F) ∧ (ffi_open_out conf bytes fs = SOME FFIdiverge ⇒ F) ∧
  (ffi_read conf bytes fs = SOME FFIdiverge ⇒ F) ∧ (ffi_close conf bytes fs = SOME FFIdiverge ⇒ F) ∧
  (ffi_write conf bytes fs = SOME FFIdiverge ⇒ F) -/
theorem fs_ffi_no_ffi_div (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (fs : IO_fs) :
    (ffi_open_in conf bytes fs = some FFIdiverge → False) ∧
      (ffi_open_out conf bytes fs = some FFIdiverge → False) ∧
        (ffi_read conf bytes fs = some FFIdiverge → False) ∧
          (ffi_close conf bytes fs = some FFIdiverge → False) ∧ (ffi_write conf bytes fs = some FFIdiverge → False) := by
  exact fs_total conf bytes fs

/- HOL4: (ffi_get_arg_count conf bytes cls = SOME FFIdiverge ⇒ F) ∧ (ffi_get_arg_length conf bytes cls = SOME FFIdiverge ⇒ F) ∧
  (ffi_get_arg conf bytes cls = SOME FFIdiverge ⇒ F) -/
theorem cl_ffi_no_ffi_div (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (cls : List mlstring) :
    (ffi_get_arg_count conf bytes cls = some FFIdiverge → False) ∧
      (ffi_get_arg_length conf bytes cls = some FFIdiverge → False) ∧
        (ffi_get_arg conf bytes cls = some FFIdiverge → False) := by
  exact cl_total conf bytes cls

/- HOL4: ∀st.
    st.ffi.oracle = basis_ffi_oracle ext ∧ MEM (ns,u) basis_proj2 ∧ MEM m ns ∧
    u m conf bytes (basis_proj1 x)⟨m⟩ = SOME FFIdiverge ⇒
    st.ffi.oracle (ExtCall m) x conf bytes = Oracle_final FFI_diverged -/
theorem oracle_parts_div (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (ns : List mlstring) (u : mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)) (m : mlstring) (conf : List (word (Fin 8))) (bytes : List (word (Fin 8))) (x : List mlstring × IO_fs) (st : state (List mlstring × IO_fs)) :
    ffi_state.oracle (state.ffi st) = basis_ffi_oracle ext ∧
        MEM (ns, u) basis_proj2 ∧
          MEM m ns ∧ u m conf bytes (FAPPLY (basis_proj1 x) m) = some FFIdiverge →
      ffi_state.oracle (state.ffi st) (ExtCall m) x conf bytes = Oracle_final FFI_diverged := by
  rintro ⟨ho,hp,hn,hr⟩
  rw [ho]
  have h := simulation ext x conf bytes m ns u hp hn
  rw [hr] at h
  exact h

/- HOL4: parts_ok (TextIOProg_st_9 (basis_ffi ext cls fs,po)).ffi (basis_proj1,basis_proj2) -/
theorem parts_ok_basis_st (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cls : List mlstring) (fs : IO_fs) (po : Nat → Nat → Prop) :
    parts_ok (state.ffi (TextIOProg_st_9 (basis_ffi ext cls fs, po))) (basis_proj1, basis_proj2) := by
  change parts_ok (basis_ffi ext cls fs) (basis_proj1,basis_proj2)
  refine ⟨?_,by exact True.intro,?_,?_,?_⟩
  · simp +decide [basis_proj2,cfHeapsBase.mk_proj2,cl_ffi_part,fs_ffi_part,runtime_ffi_part,ALL_DISTINCT,mlstring.mlit]
  · intro ns u hu
    simp only [basis_proj2,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,cl_lookup (cls,fs)⟩
    · exact ⟨_,fs_lookup (cls,fs)⟩
    · exact ⟨_,rt_lookup (cls,fs)⟩
  · rintro x c b m ns u ⟨hp,hn,hr⟩
    have h := simulation ext x c b m ns u hp hn
    rw [hr] at h
    exact h
  · rintro x c b w z m ns u ⟨hp,hn,hr⟩
    have h := simulation ext x c b m ns u hp hn
    rw [hr] at h
    exact h

/- HOL4: (A * B) s ∧ s ⊆ C ⇒ ∃h1 h2. SPLIT C (h1,h2) ∧ (A * B) h1 -/
theorem SPLIT_exists {α : Type} (A : (α → Prop) → Prop) (B : (α → Prop) → Prop) (s : α → Prop) (C : α → Prop) :
    STAR A B s ∧ SUBSET s C → ∃ h1 h2, SPLIT C (h1, h2) ∧ STAR A B h1 := by
  rintro ⟨h, sub⟩
  refine ⟨s, DIFF C s, ⟨?_, ?_⟩, h⟩
  · funext x
    apply propext
    change s x ∨ C x ∧ ¬s x ↔ C x
    exact ⟨fun hx => hx.elim (sub x) And.left, fun hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx, hn⟩)⟩
  · funext x
    exact propext ⟨fun hx => hx.2.2 hx.1, False.elim⟩

/- HOL4: s with eval_state := s.eval_state = s -/
theorem same_eval_state {α : Type} (s : state α) : { s with eval_state := state.eval_state s } = s := by
  rfl

/- HOL4: iobuff_loc = Loc T 1 -/
theorem iobuff_loc_eq : iobuff_loc = Loc True 1 := by
  rfl

/- HOL4: (∃h_i. h_i ⊆ s ∧ P h_i) ⇒ ∃h_i h_k. SPLIT s (h_i,h_k) ∧ P h_i -/
theorem SPLIT_eq_SUBSET {α : Type} (s : α → Prop) (P : (α → Prop) → Prop) :
    (∃ h_i, SUBSET h_i s ∧ P h_i) → ∃ h_i h_k, SPLIT s (h_i, h_k) ∧ P h_i := by
  rintro ⟨t, sub, h⟩
  refine ⟨t, DIFF s t, ⟨?_, ?_⟩, h⟩
  · funext x
    apply propext
    change t x ∨ s x ∧ ¬t x ↔ s x
    exact ⟨fun hx => hx.elim (sub x) And.left, fun hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx, hn⟩)⟩
  · funext x
    exact propext ⟨fun hx => hx.2.2 hx.1, False.elim⟩

/- HOL4: res_st.ffi = basis_ffi ext cl fs ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ is_refs_basis res_st.refs ∧
  (∃other. p other ∧ other ⊆ store2heap_aux 2 (TL (TL res_st.refs))) ⇒
  ∃h_i h_k. SPLIT (st2heap (basis_proj1,basis_proj2) res_st) (h_i,h_k) ∧ (COMMANDLINE cl * STDIO fs * p) h_i -/
theorem IMP_STDIO_general (res_st : state (List mlstring × IO_fs)) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) (p : (heap_part → Prop) → Prop) :
    (state.ffi res_st = basis_ffi ext cl fs ∧
        wfcl cl ∧
          wfFS fs ∧
            STD_streams fs ∧
              is_refs_basis (state.refs res_st) ∧
                ∃ other, p other ∧ SUBSET other (store2heap_aux 2 (TL (TL (state.refs res_st))))) →
      ∃ h_i h_k,
        SPLIT (st2heap (basis_proj1, basis_proj2) res_st) (h_i, h_k) ∧ STAR (STAR (COMMANDLINE cl) (STDIO fs)) p h_i := by
  rintro ⟨he,wc,wf,hs,⟨a,b,t,hr,hl⟩,o,hp,sub⟩
  rw [hr] at sub
  change SUBSET o (store2heap_aux 2 t) at sub
  apply SPLIT_eq_SUBSET
  refine base_heap res_st ext cl fs a b t p o (parts_ok_basis_st ext cl fs (K (K False)))
    he wc hr (STDIO_precond fs b [] hs wf hl) hp ?_ ?_ ?_ ?_
  · intro x hx
    unfold st2heap
    rw [hr]
    exact Or.inl (Or.inr (Or.inr (sub x hx)))
  · exact fun h => cfStore.FFI_part_NOT_IN_store2heap_aux _ _ _ _ 2 t (sub _ h)
  · exact fun h => cfStore.FFI_part_NOT_IN_store2heap_aux _ _ _ _ 2 t (sub _ h)
  · intro h
    have := cfStore.store2heap_aux_IN_bound t 2 1 _ (sub _ h)
    exact Nat.not_succ_le_self 1 this

/- HOL4: res_st.ffi = basis_ffi ext cl fs ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ is_refs_basis res_st.refs ⇒
  ∃h_i h_k. SPLIT (st2heap (basis_proj1,basis_proj2) res_st) (h_i,h_k) ∧ (COMMANDLINE cl * STDIO fs * &T) h_i -/
theorem IMP_STDIO (res_st : state (List mlstring × IO_fs)) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) :
    state.ffi res_st = basis_ffi ext cl fs ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ is_refs_basis (state.refs res_st) →
      ∃ h_i h_k,
        SPLIT (st2heap (basis_proj1, basis_proj2) res_st) (h_i, h_k) ∧
          STAR (STAR (COMMANDLINE cl) (STDIO fs)) (set_sep.cond True) h_i := by
  rintro ⟨he,wc,wf,hs,hr⟩
  exact IMP_STDIO_general res_st ext cl fs _ ⟨he,wc,wf,hs,hr,EMPTY,⟨rfl,trivial⟩,fun _ h => False.elim h⟩

/- HOL4: res_st.ffi = basis_ffi ext cl fs ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ is_refs_basis res_st.refs ⇒
  ∃h_i h_k. SPLIT (st2heap (basis_proj1,basis_proj2) res_st) (h_i,h_k) ∧ (COMMANDLINE cl * STDIO fs * RUNTIME) h_i -/
theorem IMP_STDIO_RUNTIME (res_st : state (List mlstring × IO_fs)) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) :
    state.ffi res_st = basis_ffi ext cl fs ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ is_refs_basis (state.refs res_st) →
      ∃ h_i h_k,
        SPLIT (st2heap (basis_proj1, basis_proj2) res_st) (h_i, h_k) ∧ STAR (STAR (COMMANDLINE cl) (STDIO fs)) RUNTIME h_i := by
  rintro ⟨he,wc,wf,hs,⟨a,b,t,hr,hl⟩⟩
  have ok : parts_ok (basis_ffi ext cl fs) (basis_proj1,basis_proj2) :=
    parts_ok_basis_st ext cl fs (K (K False))
  apply SPLIT_eq_SUBSET
  refine base_heap res_st ext cl fs a b t RUNTIME (INSERT rt_cell EMPTY) ok he wc hr
    (STDIO_precond fs b [] hs wf hl) (RUNTIME_precond []) ?_ ?_ ?_ ?_
  · intro x hx
    rcases hx with rfl|h
    · unfold st2heap
      rw [he]
      exact Or.inr (init_cells ext cl fs ok).2.2
    · exact False.elim h
  · exact fun h => h.elim (cl_rt_ne cl) id
  · exact fun h => h.elim (fs_rt_ne fs) id
  · simp [INSERT,EMPTY,rt_cell]

/- HOL4: whole_prog_spec main_v cl fs NONE post ∧
  Decls init_env (init_state (basis_ffi ext cl fs) with eval_state := es) decs res_env res_st ⇒
  ∀main_name.
    (let
       all_decs = SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short main_name); Con NONE []])) decs
     in
       nsLookup res_env.v (Short main_name) = SOME main_v ⇒
       res_st.ffi = basis_ffi ext cl fs ⇒
       is_refs_basis res_st.refs ⇒
       wfcl cl ∧ wfFS fs ∧ STD_streams fs ⇒
       sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs) with eval_state := es) init_env all_decs)
         (λbehavior.
            ∃io_events result.
              behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME result ∧ post result)) -/
theorem whole_prog_spec_IMP' (main_v : v) (cl : List mlstring) (fs : IO_fs) (post : IO_fs → Prop) (es : Option source_eval_state) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (decs : List dec) (res_env : sem_env v) (res_st : state (List mlstring × IO_fs)) :
    whole_prog_spec main_v cl fs none post ∧
        Decls init_env { init_state (basis_ffi ext cl fs) with eval_state := es } decs res_env res_st →
      ∀ (main_name : mlstring),
        let all_decs :=
          SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short main_name), Con none []])) decs;
        «namespace».nsLookup (sem_env.v res_env) («namespace».Short main_name) = some main_v →
          state.ffi res_st = basis_ffi ext cl fs →
            is_refs_basis (state.refs res_st) →
              wfcl cl ∧ wfFS fs ∧ STD_streams fs →
                sem_satisfies
                  (semantics_dec_list { init_state (basis_ffi ext cl fs) with eval_state := es } init_env all_decs)
                  fun behavior =>
                  ∃ io_events result,
                    behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some result ∧ post result := by
  rintro ⟨spec,dec⟩ name
  dsimp only
  rintro lk he hr ⟨wc,wf,hs⟩
  exact whole_prog_spec_semantics_prog init_env es ext cl fs decs res_env res_st none post
    name main_v dec lk spec (IMP_STDIO res_st ext cl fs ⟨he,wc,wf,hs,hr⟩)

/- HOL4: whole_prog_spec main_v cl fs NONE post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st ⇒
  ∀main_name.
    (let
       all_decs = SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short main_name); Con NONE []])) decs
     in
       nsLookup res_env.v (Short main_name) = SOME main_v ⇒
       res_st.ffi = basis_ffi ext cl fs ⇒
       is_refs_basis res_st.refs ⇒
       wfcl cl ∧ wfFS fs ∧ STD_streams fs ⇒
       sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs)
         (λbehavior.
            ∃io_events result.
              behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME result ∧ post result)) -/
theorem whole_prog_spec_IMP (main_v : v) (cl : List mlstring) (fs : IO_fs) (post : IO_fs → Prop) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (decs : List dec) (res_env : sem_env v) (res_st : state (List mlstring × IO_fs)) :
    whole_prog_spec main_v cl fs none post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st →
      ∀ (main_name : mlstring),
        let all_decs :=
          SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short main_name), Con none []])) decs;
        «namespace».nsLookup (sem_env.v res_env) («namespace».Short main_name) = some main_v →
          state.ffi res_st = basis_ffi ext cl fs →
            is_refs_basis (state.refs res_st) →
              wfcl cl ∧ wfFS fs ∧ STD_streams fs →
                sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs) fun behavior =>
                  ∃ io_events result,
                    behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some result ∧ post result := by
  exact whole_prog_spec_IMP' main_v cl fs post none ext decs res_env res_st

/- HOL4: whole_prog_spec main_v cl fs (SOME p) post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st ⇒
  ∀main_name.
    (let
       all_decs = SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short main_name); Con NONE []])) decs
     in
       nsLookup res_env.v (Short main_name) = SOME main_v ⇒
       res_st.ffi = basis_ffi ext cl fs ⇒
       is_refs_basis res_st.refs ⇒
       wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ (∃other. p other ∧ other ⊆ store2heap_aux 2 (TL (TL res_st.refs))) ⇒
       sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs)
         (λbehavior.
            ∃io_events result.
              behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME result ∧ post result)) -/
theorem whole_prog_spec_SOME_IMP (main_v : v) (cl : List mlstring) (fs : IO_fs) (p : (heap_part → Prop) → Prop) (post : IO_fs → Prop) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (decs : List dec) (res_env : sem_env v) (res_st : state (List mlstring × IO_fs)) :
    whole_prog_spec main_v cl fs (some p) post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st →
      ∀ (main_name : mlstring),
        let all_decs :=
          SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short main_name), Con none []])) decs;
        «namespace».nsLookup (sem_env.v res_env) («namespace».Short main_name) = some main_v →
          state.ffi res_st = basis_ffi ext cl fs →
            is_refs_basis (state.refs res_st) →
              (wfcl cl ∧
                  wfFS fs ∧
                    STD_streams fs ∧ ∃ other, p other ∧ SUBSET other (store2heap_aux 2 (TL (TL (state.refs res_st))))) →
                sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs) fun behavior =>
                  ∃ io_events result,
                    behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some result ∧ post result := by
  rintro ⟨spec,dec⟩ name
  dsimp only
  rintro lk he hr ⟨wc,wf,hs,other⟩
  exact whole_prog_spec_semantics_prog init_env none ext cl fs decs res_env res_st (some p) post
    name main_v dec lk spec (IMP_STDIO_general res_st ext cl fs p ⟨he,wc,wf,hs,hr,other⟩)

/- HOL4: whole_prog_spec2 main_v cl fs NONE post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st ⇒
  ∀main_name.
    (let
       all_decs = SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short main_name); Con NONE []])) decs
     in
       nsLookup res_env.v (Short main_name) = SOME main_v ⇒
       res_st.ffi = basis_ffi ext cl fs ⇒
       is_refs_basis res_st.refs ⇒
       wfcl cl ∧ wfFS fs ∧ STD_streams fs ⇒
       sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs)
         (λbehavior.
            ∃io_events result.
              behavior = Terminate Success io_events ∧ extract_fs ext (cl,fs) io_events = SOME result ∧ post result)) -/
theorem whole_prog_spec2_IMP (main_v : v) (cl : List mlstring) (fs : IO_fs) (post : IO_fs → Prop) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (decs : List dec) (res_env : sem_env v) (res_st : state (List mlstring × IO_fs)) :
    whole_prog_spec2 main_v cl fs none post ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st →
      ∀ (main_name : mlstring),
        let all_decs :=
          SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short main_name), Con none []])) decs;
        «namespace».nsLookup (sem_env.v res_env) («namespace».Short main_name) = some main_v →
          state.ffi res_st = basis_ffi ext cl fs →
            is_refs_basis (state.refs res_st) →
              wfcl cl ∧ wfFS fs ∧ STD_streams fs →
                sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs) fun behavior =>
                  ∃ io_events result,
                    behavior = Terminate Success io_events ∧ extract_fs ext (cl, fs) io_events = some result ∧ post result := by
  rintro ⟨spec,dec⟩ name
  dsimp only
  rintro lk he hr ⟨wc,wf,hs⟩
  exact whole_prog_spec2_semantics_prog init_env none ext cl fs decs res_env res_st none post
    name main_v dec lk spec (IMP_STDIO res_st ext cl fs ⟨he,wc,wf,hs,hr⟩)

/- HOL4: whole_prog_ffidiv_spec main_v cl fs Q ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st ⇒
  ∀main_name.
    (let
       all_decs = SNOC (Dlet NoLocs (Pcon NONE []) (App Opapp [Var (Short main_name); Con NONE []])) decs
     in
       nsLookup res_env.v (Short main_name) = SOME main_v ⇒
       res_st.ffi = basis_ffi ext cl fs ⇒
       is_refs_basis res_st.refs ⇒
       wfcl cl ∧ wfFS fs ∧ STD_streams fs ⇒
       sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs)
         (λbehavior.
            ∃io_events fs' n c b.
              behavior = Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events ∧
              extract_fs ext (cl,fs) io_events = SOME fs' ∧ Q n c b fs')) -/
theorem whole_prog_spec_ffidiv_IMP (main_v : v) (cl : List mlstring) (fs : IO_fs) (Q : mlstring → List (word (Fin 8)) → List (word (Fin 8)) → IO_fs → Prop) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (decs : List dec) (res_env : sem_env v) (res_st : state (List mlstring × IO_fs)) :
    whole_prog_ffidiv_spec main_v cl fs Q ∧ Decls init_env (init_state (basis_ffi ext cl fs)) decs res_env res_st →
      ∀ (main_name : mlstring),
        let all_decs :=
          SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Ident («namespace».Short main_name), Con none []])) decs;
        «namespace».nsLookup (sem_env.v res_env) («namespace».Short main_name) = some main_v →
          state.ffi res_st = basis_ffi ext cl fs →
            is_refs_basis (state.refs res_st) →
              wfcl cl ∧ wfFS fs ∧ STD_streams fs →
                sem_satisfies (semantics_dec_list (init_state (basis_ffi ext cl fs)) init_env all_decs) fun behavior =>
                  ∃ io_events fs' n c b,
                    behavior = Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events ∧
                      extract_fs ext (cl, fs) io_events = some fs' ∧ Q n c b fs' := by
  rintro ⟨spec,dec⟩ name
  dsimp only
  rintro lk he hr ⟨wc,wf,hs⟩
  exact whole_prog_spec_semantics_prog_ffidiv init_env none ext cl fs decs res_env res_st Q
    name main_v dec lk spec (IMP_STDIO_RUNTIME res_st ext cl fs ⟨he,wc,wf,hs,hr⟩)

/- HOL4: (∀po. Decls init_env (init_state fs with ptr_eq_oracle := po) ds e (f po)) ⇒
  Decls init_env (init_state fs) ds e (f (K (K F))) -/
theorem FORALL_po_Decls {α : Type} (fs : ffi_state α) (ds : List dec) (e : sem_env v) (f : (Nat → Nat → Prop) → state α) :
    (∀ (po : Nat → Nat → Prop), Decls init_env { init_state fs with ptr_eq_oracle := po } ds e (f po)) →
      Decls init_env (init_state fs) ds e (f (K (K False))) := by
  exact fun h => h (K (K False))

/- HOL4: (∀po. Decls init_env (init_state fs with <|eval_state := es; ptr_eq_oracle := po|>) ds e (f po)) ⇒
  Decls init_env (init_state fs with eval_state := es) ds e (f (K (K F))) -/
theorem FORALL_po_Decls_eval {α : Type} (es : Option source_eval_state) (fs : ffi_state α) (ds : List dec) (e : sem_env v) (f : (Nat → Nat → Prop) → state α) :
    (∀ (po : Nat → Nat → Prop), Decls init_env { init_state fs with eval_state := es, ptr_eq_oracle := po } ds e (f po)) →
      Decls init_env { init_state fs with eval_state := es } ds e (f (K (K False))) := by
  exact fun h => h (K (K False))

/- HOL4: some_chars_vector_refs po = [] ∧ flt_max_refs po = [] ∧ maxulp_refs po = [] ∧ neginf64_refs po = [] ∧
  posinf64_refs po = [] ∧ posmin64_refs po = [] ∧ poszero64_refs po = [] ∧ twicemaxulp_refs po = [] ∧
  exp_for_dec_enc_refs po = [] ∧ maxsmall_dec_refs po = [] ∧ padlen_dec_refs po = [] ∧ delta_refs po = [] ∧
  empty_refs po = [] ∧ ratio_refs po = [] ∧ pp_fun_refs po = [] ∧ delta_refs po = [] ∧ empty_1_refs po = [] ∧
  ratio_refs po = [] ∧ raw_stdin_refs po = [] ∧ stderr_refs po = [] ∧ stdout_refs po = [] -/
theorem basis_refs_eqs (po : Nat → Nat → Prop) :
    some_chars_vector_refs po = [] ∧
      flt_max_refs po = [] ∧
        maxulp_refs po = [] ∧
          neginf64_refs po = [] ∧
            posinf64_refs po = [] ∧
              posmin64_refs po = [] ∧
                poszero64_refs po = [] ∧
                  twicemaxulp_refs po = [] ∧
                    exp_for_dec_enc_refs po = [] ∧
                      maxsmall_dec_refs po = [] ∧
                        padlen_dec_refs po = [] ∧
                          MapProg.delta_refs po = [] ∧
                            empty_refs po = [] ∧
                              MapProg.ratio_refs po = [] ∧
                                pp_fun_refs po = [] ∧
                                  SetProg.delta_refs po = [] ∧
                                    empty_1_refs po = [] ∧
                                      SetProg.ratio_refs po = [] ∧
                                        raw_stdin_refs po = [] ∧ stderr_refs po = [] ∧ stdout_refs po = [] := by
  repeat' first | rfl | constructor

end basis_ffi
