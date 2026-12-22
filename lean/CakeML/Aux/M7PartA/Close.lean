import CakeML.Aux.M7PartA.Single
import CakeML.Aux.M7PartA.Refill
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps Marshalling Aux.M5PartB
theorem decodeFs (inj : ∀ x y, encode x = encode y → x = y) (fs : IO_fs) :
    decode (encode fs) = some fs := by
  apply (HOL.Aux.specPick (fun f : cfFFIType.ffi → Option IO_fs => ∀ cls, f (encode cls) = some cls)).2
  refine ⟨fun x => some (Classical.epsilon (fun s => encode s = x)),fun x => congrArg some ?_⟩
  exact inj _ _ (Classical.epsilon_spec (p := fun s => encode s = encode x) ⟨x,rfl⟩)

theorem bindFS {e : sem_env v} {n : Option mlstring} {b c a : exp}
    (name : mlstring) (fs gs : IO_fs) (buf : v) (conf xs ys : List word8)
    (mem : name ∈ fs_ffi_part.2.2.map Prod.fst)
    (next : mk_ffi_next fs_ffi_part name conf xs (encode fs) =
      some (.FFIreturn ys (encode gs)))
    (hc : exp2v e c = some (Litv (StrLit (implode (MAP (CHR ∘ w2n) conf)))))
    (ha : exp2v e a = some buf)
    (k : cf.cf p b {e with v := nsOptBind n (Conv none []) e.v}
      (STAR (IOx fs_ffi_part gs) (W8ARRAY buf ys)) Q) :
    cf.cf p (Let n (App (FFI name) [c,a]) b) e
      (STAR (IOx fs_ffi_part fs) (W8ARRAY buf xs)) Q := by
  apply onHeap
  rintro t ⟨i,j,d,⟨ev,h⟩,u⟩
  let own := one (FFI_part (encode fs) (mk_ffi_next fs_ffi_part) (fs_ffi_part.2.2.map Prod.fst) ev)
  let nz : hprop := set_sep.cond (implode [] ∉ fs_ffi_part.2.2.map Prod.fst)
  refine ⟨STAR (STAR own nz) (W8ARRAY buf xs),⟨i,j,d,h,u⟩,?_⟩
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = Conv none [] ∧ STAR (IOx fs_ffi_part gs) (W8ARRAY buf ys) s),
    ⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    refine ⟨_,_,hc,ha,conf,xs,emp,encode fs,mk_ffi_next fs_ffi_part,_,ev,mem,rfl,?_,?_⟩
    · rw [starComm (STAR own nz),starAssoc (STAR emp _),starAssoc emp]
      intro s hs
      exact ⟨EMPTY,s,(SPLIT_emp1 ..).mpr rfl,rfl,hs⟩
    · rw [next]
      dsimp only
      rw [starAssoc,starAssoc]
      rintro s ⟨_,u,d,he,w⟩
      change _ = EMPTY at he
      subst he
      rw [(SPLIT_emp1 ..).mp d] at w
      refine ⟨rfl,?_⟩
      rw [starComm]
      obtain ⟨i,j,d,a,g⟩ := w
      exact ⟨i,j,d,a,_,g⟩
  intro z
  apply onHeap
  rintro s ⟨rfl,h⟩
  exact ⟨_,h,k⟩

def closed (fs : IO_fs) (fd : Nat) :=
  if validFileFD fd fs.infds then {fs with infds := ADELKEY fd fs.infds} else fs

def statusByte (fs : IO_fs) (fd : Nat) : word8 :=
  if validFileFD fd fs.infds then n2w 0 else n2w 1

theorem closeResult (fs : IO_fs) (fd : Nat) (lt : fd < 256^8) (x : word8) (xs : List word8) :
    ffi_close (n2w8 fd) (x::xs) fs = some (.FFIreturn (statusByte fs fd::xs) (closed fs fd)) := by
  simp only [ffi_close,LENGTH_n2w8,w82n_n2w8 fd (by omega),closeFD,statusByte,closed]
  cases e : ALOOKUP fs.infds fd with
  | none => simp [validFileFD,e,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE,LENGTH,LUPDATE]
  | some y =>
    obtain ⟨i,m,l⟩ := y
    cases i <;> simp [validFileFD,e,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE,LENGTH,LUPDATE,isFile]



theorem byteTest (p : ffi_proj φ) (H : hprop) (x y : word8) :
    app p eq_v [Litv (Word8 x),Litv (Word8 y)] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (x = y))) H) := by
  unfold eq_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [Litv (Word8 x),Litv (Word8 y)]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [do_eq,lit_same_type]

theorem nextClose (fs : IO_fs) (fd : Nat) (lt : fd < 256^8) (x : word8) (xs : List word8)
    (dec : decode (encode fs) = some fs) :
    mk_ffi_next fs_ffi_part (mlit "close") (n2w8 fd) (x::xs) (encode fs) =
      some (.FFIreturn (statusByte fs fd::xs) (encode (closed fs fd))) := by
  have lk : ALOOKUP fs_ffi_part.2.2 (mlit "close") = some ffi_close :=
    (byName_eq _ _).trans rfl
  unfold mk_ffi_next
  change fs_ffi_part.2.1 (encode fs) = _ at dec
  simp only [lk,dec,Option.bind_eq_bind,Option.bind,closeResult fs fd lt,Option.pure_def]
  rfl

theorem throwFD {e : sem_env v} {n : mlstring}
    (hc : nsLookup e.c (Short (mlit "InvalidFD")) = some (0,ExnStamp 6))
    (k : SEP_IMP H (Q (.Exn (Conv (some (ExnStamp 6)) [])))) :
    cf.cf p (Let (some n) (Con (some (Short (mlit "InvalidFD"))) []) (Raise (Var (Short n)))) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = Conv (some (ExnStamp 6)) [] ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[],_,by simp [do_con_check,hc],by simp [build_conv,hc],rfl,fun _ a => ⟨rfl,a⟩⟩
  intro z
  rw [cf.cf]
  apply local_elim
  refine ⟨z,?_,?_⟩
  · simp only [exp2v,nsOptBind]
    cases e.v <;> simp [nsLookup,nsBind,ALOOKUP]
  rintro s ⟨rfl,h⟩
  exact k _ h

theorem closeMem : mlit "close" ∈ fs_ffi_part.2.2.map Prod.fst :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.Mem.head _))))

theorem run_raw_closeIn (fs : IO_fs) (fd : Nat) (lt : fd < 256^8) (x : word8) (xs : List word8)
    (dec : decode (encode fs) = some fs)
    (ok : validFileFD fd fs.infds →
      SEP_IMP (STAR (IOx fs_ffi_part {fs with infds := ADELKEY fd fs.infds})
        (W8ARRAY iobuff_loc (n2w 0::xs))) (Q (.Val (UNIT_v ()))))
    (bad : ¬ validFileFD fd fs.infds →
      SEP_IMP (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (n2w 1::xs)))
        (Q (.Exn (Conv (some (ExnStamp 6)) [])))) :
    app p TextIO_raw_closeIn_v [inVal (Litv (StrLit (implode (MAP (CHR ∘ w2n) (n2w8 fd)))))]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (x::xs))) Q := by
  unfold TextIO_raw_closeIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (unpackIn p _ _)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindFS _ fs _ _ _ _ _ closeMem (nextClose fs fd lt x xs dec) (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (frameLeft _ (Word8ArrayProof.w8array_sub_spec p (statusByte fs fd :: xs) iobuff_loc 0
    (NUM_v 0) ⟨rfl,by simp⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  intro y
  apply onHeap
  rintro t ⟨_,u,d,⟨rfl,hy⟩,hu⟩
  rw [(SPLIT_emp1 ..).mp d] at hu
  rw [show y = Litv (Word8 (statusByte fs fd)) from (Aux.M5PartA.word8Eq _ _).mp hy]
  refine ⟨_,hu,?_⟩
  apply bindKnown _ (byteTest p _ (statusByte fs fd) (n2w 0))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (statusByte fs fd = n2w 0),statusByte fs fd = n2w 0,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    have hv : validFileFD fd fs.infds := by
      apply Classical.byContradiction
      intro hn
      rw [statusByte,if_neg hn] at he
      exact (by simp [n2w,Aux.dimindex_8] : (n2w 1 : word8) ≠ n2w 0) he
    rw [closed,if_pos hv,he]
    exact finishUnit (ok hv)
  · intro hn
    have hv : ¬ validFileFD fd fs.infds := fun h => hn (if_pos h)
    rw [closed,if_neg hv,statusByte,if_neg hv]
    exact throwFD (ctorFast rfl) (bad hv)

theorem run_closeOut (fs : IO_fs) (fd : Nat) (lt : fd < 256^8) (x : word8) (xs : List word8)
    (dec : decode (encode fs) = some fs)
    (ok : validFileFD fd fs.infds →
      SEP_IMP (STAR (IOx fs_ffi_part {fs with infds := ADELKEY fd fs.infds})
        (W8ARRAY iobuff_loc (n2w 0::xs))) (Q (.Val (UNIT_v ()))))
    (bad : ¬ validFileFD fd fs.infds →
      SEP_IMP (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (n2w 1::xs)))
        (Q (.Exn (Conv (some (ExnStamp 6)) [])))) :
    app p TextIO_closeOut_v [outVal (Litv (StrLit (implode (MAP (CHR ∘ w2n) (n2w8 fd)))))]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (x::xs))) Q := by
  unfold TextIO_closeOut_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (unpackOut p _ _)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindFS _ fs _ _ _ _ _ closeMem (nextClose fs fd lt x xs dec) (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (frameLeft _ (Word8ArrayProof.w8array_sub_spec p (statusByte fs fd :: xs) iobuff_loc 0
    (NUM_v 0) ⟨rfl,by simp⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  intro y
  apply onHeap
  rintro t ⟨_,u,d,⟨rfl,hy⟩,hu⟩
  rw [(SPLIT_emp1 ..).mp d] at hu
  rw [show y = Litv (Word8 (statusByte fs fd)) from (Aux.M5PartA.word8Eq _ _).mp hy]
  refine ⟨_,hu,?_⟩
  apply bindKnown _ (byteTest p _ (statusByte fs fd) (n2w 0))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (statusByte fs fd = n2w 0),statusByte fs fd = n2w 0,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    have hv : validFileFD fd fs.infds := by
      apply Classical.byContradiction
      intro hn
      rw [statusByte,if_neg hn] at he
      exact (by simp [n2w,Aux.dimindex_8] : (n2w 1 : word8) ≠ n2w 0) he
    rw [closed,if_pos hv,he]
    exact finishUnit (ok hv)
  · intro hn
    have hv : ¬ validFileFD fd fs.infds := fun h => hn (if_pos h)
    rw [closed,if_neg hv,statusByte,if_neg hv]
    exact throwFD (ctorFast rfl) (bad hv)
end Aux.M7PartA
