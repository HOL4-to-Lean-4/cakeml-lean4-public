import CakeML.Basis.FsFFIProps
import CakeML.Aux.M7PartA.Open
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem outputCalls (n x : v) {O : v → hprop}
    (a : app p TextIO_openOut_v [n] H (POSTv O))
    (b : ∀ i, ∃ S, app p TextIO_output_v [i,x] (O i) (POSTv S) ∧
      ∀ y, app p TextIO_closeOut_v [i] (S y) Q) :
    app p TextIO_outputFile_v [n,x] H Q := by
  unfold TextIO_outputFile_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  obtain ⟨S,g,k⟩ := b i
  apply letCall g
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro y
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,k y⟩

open fsFFI fsFFIProps

theorem rewriteContent (l : List (inode × List char)) (k : inode) (x : List char) :
    AFUPDKEY k (K x) (AFUPDKEY k (K []) l) = AFUPDKEY k (K x) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,s⟩ := a
    by_cases e : k = i <;> simp [AFUPDKEY,e,ih,K] at *

theorem outputState (fs : IO_fs) (s : mlstring) (x : List char) (m : Nat)
    (hf : hasFreeFD fs) (h : consistentFS fs) :
    let g := fsupdate (openFileFS s (emptyFile fs s) WriteMode 0) (nextFD fs) 0 m
      (misc.insert_atI x 0 [])
    { g with infds := ADELKEY (nextFD fs) g.infds } = write_file fs s x := by
  obtain ⟨i,a,b⟩ := ALOOKUP_emptyFile_SOME fs s h
  have bound := nextFD_maxFD fs hf
  have bound' : nextFD (emptyFile fs s) ≤ (emptyFile fs s).maxFD := by
    rwa [nextFD_emptyFile,(emptyFile_IO_fs_eq ..).2.2]
  have oo : openFileFS s (emptyFile fs s) WriteMode 0 =
      {emptyFile fs s with infds := (nextFD fs, File i, WriteMode, 0) :: (emptyFile fs s).infds} := by
    simp [openFileFS,openFile,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_GUARD,a,b,
      nextFD_emptyFile,(emptyFile_IO_fs_eq ..).2.2,bound]
  have erase := openFileFS_ADELKEY_nextFD _ s WriteMode 0 bound'
  rw [oo,nextFD_emptyFile] at erase
  have ed := congrArg IO_fs.infds erase
  simp [ADELKEY,FILTER] at ed
  simp [oo,fsupdate,ALOOKUP,LDROP,THE,AFUPDKEY,ADELKEY,FILTER,ed,misc.insert_atI,TAKE,DROP]
  unfold emptyFile write_file at *
  cases e : ALOOKUP fs.files s with
  | none =>
    simp [e,ALOOKUP] at a
    subst i
    simp [AFUPDKEY,K]
  | some n =>
    simp [e] at a
    subst i
    simp [rewriteContent]

end Aux.M7PartA
