import CakeML.Aux.M7PartA.Names
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps Marshalling
theorem openedFile {fs : IO_fs} {s ino : mlstring} {bytes : List char}
    (m : mode) (le : nextFD fs ≤ fs.maxFD)
    (h : ALOOKUP fs.files s = some ino) (g : ALOOKUP fs.inode_tbl (File ino) = some bytes) :
    openFile s fs m 0 = some (nextFD fs,openFileFS s fs m 0) := by
  simp [openFileFS,openFile,le,h,g,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

theorem freeBound {fs : IO_fs} (h : hasFreeFD fs) : nextFD fs < 256^8 := by
  apply nextFD_ltX
  unfold hasFreeFD MIN at h
  split at h <;> omega

theorem foundFile {s : mlstring} {fs : IO_fs}
    (h : getNullTermStr (fileConf s) = some (explode s))
    (op : openFile s fs ReadMode 0 = some (nextFD fs,openFileFS s fs ReadMode 0)) :
    ffi_open_in (fileConf s) openingBytes fs =
      some (.FFIreturn (n2w 0::n2w8 (nextFD fs)) (openFileFS s fs ReadMode 0)) := by
  cases s
  simp only [explode_implode] at h
  simp [ffi_open_in,h,op,openingBytes,REPLICATE,LENGTH,OPTION_CHOICE,OPTION_IGNORE_BIND,
    OPTION_BIND,OPTION_GUARD,DROP]

theorem missingFile {s : mlstring} {fs : IO_fs}
    (h : getNullTermStr (fileConf s) = some (explode s)) (miss : ¬ inFS_fname fs s) :
    ffi_open_in (fileConf s) openingBytes fs =
      some (.FFIreturn (n2w 1::REPLICATE 8 (n2w 0)) fs) := by
  have op := not_inFS_fname_openFile fs s ReadMode 0 miss
  cases s
  simp only [explode_implode] at h
  simp [ffi_open_in,h,op,openingBytes,REPLICATE,LENGTH,OPTION_CHOICE,OPTION_IGNORE_BIND,
    OPTION_BIND,OPTION_GUARD,LUPDATE]

theorem newFile {s : mlstring} {fs : IO_fs}
    (h : getNullTermStr (fileConf s) = some (explode s))
    (op : openFile s (emptyFile fs s) WriteMode 0 =
      some (nextFD fs,openFileFS s (emptyFile fs s) WriteMode 0)) :
    ffi_open_out (fileConf s) openingBytes fs =
      some (.FFIreturn (n2w 0::n2w8 (nextFD fs)) (openFileFS s (emptyFile fs s) WriteMode 0)) := by
  change openFile_truncate s fs WriteMode = _ at op
  cases s
  simp only [explode_implode] at h
  simp [ffi_open_out,h,op,openingBytes,REPLICATE,LENGTH,OPTION_CHOICE,OPTION_IGNORE_BIND,
    OPTION_BIND,OPTION_GUARD,DROP]

theorem openFrame {f sv : v} {fs gs : IO_fs} {x : word8} {xs : List word8} {r : res}
    (call : app p f [sv] (IOx fs_ffi_part fs) (fun z t => z = r ∧ openPost gs x xs t))
    (k : SEP_IMP (STAR (IOx fs_ffi_part gs) H) (Q r)) :
    app p f [sv] (STAR (IOx fs_ffi_part fs) H) Q := by
  apply app_wgframe _ _ _ _ _ H _ _ call (fun _ h => h)
  rintro _ t ⟨i,j,d,⟨rfl,b,u⟩,v⟩
  have z : STAR (STAR (IOx fs_ffi_part gs) (W8ARRAY b (x::xs))) H t := ⟨i,j,d,u,v⟩
  rw [Aux.M5PartB.starAssoc,Aux.M6PartD.swapStar (W8ARRAY b (x::xs)),← Aux.M5PartB.starAssoc] at z
  obtain ⟨i,j,d,a,w⟩ := z
  exact ⟨i,j,d,k _ a,W8ARRAY b (x::xs),w⟩
end Aux.M7PartA
