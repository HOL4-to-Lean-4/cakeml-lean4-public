import CakeML.Aux.M7PartA.Read
import CakeML.Basis.MarshallingProg
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps Marshalling
open misc MarshallingProg
def positiveHead (l : llist Nat) := ∃ k, LHD l = some k ∧ k ≠ 0

theorem tailCons (x : Nat) (l : llist Nat) : THE (LTL (LCONS x l)) = l := by
  have h : ∀ n, (if n = 0 then some x else l.rep (n-1)) = none →
      (if n+1 = 0 then some x else l.rep (n+1-1)) = none := by
    intro n
    cases n with
    | zero => simp
    | succ n => simpa using l.ok n
  have j : ∀ n, l.rep n = none → l.rep (n+1) = none := l.ok
  simp only [LCONS,llist_rep,llist_abs,dif_pos h]
  simp only [LTL,LHD,llist_rep,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  rw [llist_abs,dif_pos j]
  rfl

theorem nextWitness (l : llist Nat) (h : eventually positiveHead l) :
    ∃ n fuel, Aux.Lnext_fuel positiveHead fuel l = some n := by
  induction h with
  | now ll h => exact ⟨0,1,by rw [Aux.Lnext_fuel,if_pos h]⟩
  | later x t _ ih =>
    by_cases h : positiveHead (LCONS x t)
    · exact ⟨0,1,by rw [Aux.Lnext_fuel,if_pos h]⟩
    obtain ⟨n,k,g⟩ := ih
    exact ⟨n+1,k+1,by rw [Aux.Lnext_fuel,if_neg h,tailCons,g]; rfl⟩

theorem fuelFor (fs : IO_fs) (wf : wfFS fs) :
    ∃ k, Aux.Lnext_fuel positiveHead k fs.numchars = some (Lnext_pos fs.numchars) := by
  obtain ⟨Q,h,g⟩ := wf.2.2.2
  obtain ⟨x,t,e,ev,_⟩ := g _ h
  have j : eventually positiveHead fs.numchars := by rw [e]; exact ev
  change ∃ k, Aux.Lnext_fuel positiveHead k fs.numchars = some (Lnext positiveHead fs.numchars)
  rw [Lnext,if_pos j]
  exact Classical.epsilon_spec (nextWitness _ j)

theorem fuelStep {k n : Nat} {l : llist Nat} (h : Aux.Lnext_fuel positiveHead (k+1) l = some n)
    {j : Nat} (hd : LHD l = some j) :
    (j ≠ 0 ∧ n = 0) ∨ (j = 0 ∧ ∃ m, n = m+1 ∧ Aux.Lnext_fuel positiveHead k (THE (LTL l)) = some m) := by
  have e : positiveHead l ↔ j ≠ 0 := by simp [positiveHead,hd]
  rw [Aux.Lnext_fuel] at h
  by_cases z : j = 0
  · rw [if_neg (fun a => e.mp a z)] at h
    cases a : Aux.Lnext_fuel positiveHead k (THE (LTL l)) with
    | none => simp [a,OPTION_MAP] at h
    | some m => exact Or.inr ⟨z,m,by simp [a,OPTION_MAP] at h; exact h.symm,rfl⟩
  · rw [if_pos (e.mpr z)] at h
    exact Or.inl ⟨z,(Option.some.inj h).symm⟩

def writeData (rest : List word8) (i : Nat) := MAP (CHR ∘ w2n) (DROP i rest)
def wrote (fs : IO_fs) (fd pos k : Nat) (cs : List char) (i : Nat) (rest : List word8) (m : Nat) :=
  fsupdate fs fd k (pos+m) (insert_atI (TAKE m (writeData rest i)) pos cs)

theorem doWrite (fs : IO_fs) (fd n i pos j : Nat) (rest : List word8) (cs : List char)
    (wf : wfFS fs) (lt : fd < 256^8) (bd : i+n ≤ rest.length) (small : i+n < 256^2)
    (hc : get_fd_content fs fd = some (cs,pos)) (hm : get_mode fs fd = some WriteMode)
    (hd : LHD fs.numchars = some j) (dec : decode (encode fs) = some fs) :
    mk_ffi_next fs_ffi_part (mlit "write") (n2w8 fd) (n2w2 n ++ n2w2 i ++ rest) (encode fs) =
      some (.FFIreturn (n2w 0 :: n2w2 (MIN n j) ++ (n2w i::rest))
        (encode (wrote fs fd pos 1 cs i rest (MIN n j)))) := by
  have lk : ALOOKUP fs_ffi_part.2.2 (mlit "write") = some ffi_write := (byName_eq _ _).trans rfl
  have n1 : w22n [n2w (n/256),n2w n] = n := w22n_n2w2 n (by omega)
  have i1 : w22n [n2w (i/256),n2w i] = i := w22n_n2w2 i (by omega)
  have enough : n ≤ LENGTH (writeData rest i) := by simp [writeData,LENGTH,MAP,DROP]; omega
  have ne : fs.numchars ≠ LNIL := fun e => wf.2.2.1 (e.symm ▸ LFINITE.nil)
  have w : fsFFI.write fd n (writeData rest i) fs =
      some (MIN n j,wrote fs fd pos 1 cs i rest (MIN n j)) := by
    have len : LENGTH (TAKE (MIN n j) (writeData rest i)) = MIN n j := by
      simp only [LENGTH,TAKE,List.length_take]
      apply Nat.min_eq_left
      change n ≤ (writeData rest i).length at enough
      unfold MIN; split <;> omega
    cases d : ALOOKUP fs.infds fd with
    | none => simp [get_mode,d,OPTION_MAP] at hm
    | some y =>
      obtain ⟨ino,md,p⟩ := y
      simp [get_mode,d,OPTION_MAP] at hm
      subst md
      cases g : ALOOKUP fs.inode_tbl ino with
      | none => simp [get_fd_content,d,g,OPTION_BIND] at hc
      | some l =>
        simp [get_fd_content,d,g,OPTION_BIND] at hc
        obtain ⟨rfl,rfl⟩ := hc
        unfold wrote insert_atI
        rw [len]
        simp [fsFFI.write,d,g,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,ne,hd,enough]
  have act : ffi_write (n2w8 fd) (n2w2 n ++ n2w2 i ++ rest) fs =
      some (.FFIreturn (n2w 0 :: n2w2 (MIN n j) ++ (n2w i::rest))
        (wrote fs fd pos 1 cs i rest (MIN n j))) := by
    unfold writeData at w
    simp only [n2w2,List.cons_append,List.nil_append,ffi_write,n1,i1,w82n_n2w8 fd (by omega),
      LENGTH_n2w8,w]
    simp [OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,show LENGTH rest ≥ i by exact Nat.le_trans (Nat.le_add_right ..) bd]
  unfold mk_ffi_next
  change fs_ffi_part.2.1 (encode fs) = _ at dec
  simp only [lk,dec,Option.bind_eq_bind,Option.bind,act,Option.pure_def]
  rfl

def writeHeap (fs : IO_fs) (i : Nat) (rest : List word8) (m : Nat) :=
  STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (n2w 0::n2w2 m ++ (n2w i::rest)))

theorem writeOnce (fs gs : IO_fs) (fd n i m : Nat) (h1 h2 h3 h4 : word8) (rest : List word8)
    (small : m < 256^2)
    (nx : mk_ffi_next fs_ffi_part (mlit "write") (n2w8 fd) (n2w2 n ++ n2w2 i ++ rest) (encode fs) =
      some (.FFIreturn (n2w 0 :: n2w2 m ++ (n2w i::rest)) (encode gs)))
    (again : m = 0 → app p TextIO_writei_v [STRING_v (descStr fd),NUM_v n,NUM_v i]
      (writeHeap gs i rest m) Q)
    (done : m ≠ 0 → SEP_IMP (writeHeap gs i rest m) (Q (.Val (NUM_v m)))) :
    app p TextIO_writei_v [STRING_v (descStr fd),NUM_v n,NUM_v i]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (h1::h2::h3::h4::rest))) Q := by
  have mem : mlit "write" ∈ fs_ffi_part.2.2.map Prod.fst :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.Mem.head _)))
  unfold TextIO_writei_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown (UNIT_v ()) (frameLeft _ (n2w2_spec p n 0 (h1::h2::h3::h4::rest)
    (NUM_v n) (NUM_v 0) iobuff_loc ⟨rfl,rfl,by simp [LENGTH]⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl rfl))
  apply bindKnown (UNIT_v ()) (frameLeft _ (n2w2_spec p i 2 (n2w2 n ++ h3::h4::rest)
    (NUM_v i) (NUM_v 2) iobuff_loc ⟨rfl,rfl,by simp [LENGTH,n2w2]⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl rfl))
  apply bindFS _ _ _ _ _ _ _ mem nx (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (castByte p _ 1)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown _ (retrieve p _ iobuff_loc (n2w 0) (n2w (m/256)) (n2w m) (n2w i::rest))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (byteTest p _ (n2w 0) (n2w 1))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  have ne : (n2w 0 : word8) ≠ n2w 1 := by simp [n2w,Aux.dimindex_8]
  refine ⟨Boolv ((n2w 0 : word8) = n2w 1),_,lookupFast rfl,rfl,fun h => (ne h).elim,?_⟩
  intro _
  have get : app p Marshalling_w22n_v [iobuff_loc,NUM_v 1] (writeHeap gs i rest m)
      (POSTv fun y => STAR (set_sep.cond (y = NUM_v m)) (writeHeap gs i rest m)) := by
    have a := frameLeft (IOx fs_ffi_part gs) (w22n_spec p 1 (n2w 0 :: n2w2 m ++ (n2w i::rest))
      (NUM_v 1) iobuff_loc ⟨rfl,by simp [LENGTH,n2w2]⟩)
    change app _ _ _ _ (POSTv fun y => STAR (set_sep.cond (NUM (w22n (n2w2 m)) y)) _) at a
    rw [w22n_n2w2 m small] at a
    exact a
  apply bindKnown _ get
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (numTest p _ m 0)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (m=0),m=0,lookupFast rfl,rfl,?_,?_⟩
  · intro h
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) rfl)),again h⟩
  · exact fun h => returnVar (lookupFast rfl) (done h)

theorem retryLoop (inj : ∀ a b, encode a = encode b → a = b)
    (fd n i pos : Nat) (cs : List char) (rest : List word8)
    (lt : fd < 256^8) (pn : 0 < n) (bd : i+n ≤ rest.length) (small : i+n < 256^2)
    (fuel t : Nat) (fs : IO_fs)
    (wf : wfFS fs) (hc : get_fd_content fs fd = some (cs,pos)) (hm : get_mode fs fd = some WriteMode)
    (w : Aux.Lnext_fuel positiveHead fuel fs.numchars = some t)
    (h1 h2 h3 h4 : word8)
    (done : ∀ m, 0 < m → m ≤ n → SEP_IMP (writeHeap (wrote fs fd pos (1+t) cs i rest m) i rest m)
      (Q (.Val (NUM_v m)))) :
    app p TextIO_writei_v [STRING_v (descStr fd),NUM_v n,NUM_v i]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (h1::h2::h3::h4::rest))) Q := by
  induction fuel generalizing fs t h1 h2 h3 h4 with
  | zero => simp [Aux.Lnext_fuel] at w
  | succ k ih =>
    obtain ⟨j,hj⟩ := haveHead _ wf.2.2.1
    have le : MIN n j ≤ n := by unfold MIN; split <;> omega
    apply writeOnce fs _ fd n i (MIN n j) h1 h2 h3 h4 rest (by omega)
      (doWrite fs fd n i pos j rest cs wf lt bd small hc hm hj (decodeFs inj fs))
    · intro zero
      have j0 : j = 0 := by unfold MIN at zero; split at zero <;> omega
      obtain ⟨_,m,rfl,ht⟩ := (fuelStep w hj).resolve_left (fun a => a.1 j0)
      rw [zero]
      let gs := wrote fs fd pos 1 cs i rest 0
      have terms : gs = fsupdate fs fd 1 pos cs := by
        simp [gs,wrote,TAKE,insert_atI_NIL]
      have curr : gs.numchars = THE (LTL fs.numchars) := by
        rw [terms]
        obtain ⟨_,_,_,a,_⟩ := wf.1 fd (get_fd_content_validFD _ _ _ _ hc)
        simp [fsupdate,a,LDROP,OPTION_MAP,OPTION_JOIN]
        cases LTL fs.numchars <;> rfl
      refine ih m gs (by rw [terms]; exact writeWf wf hc _ _ _)
        (by rw [terms]; exact get_fd_content_fsupdate _ _ _ _ _ _ hc)
        (by rw [terms,get_mode_fsupdate]; exact hm)
        (by rw [curr]; exact ht) (n2w 0) (n2w (0/256)) (n2w 0) (n2w i) ?_
      intro r pr lr
      unfold wrote
      rw [terms,fsupdate_o _ _ _ _ _ _ _ _ wf.2.2,show 1+(1+m) = 1+(m+1) by omega]
      exact done r pr lr
    · intro nz
      have jn : j ≠ 0 := by intro z; simp [z,MIN] at nz
      have eq := ((fuelStep w hj).resolve_right (fun a => jn a.1)).2
      subst t
      exact done _ (Nat.pos_of_ne_zero nz) le

end Aux.M7PartA
