import CakeML.Aux.M7PartA.Names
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
open MarshallingProg
theorem haveHead (l : llist Nat) (h : ¬ LFINITE l) : ∃ m, LHD l = some m := by
  cases e : LHD l with
  | some m => exact ⟨m,rfl⟩
  | none =>
    have a : ∀ n, l.rep n = none := by
      intro n
      induction n with
      | zero => exact e
      | succ n ih => exact l.ok _ ih
    have eq : l = LNIL := by
      cases l
      simp [LNIL,llist_abs]
      exact funext a
    exact (h (eq.symm ▸ LFINITE.nil)).elim

theorem notEqualArrow : Arrow NUM (Arrow NUM BOOL) (fun n m => n ≠ m) neq_v := by
  unfold neq_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro x n hn
  apply Eval_Fun
  intro y m hm
  apply Eval_Bool_Not
  apply Eval_Equality _ _ _ NUM
  · exact ⟨Eval_Var_general _ _ _ hn _ (by apply lookupVar; rfl),
           Eval_Var_general _ _ _ hm _ (by apply lookupVar; rfl)⟩
  · exact (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1

theorem neqTest (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p neq_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (n ≠ m))) H) := by
  have first := arrowFrame (H := H) (p := p) (x := n) (xv := NUM_v n) notEqualArrow rfl
  simp only [app] at first ⊢
  refine app_basic_weaken _ _ _ _ _ _ ?_ first
  intro r s h
  cases r with
  | Val f =>
    obtain ⟨hf,hs⟩ := h
    refine ⟨H,s,EMPTY,(SPLIT_emp2 ..).mpr rfl,hs,rfl,?_⟩
    apply app_weaken _ _ _ _ _ _ (arrowFrame (H := H) (x := m) (xv := NUM_v m) hf rfl)
    intro r t h
    cases r with
    | Val y => exact Aux.M6PartD.pureStar h.1 h.2
    | _ => exact h
  | _ => exact h




theorem toNum (p : ffi_proj φ) (H : hprop) (x : word8) :
    app p Word8Prog.word8_toint_v [Litv (Word8 x)] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (w2n x))) H) := by
  unfold Word8Prog.word8_toint_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [Litv (Word8 x)]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,check_type,do_conversion,the_Litv_Word8]

def received (fs : IO_fs) (fd n : Nat) (h4 : word8) (rest : List word8)
    (gs : IO_fs) (x a b : word8) (tail : List word8) :=
  (x = n2w 0 ∧ ∃ cs pos m, get_fd_content fs fd = some (cs,pos) ∧ get_mode fs fd = some ReadMode ∧
    (m ≤ MIN n (LENGTH cs-pos) ∧ m ≤ LENGTH cs-pos) ∧
    (m = 0 ↔ eof fd fs = some True ∨ n = 0) ∧
    gs = bumpFD fd fs m ∧ a = n2w (m/256) ∧ b = n2w m ∧
    tail = h4 :: (MAP (n2w ∘ ORD) (TAKE m (DROP pos cs)) ++ DROP m rest) ∧
    w22n [a,b] = m) ∨
  (x = n2w 1 ∧ (get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode) ∧
    gs = fs ∧ tail = h4::rest)

theorem performRead (fs : IO_fs) (fd n : Nat) (h3 h4 : word8) (rest : List word8)
    (wf : wfFS fs) (lt : fd < 256^8) (small : n < 256^2) (bd : n ≤ rest.length) :
    ∃ gs x a b tail,
      ffi_read (n2w8 fd) (n2w2 n ++ h3::h4::rest) fs = some (.FFIreturn (x::a::b::tail) gs) ∧
      received fs fd n h4 rest gs x a b tail := by
  have he : w22n [n2w (n/256),n2w n] = n := w22n_n2w2 n small
  have miss (bad : get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode)
      (hn : fsFFI.read fd fs n = none) : ∃ gs x a b tail,
      ffi_read (n2w8 fd) (n2w2 n ++ h3::h4::rest) fs = some (.FFIreturn (x::a::b::tail) gs) ∧
      received fs fd n h4 rest gs x a b tail := by
    refine ⟨fs,n2w 1,n2w n,h3,h4::rest,?_,Or.inr ⟨rfl,bad,rfl,rfl⟩⟩
    simp [n2w2,ffi_read,he,w82n_n2w8 fd (by omega),LENGTH_n2w8,hn,OPTION_CHOICE,
      OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,LENGTH,LUPDATE,bd]
  cases d : ALOOKUP fs.infds fd with
  | none => exact miss (Or.inl (by simp [get_fd_content,d,OPTION_BIND])) (by simp [fsFFI.read,d,OPTION_BIND])
  | some z =>
    obtain ⟨ino,md,pos⟩ := z
    by_cases r : md = ReadMode
    · subst md
      cases g : ALOOKUP fs.inode_tbl ino with
      | none => exact miss (Or.inl (by simp [get_fd_content,d,g,OPTION_BIND])) (by simp [fsFFI.read,d,g,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD])
      | some cs =>
        obtain ⟨j,hj⟩ := haveHead fs.numchars wf.2.2.1
        let m := MIN n (MIN (LENGTH cs-pos) (j+1))
        have bounds : m ≤ MIN n (LENGTH cs-pos) ∧ m ≤ LENGTH cs-pos ∧ m ≤ n ∧
            (m = 0 ↔ LENGTH cs ≤ pos ∨ n = 0) := by
          unfold m MIN
          repeat' first | split | omega
        have hr : fsFFI.read fd fs n = some (TAKE m (DROP pos cs),bumpFD fd fs m) := by
          simp [fsFFI.read,d,g,hj,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD,m]
        refine ⟨bumpFD fd fs m,n2w 0,n2w (m/256),n2w m,h4::(MAP (n2w ∘ ORD)
          (TAKE m (DROP pos cs)) ++ DROP m rest),?_,Or.inl ⟨rfl,cs,pos,m,
          by simp [get_fd_content,d,g,OPTION_BIND],by simp [get_mode,d,OPTION_MAP],
          ⟨bounds.1,bounds.2.1⟩,?_,rfl,rfl,rfl,rfl,w22n_n2w2 m (Nat.lt_of_le_of_lt bounds.2.2.1 small)⟩⟩
        · simp only [n2w2,List.cons_append,List.nil_append,ffi_read,he,w82n_n2w8 fd (by omega),
            LENGTH_n2w8,hr]
          simp [OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,show LENGTH rest ≥ n from bd]
          <;> simp only [Nat.min_eq_left (show m ≤ cs.length-pos from bounds.2.1),← Nat.min_assoc] <;> trivial
        · simpa [eof,d,g,OPTION_BIND] using bounds.2.2.2
    · exact miss (Or.inr (by simp [get_mode,d,OPTION_MAP,r]))
        (by simp [fsFFI.read,d,r,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD])

theorem readNext {fs gs : IO_fs} {fd : Nat} {xs ys : List word8}
    (dec : decode (encode fs) = some fs)
    (op : ffi_read (n2w8 fd) xs fs = some (.FFIreturn ys gs)) :
    mk_ffi_next fs_ffi_part (mlit "read") (n2w8 fd) xs (encode fs) =
      some (.FFIreturn ys (encode gs)) := by
  have lk : ALOOKUP fs_ffi_part.2.2 (mlit "read") = some ffi_read := (byName_eq _ _).trans rfl
  unfold mk_ffi_next
  change fs_ffi_part.2.1 (encode fs) = _ at dec
  simp only [lk,dec,Option.bind_eq_bind,Option.bind,op,Option.pure_def]
  rfl

theorem readMem : mlit "read" ∈ fs_ffi_part.2.2.map Prod.fst :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.Mem.head _))

theorem retrieve (p : ffi_proj φ) (K : hprop) (b : v) (x a c : word8) (tail : List word8) :
    app p Word8ArrayProg.Word8Array_sub_v [b,NUM_v 0]
      (STAR K (W8ARRAY b (x::a::c::tail))) (POSTv fun u =>
        STAR (set_sep.cond (u = Litv (Word8 x))) (STAR K (W8ARRAY b (x::a::c::tail)))) := by
  apply frameLeft
  have sub := Word8ArrayProof.w8array_sub_spec p (x::a::c::tail) b 0 (NUM_v 0) ⟨rfl,by simp⟩
  simpa only [Word8Prog.WORD8,Aux.M5PartA.word8Eq] using sub

theorem call_read (fs : IO_fs) (fd n : Nat) (h1 h2 h3 h4 : word8) (rest : List word8)
    (dec : decode (encode fs) = some fs) (wf : wfFS fs) (lt : fd < 256^8)
    (small : n < 256^2) (bd : n ≤ rest.length)
    (ok : ∀ cs pos m, get_fd_content fs fd = some (cs,pos) → get_mode fs fd = some ReadMode →
      (m ≤ MIN n (LENGTH cs-pos) ∧ m ≤ LENGTH cs-pos) → (m = 0 ↔ eof fd fs = some True ∨ n = 0) →
      ∀ y, NUM m y → SEP_IMP (STAR (IOx fs_ffi_part (bumpFD fd fs m))
        (W8ARRAY iobuff_loc (n2w 0 :: n2w (m/256) :: n2w m :: h4 ::
          (MAP (n2w ∘ ORD) (TAKE m (DROP pos cs)) ++ DROP m rest)))) (Q (.Val y)))
    (bad : (get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode) →
      ∀ a c, SEP_IMP (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (n2w 1::a::c::h4::rest)))
        (Q (.Exn (Conv (some (ExnStamp 6)) [])))) :
    app p TextIO_read_v [STRING_v (descStr fd),NUM_v n]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (h1::h2::h3::h4::rest))) Q := by
  obtain ⟨gs,x,a,c,tail,op,r⟩ := performRead fs fd n h3 h4 rest wf lt small bd
  unfold TextIO_read_v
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
  apply bindFS _ fs gs iobuff_loc _ _ _ readMem (readNext dec op) (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (retrieve p _ iobuff_loc x a c tail)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (toNum p _ x)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (neqTest p _ (w2n x) 1)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (w2n x ≠ 1),w2n x ≠ 1,lookupFast rfl,rfl,?_,?_⟩
  · intro ne
    rcases r with ⟨rfl,cs,pos,m,hc,hm,le,z,rfl,rfl,rfl,rfl,w⟩ | ⟨rfl,_⟩
    · rw [cf.cf]
      apply local_elim
      refine ⟨Marshalling_w22n_v,[iobuff_loc,NUM_v 1],lookupLong rfl,moreArgs (lookupFast rfl) (moreArgs rfl rfl),?_⟩
      have get := frameLeft (IOx fs_ffi_part (bumpFD fd fs m)) (w22n_spec p 1
        (n2w 0 :: n2w (m/256) :: n2w m :: h4 :: (MAP (n2w ∘ ORD) (TAKE m (DROP pos cs)) ++ DROP m rest))
        (NUM_v 1) iobuff_loc ⟨rfl,by simp [LENGTH]⟩)
      apply app_weaken _ _ _ _ _ _ get
      intro u t h
      cases u with
      | Val y =>
        obtain ⟨_,j,d,⟨rfl,hy⟩,g⟩ := h
        rw [(SPLIT_emp1 ..).mp d] at g
        exact ok cs pos m hc hm le z y (by rw [← w]; exact hy) _ g
      | _ => exact False.elim h.2
    · exact (ne (by simp [w2n,n2w,Aux.dimindex_8])).elim
  · intro e
    rcases r with ⟨rfl,_⟩ | ⟨rfl,h,rfl,rfl⟩
    · exact (e (by simp [w2n,n2w])).elim
    · exact throwFD (ctorFast rfl) (bad h a c)

theorem call_read_into (fs : IO_fs) (fd n : Nat) (buf : v) (h1 h2 h3 h4 : word8) (rest : List word8)
    (dec : decode (encode fs) = some fs) (wf : wfFS fs) (lt : fd < 256^8)
    (small : n < 256^2) (bd : n ≤ rest.length)
    (ok : ∀ cs pos m, get_fd_content fs fd = some (cs,pos) → get_mode fs fd = some ReadMode →
      (m ≤ MIN n (LENGTH cs-pos) ∧ m ≤ LENGTH cs-pos) → (m = 0 ↔ eof fd fs = some True ∨ n = 0) →
      ∀ y, NUM m y → SEP_IMP (STAR (IOx fs_ffi_part (bumpFD fd fs m))
        (W8ARRAY buf (n2w 0 :: n2w (m/256) :: n2w m :: h4 ::
          (MAP (n2w ∘ ORD) (TAKE m (DROP pos cs)) ++ DROP m rest)))) (Q (.Val y)))
    (bad : (get_fd_content fs fd = none ∨ get_mode fs fd ≠ some ReadMode) →
      ∀ a c, SEP_IMP (STAR (IOx fs_ffi_part fs) (W8ARRAY buf (n2w 1::a::c::h4::rest)))
        (Q (.Exn (Conv (some (ExnStamp 6)) [])))) :
    app p TextIO_read_into_v [STRING_v (descStr fd),buf,NUM_v n]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY buf (h1::h2::h3::h4::rest))) Q := by
  obtain ⟨gs,x,a,c,tail,op,r⟩ := performRead fs fd n h3 h4 rest wf lt small bd
  unfold TextIO_read_into_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown (UNIT_v ()) (frameLeft _ (n2w2_spec p n 0 (h1::h2::h3::h4::rest)
    (NUM_v n) (NUM_v 0) buf ⟨rfl,rfl,by simp [LENGTH]⟩))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl rfl))
  apply bindFS _ fs gs buf _ _ _ readMem (readNext dec op) (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (retrieve p _ buf x a c tail)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (toNum p _ x)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply bindKnown _ (neqTest p _ (w2n x) 1)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (w2n x ≠ 1),w2n x ≠ 1,lookupFast rfl,rfl,?_,?_⟩
  · intro ne
    rcases r with ⟨rfl,cs,pos,m,hc,hm,le,z,rfl,rfl,rfl,rfl,w⟩ | ⟨rfl,_⟩
    · rw [cf.cf]
      apply local_elim
      refine ⟨Marshalling_w22n_v,[buf,NUM_v 1],lookupLong rfl,moreArgs (lookupFast rfl) (moreArgs rfl rfl),?_⟩
      have get := frameLeft (IOx fs_ffi_part (bumpFD fd fs m)) (w22n_spec p 1
        (n2w 0 :: n2w (m/256) :: n2w m :: h4 :: (MAP (n2w ∘ ORD) (TAKE m (DROP pos cs)) ++ DROP m rest))
        (NUM_v 1) buf ⟨rfl,by simp [LENGTH]⟩)
      apply app_weaken _ _ _ _ _ _ get
      intro u t h
      cases u with
      | Val y =>
        obtain ⟨_,j,d,⟨rfl,hy⟩,g⟩ := h
        rw [(SPLIT_emp1 ..).mp d] at g
        exact ok cs pos m hc hm le z y (by rw [← w]; exact hy) _ g
      | _ => exact False.elim h.2
    · exact (ne (by simp [w2n,n2w,Aux.dimindex_8])).elim
  · intro e
    rcases r with ⟨rfl,_⟩ | ⟨rfl,h,rfl,rfl⟩
    · exact (e (by simp [w2n,n2w])).elim
    · exact throwFD (ctorFast rfl) (bad h a c)

theorem withGarbage {f : v} {x : v} {xs : List v}
    (call : app p f (x::xs) H (STARPOST Q GC)) : app p f (x::xs) H Q := by
  apply cfHeaps.local_gc_post _ _ _ _ (app_local _ _ _ (by simp)) call
  exact fun _ _ h => h
end Aux.M7PartA
