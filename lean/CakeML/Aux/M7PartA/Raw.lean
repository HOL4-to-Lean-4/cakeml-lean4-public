import CakeML.Aux.M7PartA.Read
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps Marshalling
open misc
def payload (cs : List char) (pos n : Nat) : List word8 :=
  TAKE n (DROP pos (MAP (n2w ∘ ORD) cs))

def block (fs : IO_fs) (xs : List word8) (b : v) (out : List word8) :=
  STAR (IOx fs_ffi_part fs) (STAR (W8ARRAY iobuff_loc xs) (W8ARRAY b out))

def receivedBlock (fs : IO_fs) (fd : Nat) (b : v) (out : List word8) (cs : List char)
    (pos n : Nat) (y : v) (t : heap) :=
  ∃ m xs, y = NUM_v m ∧ m ≤ n ∧ m ≤ cs.length-pos ∧
    (m = 0 → cs.length ≤ pos ∨ n = 0) ∧ 2052 ≤ List.length xs ∧
    TAKE m (DROP 4 xs) = payload cs pos m ∧
    block (bumpFD fd fs m) xs b out t

theorem readBlock (p : ffi_proj φ) (fs : IO_fs) (fd : Nat) (b : v) (out : List word8)
    (cs : List char) (pos n : Nat) (xs : List word8)
    (lt : fd < 256^8) (dc : decode (encode fs) = some fs) (wf : wfFS fs)
    (hc : get_fd_content fs fd = some (cs,pos)) (hm : get_mode fs fd = some ReadMode)
    (sz : 2052 ≤ xs.length) :
    app p TextIO_read_v [STRING_v (descStr fd),NUM_v (min n 2048)] (block fs xs b out)
      (POSTv (receivedBlock fs fd b out cs pos n)) := by
  rcases xs with _|⟨h1,_|⟨h2,_|⟨h3,_|⟨h4,rest⟩⟩⟩⟩ <;> simp at sz
  let R : v → hprop := fun y t => ∃ m xs, y = NUM_v m ∧ m ≤ n ∧ m ≤ cs.length-pos ∧
    (m = 0 → cs.length ≤ pos ∨ n = 0) ∧ 2052 ≤ List.length xs ∧
    TAKE m (DROP 4 xs) = payload cs pos m ∧
    STAR (IOx fs_ffi_part (bumpFD fd fs m)) (W8ARRAY iobuff_loc xs) t
  have rd : app p TextIO_read_v [STRING_v (descStr fd),NUM_v (min n 2048)]
      (STAR (IOx fs_ffi_part fs) (W8ARRAY iobuff_loc (h1::h2::h3::h4::rest))) (POSTv R) := by
    refine call_read fs fd (min n 2048) h1 h2 h3 h4 rest dc wf lt (by omega) (by omega) ?_ ?_
    · intro l q m h _ le z y hy t a
      rw [hc] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨u,v⟩ := le
      change m ≤ cs.length - pos at v
      unfold MIN at u
      have bound : m ≤ min n 2048 := by split at u <;> omega
      have len : (MAP (fun c => (n2w (ORD c) : word8)) (TAKE m (DROP pos cs))).length = m := by
        simp [MAP,TAKE,DROP]; omega
      refine ⟨m,_,hy,by omega,v,?_,?_,?_,a⟩
      · intro e
        have zz := z.mp e
        rw [get_fd_content_eof _ _ _ _ hc] at zz
        simp [LENGTH] at zz
        omega
      · simp only [List.length_cons,List.length_append,DROP,List.length_drop,Function.comp_def,len]
        omega
      · simp only [TAKE,DROP,List.drop_succ_cons,List.drop_zero,Function.comp_def]
        rw [List.take_append_of_le_length (by exact Nat.le_of_eq len.symm)]
        rw [List.take_of_length_le (Nat.le_of_eq len)]
        simp only [payload,TAKE,DROP,MAP,List.map_take,List.map_drop,Function.comp_def]
    · intro h
      simp [hc,hm] at h
  apply app_wgframe _ _ _ _ _ (W8ARRAY b out) _ _ rd
  · unfold block
    rw [Aux.M5PartB.starAssoc]
    exact fun _ h => h
  rintro r s ⟨i,j,d,h,g⟩
  cases r with
  | Val y =>
    obtain ⟨m,ys,hy,le,v,z,len,e,a⟩ := h
    refine ⟨s,EMPTY,(SPLIT_emp2 ..).mpr rfl,⟨m,ys,hy,le,v,z,len,e,?_⟩,emp,rfl⟩
    unfold block
    rw [← Aux.M5PartB.starAssoc]
    exact ⟨i,j,d,a,g⟩
  | _ => exact False.elim h.2


def rawStep (p : ffi_proj φ) (fd : Nat) (b f : v) : Prop :=
  ∀ (fs : IO_fs) (out xs : List word8) (cs : List char) (pos n off count : Nat)
    (Q : res → hprop), n+off ≤ out.length → 2052 ≤ xs.length →
    app p TextIO_read_v [STRING_v (descStr fd),NUM_v (min n 2048)] (block fs xs b out)
      (POSTv (receivedBlock fs fd b out cs pos n)) →
    (∀ ys, 2052 ≤ List.length ys → (cs.length ≤ pos ∨ n = 0) →
      SEP_IMP (block (bumpFD fd fs 0) ys b out) (Q (.Val (NUM_v count)))) →
    (∀ m ys, 2052 ≤ List.length ys → 0 < m → m ≤ n → m ≤ cs.length-pos →
      app p f [NUM_v (off+m),NUM_v (n-m),NUM_v (count+m)]
        (block (bumpFD fd fs m) ys b (insert_atI (payload cs pos m) off out)) Q) →
    app p f [NUM_v off,NUM_v n,NUM_v count] (block fs xs b out) Q

theorem rawLaunch (fd : Nat) (b : v) (off n : Nat)
    (k : ∀ f, rawStep p fd b f → app p f [NUM_v off,NUM_v n,NUM_v 0] H Q) :
    app p TextIO_raw_input_v [inVal (STRING_v (descStr fd)),b,NUM_v off,NUM_v n] H Q := by
  unfold TextIO_raw_input_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP,Fun_params,Fun_body,Option.getD]
  rw [cf.cf]
  apply local_elim
  intro ns fs len
  change fs.length = 1 at len
  rcases fs with _|⟨f,_|_⟩ <;> simp at len
  constructor
  · exact ⟨by simp,trivial⟩
  simp only [letrec_pull_params,Fun_body,Fun_params,Option.getD,List.map_cons,List.map_nil,List.attach_cons,List.attach_nil,fun_rec_aux]
  rintro ⟨_,loop⟩
  simp only [ns,letrec_pull_params,Fun_params,Fun_body,Option.getD,List.map_cons,List.map_nil,List.attach_cons,List.attach_nil,extend_env_rec,extend_env_v_rec,ZIP] at loop ⊢
  rw [cf.cf]
  apply local_elim
  refine ⟨f,[NUM_v off,NUM_v n,NUM_v 0],lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl rfl)),k f ?_⟩
  intro fs out xs cs pos n off count Q bd sz read stop more
  apply loop _ _ _ rfl
  apply bindKnown _ (calcmin p _ n 2048)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (unpackIn p _ (STRING_v (descStr fd)))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  apply letCall read
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro y
  apply onHeap
  rintro t ⟨m,ys,rfl,le,lc,z,hys,slice,u⟩
  refine ⟨_,u,?_⟩
  apply bindKnown _ (numTest p _ m 0)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (m=0),m=0,lookupFast rfl,rfl,?_,?_⟩
  · intro h
    subst m
    exact returnVar (lookupFast rfl) (stop ys hys (z rfl))
  intro ne
  have hx : (payload cs pos m).length = m := by simp [payload,TAKE,DROP,MAP]; omega
  have lt : 4+m ≤ ys.length := by
    rw [← slice] at hx
    simp [TAKE,DROP] at hx
    omega
  have cp := frameLeft (IOx fs_ffi_part (bumpFD fd fs m)) (Word8ArrayProof.w8array_copy_spec p ys
    iobuff_loc 4 (NUM_v 4) m (NUM_v m) out b off (NUM_v off) ⟨rfl,rfl,rfl,lt,by omega⟩)
  rw [slice] at cp
  apply bindKnown (UNIT_v ()) cp
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))))
  apply bindKnown _ (addNums p _ count m)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (numSub p _ n m le)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindKnown _ (addNums p _ off m)
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  have next := more m ys hys (Nat.pos_of_ne_zero ne) le lc
  unfold insert_atI at next
  rw [show LENGTH (payload cs pos m) = m from hx] at next
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
    (moreArgs (lookupFast rfl) rfl)),next⟩

theorem stepPosition (fs : IO_fs) (fd : Nat) (cs : List char) (pos m : Nat)
    (hc : get_fd_content fs fd = some (cs,pos)) :
    bumpFD fd fs m = fsupdate fs fd 1 (pos+m) cs := by
  have e := fsupdate_unchanged fs fd cs pos hc
  cases d : ALOOKUP fs.infds fd with
  | none => simp [get_fd_content,d,OPTION_BIND] at hc
  | some u =>
    obtain ⟨ino,md,q⟩ := u
    cases g : ALOOKUP fs.inode_tbl ino with
    | none => simp [get_fd_content,d,OPTION_BIND,g] at hc
    | some l =>
      simp [get_fd_content,d,g,OPTION_BIND] at hc
      obtain ⟨rfl,rfl⟩ := hc
      have a := congrArg IO_fs.inode_tbl e
      simp only [fsupdate,d] at a
      simp only [bumpFD,fsupdate,d,a]
      have tail : THE (LDROP 1 fs.numchars) = THE (LTL fs.numchars) := by
        rw [LDROP]
        cases LTL fs.numchars <;> rfl
      rw [tail]
      have aux {α β : Type} (xs : List (α × β)) (k : α) (f g : β → β)
          (h : ∀ v, ALOOKUP xs k = some v → f v = g v) :
          AFUPDKEY k f xs = AFUPDKEY k g xs := by
        induction xs with
        | nil => rfl
        | cons p l ih =>
          obtain ⟨x,y⟩ := p
          by_cases z : k = x
          · subst k; simp [AFUPDKEY,h y (by simp [ALOOKUP])]
          simp [AFUPDKEY,z,ih (by intro v hv; exact h v (by simpa [ALOOKUP,Ne.symm z] using hv))]
      congr 1
      apply aux
      intro y h
      rw [d] at h
      cases h
      simp [PAIR_MAP,K,I,Nat.add_comm]

theorem rawLoop (p : ffi_proj φ) (inj : ∀ a b, encode a = encode b → a = b)
    (fd : Nat) (b f : v) (cs : List char) (lt : fd < 256^8) (step : rawStep p fd b f)
    (n off pos count : Nat) (fs : IO_fs) (out xs : List word8) (Q : res → hprop)
    (bd : n+off ≤ out.length) (sz : 2052 ≤ xs.length) (wf : wfFS fs)
    (hc : get_fd_content fs fd = some (cs,pos)) (hm : get_mode fs fd = some ReadMode)
    (done : ∀ k ys, 2052 ≤ List.length ys →
      SEP_IMP (block (fsupdate fs fd k (pos+min n (cs.length-pos)) cs)
        ys b (insert_atI (payload cs pos n) off out)) (Q (.Val (NUM_v (count+min n (cs.length-pos)))))) :
    app p f [NUM_v off,NUM_v n,NUM_v count] (block fs xs b out) Q := by
  induction n using Nat.strongRecOn generalizing off pos count fs out xs with
  | ind n ih =>
    refine step fs out xs cs pos n off count Q bd sz
      (readBlock p fs fd b out cs pos n xs lt (decodeFs inj fs) wf hc hm sz) ?_ ?_
    · intro ys hy z
      have emp : payload cs pos n = [] := by
        rcases z with h|rfl
        · simp [payload,TAKE,DROP,MAP,h]
        · rfl
      have a := done 1 ys hy
      rw [emp,insert_atI_NIL,show min n (cs.length-pos) = 0 by omega,Nat.add_zero count,
        ← stepPosition fs fd cs pos 0 hc] at a
      exact a
    intro m ys hy pm mn mc
    have len : (payload cs pos m).length = m := by simp [payload,TAKE,DROP,MAP]; omega
    rw [stepPosition _ _ _ _ _ hc]
    refine ih (n-m) (by omega) (off+m) (pos+m) (count+m) _ _ ys ?_ hy
      (writeWf wf hc _ _ _) (get_fd_content_fsupdate _ _ _ _ _ _ hc)
      ((get_mode_fsupdate ..).trans hm) ?_
    · simp only [insert_atI,TAKE,DROP,LENGTH,List.length_append,List.length_take,List.length_drop,len]
      omega
    intro k zs hz
    have join : payload cs pos m ++ payload cs (pos+m) (n-m) = payload cs pos n := by
      have h := List.take_append_drop m (payload cs pos n)
      simp only [payload,TAKE,DROP,List.take_take,Nat.min_eq_left mn,List.drop_take,List.drop_drop] at h
      exact h
    rw [insert_atI_insert_atI _ _ _ _ _ (congrArg (off + ·) len.symm),join,
      fsupdate_o _ _ _ _ _ _ _ _ wf.2.2,
      show pos+m+min (n-m) (cs.length-(pos+m)) = pos+min n (cs.length-pos) by omega,
      show count+m+min (n-m) (cs.length-(pos+m)) = count+min n (cs.length-pos) by omega]
    exact done (1+k) zs hz
end Aux.M7PartA
