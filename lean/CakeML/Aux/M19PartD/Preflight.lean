import CakeML.Aux.M19PartD.InstallState

noncomputable section
open Classical HOL
open data_to_word (config adjust_var)
open data_to_word_gcProof data_to_word_memoryProof
open data_to_word_assign_commonProof
open dataSem (v)
open wordSem (word_loc Word)
open backendProps (option_le)
open sptree (lookup insert)
namespace Aux.M19PartD

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)}

open asm (arch_width_bits arch_shift arch_bytes)
open wordSem (evaluate word_exp get_var set_var)
open data_to_word (real_addr shift_length adjust_sets)
open mlstring (mlstring mlit)
open ffi (ffi_state call_FFI ExtCall FFI_return FFI_final)
open closLang (FFI)
open semanticPrimitives (Rval Rerr Rabort Rffi_error)

open data_to_word (InstallData_code InstallData_location Install_code Install_location list_Seq)
open data_to_word_assign_miscProof (w2w_upper)
open backend_common (nil_tag cons_tag)
open misc (fromList2 good_dimindex)

open backend_common (metadata bytes_to_mlstring data_num_stubs)
open data_to_word (compile_part stubs_md stubs)
open misc (shift_seq)
open stackLang (BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd)
open wordSem (Loc)

open wordSem (NotEnoughSpace)
open wordLang (prog)
open data_to_word (GiveUp BignumHalt ShiftVar)

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem temps_rel {ls : spt (word_loc α)} (hr : state_rel c l1 l2 s t none locs)
    (h : temps t.locals ls) : state_rel c l1 l2 s {t with locals := ls} none locs := by
  rcases hr with ⟨a,b,d,e,f,g,o,i,j,k,gl,z,vars,p,q,r,u,sz,lsz,lim,hm⟩
  refine ⟨a,b,d,e,f,g,o,i,j,k,gl,fun _ => h.1.trans (z rfl),?_,p,q,r,u,sz,lsz,lim,?_⟩
  · intro n hv
    change IS_SOME (lookup (adjust_var n) ls)
    rw [h.2.1]
    exact vars n hv
  · have he := h.2.2.1 s.locals
    unfold join_env_locals at he
    simp only [he]
    exact hm

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem seq_stop {p : prog} {u : wordSem.state α γ ffi} (q : prog)
    (h : evaluate (p,t) = (some NotEnoughSpace,u)) :
    evaluate (.Seq p q,t) = (some NotEnoughSpace,(wordSem.fix_clock t (some (NotEnoughSpace (α := α)),u)).2) := by
  rw [evaluate,h]
  simp [wordSem.fix_clock]

def short (t : wordSem.state α γ ffi) (p : prog) :=
  ∃ r, evaluate (p,t) = (some NotEnoughSpace,r) ∧ r.ffi = t.ffi

theorem lower {ls : spt (word_loc α)} {x y : word α}
    (hr : state_rel c l1 l2 s t none locs)
    (h : temps t.locals ls)
    (h3 : lookup 3 ls = some (Word x)) (h5 : lookup 5 ls = some (Word y)) (q : prog) :
    short {t with locals := ls} (.Seq (.If .Lower 3 (.Reg 5) GiveUp .Skip) q) ∨
      (w2n y ≤ w2n x ∧ evaluate (.Seq (.If .Lower 3 (.Reg 5) GiveUp .Skip) q,{t with locals := ls}) =
        evaluate (q,{t with locals := ls})) := by
  let r := {t with locals := ls}
  have e : evaluate (.If .Lower 3 (.Reg 5) GiveUp .Skip,r) =
      if w2n x < w2n y then evaluate (GiveUp,r) else (none,r) := by
    rw [evaluate]
    simp only [wordSem.get_var_imm,get_var,r,h3,h5,wordSem.word_cmp,word_lo]
    simp only [show ∀ u : wordSem.state α γ ffi, evaluate (.Skip,u) = (none,u) by intro u; rw [evaluate]]
  split at e
  · obtain ⟨u,hu,hf,ht,_⟩ := evaluate_GiveUp2 _ _ _ _ _ _ (temps_rel hr h)
    exact .inl ⟨_,seq_stop q (e.trans hu),hf.trans ht.symm⟩
  · exact .inr ⟨Nat.le_of_not_lt (by assumption),seq q e rfl rfl⟩

omit [Nonempty γ] [Nonempty ffi] in
theorem count_shift (t : wordSem.state α γ ffi) {n : Nat} (hs : data_to_word.small_int (dimindex α) (int_of_num n)) :
    word_lsr (Smallnum (α := α) (int_of_num n)) 1 = n2w n ∧ n < dimword α := by
  have e : Smallnum (α := α) (int_of_num n) = n2w (2*n) := by
    rw [Smallnum_i2w,show int_of_num 2 * int_of_num n = Int.ofNat (2*n) from (Int.natCast_mul 2 n).symm]
    have h := iconst t (2*n)
    rw [word_exp] at h
    exact word_loc.Word.inj (Option.some.inj h)
  have hlt : n < 2^dimindex α / 4 := Int.ofNat_lt.mp hs.2
  refine ⟨?_,by unfold dimword; omega⟩
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp [word_lsr,n2w,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show 2*n < 2^dimindex α by omega),Nat.mod_eq_of_lt (show n < 2^dimindex α by omega)]

theorem capacity (n : Nat) (ha : arch_width_bits c.arch_width = dimindex α) :
    w2n (word_lsr (word_mul (bytes_in_word (α := α)) (n2w n)) (arch_shift c.arch_width)) ≤ n := by
  have e : (word_mul (bytes_in_word (α := α)) (n2w n)) = n2w (arch_bytes c.arch_width * n) := by
    rw [← show (n2w (arch_bytes c.arch_width) : word α) = bytes_in_word from arch_bytes_word c ha]
    simp [word_mul,n2w,BitVec.ofNat_mul]
  rw [e]
  simp only [w2n,n2w,word_lsr,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  have h := Nat.mod_le (arch_bytes c.arch_width * n) (2 ^ dimindex α)
  cases he : c.arch_width <;> simp [he,arch_shift,arch_bytes] at * <;> omega

def checkData (c : config) (k : Nat) (q : prog) :=
  (BignumHalt (adjust_var k)).Seq <|
    (prog.Assign 1 (.Lookup BitmapBuffer)).Seq <|
    (prog.Assign 3 (.Op .Sub [.Lookup BitmapBufferEnd,.Var 1])).Seq <|
    (prog.Assign 5 (ShiftVar (arch_width_bits c.arch_width) .Lsr (adjust_var k) 1)).Seq <|
    (prog.Assign 3 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_shift c.arch_width))).Seq <|
    .Seq (.If .Lower 3 (.Reg 5) GiveUp .Skip) q

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem shiftVar_r {i k : Nat} {w : word α}
    (ha : arch_width_bits c.arch_width = dimindex α)
    (hv : get_var i t = some (Word w)) (h : 0 < k) (h' : k < dimindex α) :
    word_exp t (ShiftVar (arch_width_bits c.arch_width) .Lsr i k) =
      some (Word (word_lsr w k)) := by
  simp only [ShiftVar,reduceCtorEq,if_false,ha,Nat.ne_of_gt h,Nat.not_le.mpr h']
  exact shift_r (var_exp hv) h'

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem diff {i : Nat} {k : stackLang.store_name} {x y : word α}
    (he : FLOOKUP t.store k = some (Word (word_add x y))) (hi : get_var i t = some (Word x)) :
    word_exp t (.Op .Sub [.Lookup k,.Var i]) = some (Word y) := by
  rw [sub (look (t := t) he) (var_exp hi)]
  simp [word_sub,word_add,BitVec.add_comm x,BitVec.add_sub_cancel]

theorem data_check {n k : Nat} {u : word_loc α} {xs : List (v × word_loc α)}
    (hr : state_rel c l1 l2 s t none locs)
    (hu : get_var (adjust_var k) t = some u)
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((.Number (int_of_num n),u)::xs)) (q : prog) :
    short t (checkData c k q) ∨
    (n ≤ t.data_buffer.space_left ∧ n < dimword α ∧
      ∃ ls, temps t.locals ls ∧ evaluate (checkData c k q,t) = evaluate (q,{t with locals := ls})) := by
  have hd := hr.2.2.2.2.2.2.2.1
  have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  change arch_width_bits c.arch_width = dimindex α at ha
  obtain ⟨w,rfl,hbit⟩ := memory_rel_any_Number_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hd,hm⟩
  obtain ⟨r,he,hf,ht,_⟩ := evaluate_BignumHalt2 _ _ _ _ _ _ _ _ ⟨hr,hu⟩
  rw [hbit] at he
  split at he
  · exact Or.inl ⟨_,seq_stop _ he,hf.trans ht.symm⟩
  rename_i hs
  rw [not_not] at hs
  have eq := memory_rel_Number_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hd,hs,hm⟩
  cases word_loc.Word.inj eq
  obtain ⟨hval,hlt⟩ := count_shift t hs
  obtain ⟨_,_,_,_,hb,hend,_⟩ := hr.2.2.2.2.2.2.1
  let avail := word_mul (bytes_in_word (α := α)) (n2w t.data_buffer.space_left)
  let t1 := set_var 1 (Word t.data_buffer.position) t
  let t2 := set_var 3 (Word avail) t1
  let t3 := set_var 5 (Word (n2w n)) t2
  let t4 := set_var 3 (Word (word_lsr avail (arch_shift c.arch_width))) t3
  have h1 := asgn 1 (look (t := t) hb)
  have hv1 : get_var 1 t1 = some (Word t.data_buffer.position) := by simp [get_var,t1,set_var,Aux.lookup_insert]
  have h2 := asgn 3 (diff (t := t1) (k := BitmapBufferEnd) (y := avail) hend hv1)
  have hl2 : temps t.locals t2.locals :=
    temps_add (temps_add (temps_refl _) 1 _ (by simp [ODD])) 3 _ (by simp [ODD])
  have hv2 : get_var (adjust_var k) t2 = some (Word (Smallnum (int_of_num n))) := (hl2.2.1 k).trans hu
  have h3 := asgn 5 (shiftVar_r (k := 1) ha hv2 (by omega) (by unfold good_dimindex at hd; omega))
  rw [hval] at h3
  have hv3 : get_var 3 t3 = some (Word avail) := by simp [get_var,t3,t2,set_var,Aux.lookup_insert]
  have h4 := asgn 3 (shiftVar_r (k := arch_shift c.arch_width) ha hv3
    (by cases c.arch_width <;> decide) (by rw [← ha]; cases c.arch_width <;> decide))
  have hl4 : temps t.locals t4.locals :=
    temps_add (temps_add hl2 5 _ (by simp [ODD])) 3 _ (by simp [ODD])
  have e : evaluate (checkData c k q,t) = evaluate (.Seq (.If .Lower 3 (.Reg 5) GiveUp .Skip) q,t4) := by
    rw [checkData,seq _ he rfl rfl,seq _ h1 rfl rfl,seq _ h2 rfl rfl,seq _ h3 rfl rfl,seq _ h4 rfl rfl]
  rcases lower (x := word_lsr avail (arch_shift c.arch_width)) (y := n2w n) hr hl4
    (by simp [t4,set_var,Aux.lookup_insert]) (by simp [t4,t3,set_var,Aux.lookup_insert]) q with h|⟨hle,hq⟩
  · obtain ⟨u,hu,hf⟩ := h
    exact .inl ⟨_,e.trans hu,hf⟩
  · have hn : w2n (n2w (α := α) n) = n := Nat.mod_eq_of_lt hlt
    rw [hn] at hle
    exact .inr ⟨Nat.le_trans hle (capacity _ ha),hlt,_,hl4,e.trans hq⟩

structure ByteInfo (c : config) (t : wordSem.state α γ ffi) (pw x raw : word α) (bs : List word8) : Prop where
  addr : get_real_addr c t.store pw = some x
  bound : bs.length < dimword α
  load : ∀ (u : wordSem.state α γ ffi) i, t.memory = u.memory → t.mdomain = u.mdomain →
    get_var i u = some (Word x) → word_exp u (shiftCount c (.Var i)) = some (Word raw)
  size : ∀ (u : wordSem.state α γ ffi) i, get_var i u = some (Word raw) →
    word_exp u (subBytes c i) = some (Word (n2w bs.length))
  read : misc.read_bytearray (word_add x bytes_in_word) (w2n (n2w (α := α) bs.length))
    (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) = some bs

def checkCode (c : config) (a : Nat) (q : prog) :=
  (prog.Assign 1 (.Lookup CodeBuffer)).Seq <|
  (prog.Assign 3 (.Op .Sub [.Lookup CodeBufferEnd,.Var 1])).Seq <|
  (prog.Assign 5 (real_addr c (adjust_var a))).Seq <|
  (prog.Assign 5 (shiftCount c (.Var 5))).Seq <|
  (prog.Assign 5 (subBytes c 5)).Seq <|
  (prog.If .Lower 3 (.Reg 5) GiveUp .Skip).Seq <|
  .Seq (.Assign 1 (.Lookup BitmapBuffer)) q

theorem code_check {pw x raw : word α} {bs : List word8} {ls : spt (word_loc α)} {a : Nat}
    (hr : state_rel c l1 l2 s t none locs) (hl : temps t.locals ls)
    (hu : get_var (adjust_var a) t = some (Word pw)) (bi : ByteInfo c t pw x raw bs) (q : prog) :
    short {t with locals := ls} (checkCode c a q) ∨
    (bs.length ≤ t.code_buffer.space_left ∧
      ∃ ls', temps t.locals ls' ∧ lookup 1 ls' = some (Word t.data_buffer.position) ∧
        evaluate (checkCode c a q,{t with locals := ls}) = evaluate (q,{t with locals := ls'})) := by
  have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ (mem hr)
  obtain ⟨_,_,hb,hend,hd,_⟩ := hr.2.2.2.2.2.2.1
  let t0 := {t with locals := ls}
  let t1 := set_var 1 (Word t.code_buffer.position) t0
  let t2 := set_var 3 (Word (n2w t.code_buffer.space_left)) t1
  let t3 := set_var 5 (Word x) t2
  let t4 := set_var 5 (Word raw) t3
  let t5 := set_var 5 (Word (n2w bs.length)) t4
  let t6 := set_var 1 (Word t.data_buffer.position) t5
  have h1 := asgn 1 (look (t := t0) (k := CodeBuffer) (a := Word t.code_buffer.position) hb)
  have hv1 : get_var 1 t1 = some (Word t.code_buffer.position) := by simp [get_var,t1,set_var,Aux.lookup_insert]
  have h2 := asgn 3 (diff (t := t1) (k := CodeBufferEnd) (y := n2w t.code_buffer.space_left) hend hv1)
  have hl2 : temps t.locals t2.locals :=
    temps_add (temps_add hl 1 _ (by simp [ODD])) 3 _ (by simp [ODD])
  have hv2 : get_var (adjust_var a) t2 = some (Word pw) := (hl2.2.1 a).trans hu
  have h3 := asgn 5 (get_real_addr_lemma _ _ _ _ x
    ⟨hr.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1,ha,hv2,bi.addr⟩)
  have h4 := asgn 5 (bi.load t3 5 rfl rfl (by simp [t3,get_var,set_var,Aux.lookup_insert]))
  have h5 := asgn 5 (bi.size t4 5 (by simp [t4,get_var,set_var,Aux.lookup_insert]))
  have hl5 : temps t.locals t5.locals :=
    temps_add (temps_add (temps_add hl2 5 _ (by simp [ODD])) 5 _ (by simp [ODD])) 5 _ (by simp [ODD])
  let rest := prog.Seq (.Assign 1 (.Lookup BitmapBuffer)) q
  have e : evaluate (checkCode c a q,t0) =
      evaluate (.Seq (.If .Lower 3 (.Reg 5) GiveUp .Skip) rest,t5) := by
    rw [checkCode,seq _ h1 rfl rfl,seq _ h2 rfl rfl,seq _ h3 rfl rfl,seq _ h4 rfl rfl,seq _ h5 rfl rfl]
  rcases lower (x := n2w t.code_buffer.space_left) (y := n2w bs.length) hr hl5
    (by simp [t5,t4,t3,t2,set_var,Aux.lookup_insert]) (by simp [t5,set_var,Aux.lookup_insert]) rest with h|⟨hle,hq⟩
  · obtain ⟨u,hu,hf⟩ := h
    exact .inl ⟨_,e.trans hu,hf⟩
  · have hn : w2n (n2w (α := α) bs.length) = bs.length := Nat.mod_eq_of_lt bi.bound
    rw [hn] at hle
    have h6 := asgn 1 (look (t := t5) (k := BitmapBuffer) (a := Word t.data_buffer.position) hd)
    have ht6 : temps t.locals t6.locals := temps_add hl5 1 _ (by simp [ODD])
    exact .inr ⟨Nat.le_trans hle (Nat.mod_le _ _),_,ht6,
      by simp [t6,set_var,Aux.lookup_insert],e.trans (hq.trans (seq q h6 rfl rfl))⟩

end Aux.M19PartD
