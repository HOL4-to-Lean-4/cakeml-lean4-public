import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.Semantics.TargetProps

namespace Aux.M17PartH
open HOL labSem Classical
open targetSem (machine_config machine_result)
open targetProps (shift_interfer find_next_interference)
open lab_to_target (config)

theorem asm_inst_oracles {α β φ : Type} (i : asm.inst) (s : state α β φ) :
    (asm_inst i s).io_regs = s.io_regs ∧
    (asm_inst i s).io_fp_regs = s.io_fp_regs ∧
    (asm_inst i s).cc_regs = s.cc_regs ∧
    (asm_inst i s).cc_fp_regs = s.cc_fp_regs ∧
    (asm_inst i s).ffi = s.ffi := by
  let view := fun t : state α β φ => (t.io_regs, t.io_fp_regs, t.cc_regs, t.cc_fp_regs, t.ffi)
  suffices h : view (asm_inst i s) = view s by simpa only [view, Prod.mk.injEq] using h
  have ha : ∀ b (t : state α β φ), view (labSem.assert b t) = view t := fun _ _ => rfl
  have hr : ∀ r w (t : state α β φ), view (upd_reg r w t) = view t := fun _ _ _ => rfl
  have hm : ∀ a w (t : state α β φ), view (upd_mem a w t) = view t := fun _ _ _ => rfl
  have hf : ∀ r w (t : state α β φ), view (upd_fp_reg r w t) = view t := fun _ _ _ => rfl
  have hb : ∀ r b x y (t : state α β φ), view (binop_upd r b x y t) = view t := by
    intro r b x y t
    cases b <;> rfl
  cases i with
  | Skip | Const => rfl
  | Arith x =>
    cases x <;> simp only [asm_inst, arith_upd] <;> (repeat' split) <;> simp only [ha, hr, hb]
  | Mem m r a =>
    cases m <;> simp only [asm_inst, mem_op, mem_load, mem_store, mem_load32, mem_store32,
      mem_load_byte, mem_store_byte] <;> (repeat' split) <;> first | rfl | simp only [ha, hr, hm]
  | FP x =>
    cases x <;> simp only [asm_inst, fp_upd] <;> (repeat' split) <;> simp only [ha, hr, hf]

theorem cast_sub {α : Type} (m n : Nat) :
    (i2w (int_of_num m - int_of_num n) : word α) = word_sub (n2w m) (n2w n) := by
  have num (x : Int) (k : Nat) (hx : x = (k : Int)) : Num x = k := by
    subst x
    unfold Num
    have h := Classical.epsilon_spec (p := fun j : Nat =>
      if 0 ≤ (k : Int) then (k : Int) = j else (k : Int) = -(j : Int)) ⟨k, by simp⟩
    rw [if_pos (by omega)] at h
    omega
  unfold i2w int_of_num word_sub n2w
  split
  · rw [num _ (n - m) (by omega)]
    have he : BitVec.ofNat (dimindex α) n = BitVec.ofNat _ m + BitVec.ofNat _ (n - m) := by
      rw [← BitVec.ofNat_add, show m + (n - m) = n by omega]
    have cancel (x : word α) : x + -x = 0#(dimindex α) := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
    rw [he, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
      cancel, BitVec.zero_add]
  · rw [num _ (m - n) (by omega)]
    have he : BitVec.ofNat (dimindex α) m = BitVec.ofNat _ (m - n) + BitVec.ofNat _ n := by
      rw [← BitVec.ofNat_add, show m - n + n = m by omega]
    rw [he, BitVec.add_sub_cancel]

theorem offset {α : Type} (p : word α) (m n : Nat) :
    word_add (word_add p (n2w n)) (i2w (int_of_num m - int_of_num n)) = word_add p (n2w m) := by
  rw [cast_sub]
  unfold word_add word_sub
  rw [BitVec.add_assoc, BitVec.add_comm (n2w n : word α), BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-n2w n : word α), ← BitVec.sub_eq_add_neg (n2w n), BitVec.sub_self,
    BitVec.add_zero]

theorem back {α : Type} (p : word α) (m n : Nat) :
    word_add (word_add p (n2w n)) (i2w (-int_of_num (n + m))) = word_sub p (n2w m) := by
  have eq : (i2w (-int_of_num (n + m)) : word α) = -n2w (n + m) := by
    simpa [int_of_num, word_sub, n2w] using cast_sub (α := α) 0 (n + m)
  rw [eq]
  simp only [word_add, word_sub, ← BitVec.sub_eq_add_neg, n2w, BitVec.ofNat_add]
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
    ← BitVec.sub_eq_add_neg (p + _), BitVec.add_sub_cancel, BitVec.sub_eq_add_neg]

theorem add_aligned {α : Type} (k : Nat) (x y : word α)
    (hx : word_and x (n2w (2 ^ k - 1)) = n2w 0) (hy : aligned k y) : aligned k (x + y) := by
  have mx : x.toNat % 2 ^ k = 0 := by
    have h := congrArg BitVec.toNat hx
    simp only [word_and, n2w, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod] at h
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    rw [← Nat.and_two_pow_sub_one_eq_mod] at h
    rw [← Nat.and_assoc, Nat.and_comm x.toNat, Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt x.isLt, Nat.and_comm] at h
    exact h
  have my := Aux.w2n_align k y
  rw [show align k y = y from hy] at my
  have ym : y.toNat % 2 ^ k = 0 := by
    unfold w2n at my
    have := Nat.mod_le y.toNat (2 ^ k)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [show (align k (x + y)).toNat = _ from Aux.w2n_align k (x + y)]
  simp only [w2n, BitVec.toNat_add]
  have hm : (x.toNat + y.toNat) % 2 ^ k = 0 := by rw [Nat.add_mod, mx, ym]; simp
  by_cases h : k ≤ dimindex α
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), hm, Nat.sub_zero]
  · have hd := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_ge h)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hd)] at mx
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hd)] at ym
    simp [mx, ym]

open ffi (ffiname ExtCall FFI_return call_FFI)
open misc (read_bytearray shift_seq)
open lab_to_target (get_ffi_index)
open wordSem (mem_load_byte_aux Word write_bytearray)

theorem subset_ext (name : mlstring.mlstring) (xs ys : List ffiname)
    (h : misc.list_subset (FILTER (fun x => ∃ s, x = ExtCall s) xs) ys)
    (hm : MEM (ExtCall name) xs) : MEM (ExtCall name) ys := by
  unfold misc.list_subset at h
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [FILTER] at h
    rcases List.mem_cons.mp hm with he | he
    · subst x
      rw [if_pos ⟨_, rfl⟩] at h
      exact h.1
    · split at h
      · exact ih h.2 he
      · exact ih h he

theorem prefix_index (x : ffiname) (xs : List ffiname) (i : Nat)
    (hm : MEM x xs) (h : get_ffi_index xs x < i) :
    get_ffi_index (TAKE i xs) x = get_ffi_index xs x := by
  unfold get_ffi_index at *
  obtain ⟨j, he, _, _⟩ := misc.find_index_MEM xs x 0 hm
  rw [Nat.zero_add] at he
  rw [he, misc.the] at h ⊢
  by_cases hi : xs.length ≤ i
  · rw [TAKE, List.take_of_length_le hi, he, misc.the]
  rw [← List.take_append_drop i xs, Aux.find_index_append] at he
  cases e : misc.find_index x (xs.take i) 0 with
  | none =>
    rw [e] at he
    have bound := (misc.find_index_LESS_LENGTH _ _ _ _ he).1
    simp only [List.length_take] at bound
    omega
  | some l =>
    rw [e] at he
    cases he
    simp [misc.the]

theorem byte_read {α β δ : Type} (mc : machine_config α β δ) (t : asmSem.asm_state α) (m : β)
    (tr : asmProps.target_state_rel mc.target t m) (dom : mc.prog_addresses = t.mem_domain)
    (r l : Nat) (pr : asm.reg_ok r mc.target.config) (pl : asm.reg_ok l mc.target.config) :
    targetSem.read_ffi_bytearray mc r l m =
      read_bytearray (t.regs r) (w2n (t.regs l)) (fun a => if IN a mc.prog_addresses then some (t.mem a) else none) := by
  rw [targetSem.read_ffi_bytearray, tr.2.2.2.1 _ pr, tr.2.2.2.1 _ pl]
  congr 1
  funext a
  split
  · rename_i h
    rw [tr.2.2.1 a (by rwa [← dom])]
  · rfl

noncomputable def after_call {α φ : Type} (s : state α config φ) (name : mlstring.mlstring)
    (w : word α) (j : Nat) (st : ffi.ffi_state φ) (out : List word8) : state α config φ :=
  { s with
    regs := fun a => targetSem.get_reg_value (s.io_regs 0 (ExtCall name) a) (s.regs a) Word
    fp_regs := s.io_fp_regs 0
    mem := write_bytearray w out s.mem s.mem_domain s.be
    pc := j, ffi := st, io_regs := shift_seq 1 s.io_regs, io_fp_regs := shift_seq 1 s.io_fp_regs
    clock := s.clock - 1 }

theorem ext_cases {α φ : Type} (s : state α config φ) (name : mlstring.mlstring)
    (off : Int) (bs : List word8) (len : Nat) (res : machine_result) (s' : state α config φ)
    (pos : s.clock ≠ 0) (hf : asm_fetch s = some (labLang.LabAsm (labLang.CallFFI name) off bs len))
    (ev : evaluate s = (res, s')) (ne : res ≠ .Error) :
    ∃ u v w z a b j xs ys,
      s.regs s.len_reg = Word u ∧ s.regs s.ptr_reg = Word v ∧
      s.regs s.len2_reg = Word w ∧ s.regs s.ptr2_reg = Word z ∧
      s.regs s.link_reg = wordSem.Loc a b ∧ loc_to_pc a b s.code = some j ∧
      read_bytearray v (w2n u) (mem_load_byte_aux s.mem s.mem_domain s.be) = some xs ∧
      read_bytearray z (w2n w) (mem_load_byte_aux s.mem s.mem_domain s.be) = some ys ∧
      match call_FFI s.ffi (ExtCall name) xs ys with
      | .FFI_final outcome => (machine_result.Halt (.FFI_outcome outcome), s) = (res, s')
      | .FFI_return st out => evaluate (after_call s name z j st out) = (res, s') := by
  rw [evaluate, if_neg pos, hf] at ev
  simp only at ev
  cases e1 : s.regs s.len_reg <;> simp only [e1] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases e2 : s.regs s.ptr_reg <;> simp only [e2] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases e3 : s.regs s.len2_reg <;> simp only [e3] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases e4 : s.regs s.link_reg <;> simp only [e4] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases e5 : s.regs s.ptr2_reg <;> simp only [e5] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  split at ev
  · exact (ne (congrArg Prod.fst ev).symm).elim
  rename_i xs hx
  split at ev
  · exact (ne (congrArg Prod.fst ev).symm).elim
  rename_i ys hy
  split at ev
  · exact (ne (congrArg Prod.fst ev).symm).elim
  rename_i j hj
  refine ⟨_, _, _, _, _, _, j, xs, ys, rfl, rfl, rfl, rfl, rfl, hj, hx, hy, ?_⟩
  split at ev <;> rename_i h <;> rw [h] <;> exact ev

open ffi (shmem_op MappedRead MappedWrite SharedMem)
open asm (Addr)
open lab_to_target (get_memop_info)

noncomputable def payload {α : Type} (op : shmem_op) (nb : word8) (v a : word α) : List word8 :=
  if op = MappedRead then word_to_bytes a False else
    (if nb = n2w 0 then word_to_bytes v False else word_to_bytes_aux (w2n nb) v False) ++ word_to_bytes a False

noncomputable def after_shared {α φ : Type} (s : state α config φ) (op : shmem_op) (r : Nat)
    (st : ffi.ffi_state φ) (data : List word8) : state α config φ :=
  { s with
    regs := if op = MappedRead then UPDATE r (Word (word_of_bytes False (n2w 0) data)) s.regs else s.regs
    pc := s.pc + 1, ffi := st, clock := s.clock - 1
    io_regs := shift_seq 1 s.io_regs, io_fp_regs := shift_seq 1 s.io_fp_regs }

theorem read_small (n : Nat) (hn : n < 256) : w2n (n2w n : word8) = n := by
  simp only [w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8]
  exact Nat.mod_eq_of_lt hn

theorem ne_small (i j : Nat) (hi : i < 256) (hj : j < 256) (ne : i ≠ j) :
    (n2w i : word8) ≠ n2w j := by
  intro h
  exact ne ((read_small _ hi).symm.trans ((congrArg w2n h).trans (read_small _ hj)))

theorem valid_code {α β δ : Type} (mc : machine_config α β δ) (ms : β)
    (m : asm.memop) (r : Nat) (a : asm.addr) (pc : word α)
    (mem : misc.bytes_in_memory (mc.target.get_pc ms) (mc.target.config.encode (.Inst (.Mem m r a)))
      (mc.target.get_byte ms) mc.prog_addresses) :
    let (op, nb) := get_memop_info m
    (op = MappedRead → targetSem.is_valid_mapped_read (mc.target.get_pc ms) nb a r pc mc.target ms mc.prog_addresses) ∧
    (op = MappedWrite → targetSem.is_valid_mapped_write (mc.target.get_pc ms) nb a r pc mc.target ms mc.prog_addresses) := by
  have z1 := ne_small 0 1 (by decide) (by decide) (by decide)
  have t1 := ne_small 2 1 (by decide) (by decide) (by decide)
  have t0 := ne_small 2 0 (by decide) (by decide) (by decide)
  have f1 := ne_small 4 1 (by decide) (by decide) (by decide)
  have f0 := ne_small 4 0 (by decide) (by decide) (by decide)
  have f2 := ne_small 4 2 (by decide) (by decide) (by decide)
  cases m <;> simp only [get_memop_info, targetSem.is_valid_mapped_read, targetSem.is_valid_mapped_write,
    show (0 : word8) = n2w 0 from rfl, show (1 : word8) = n2w 1 from rfl,
    show (2 : word8) = n2w 2 from rfl, show (4 : word8) = n2w 4 from rfl,
    z1, t1, t0, f1, f0, f2, if_true, if_false, reduceCtorEq, false_implies,
    true_implies, and_true, true_and] <;> exact mem

theorem shared_cases {α φ : Type} (s : state α config φ) (m : asm.memop) (r b : Nat) (off : Int)
    (bs : List word8) (len : Nat) (res : machine_result) (s' : state α config φ)
    (pos : s.clock ≠ 0) (hf : asm_fetch s = some (labLang.Asm (.ShareMem m r (Addr b off)) bs len))
    (ev : evaluate s = (res, s')) (ne : res ≠ .Error)
    (hd : misc.good_dimindex α)
    (closed : ∀ a, IN (byte_align a) s.shared_mem_domain → IN a s.shared_mem_domain)
    (x y : word α) (base : ∀ w, s.regs b = Word w → x = w)
    (reg : ∀ w, s.regs r = Word w → y = w) :
    let (op, nb) := get_memop_info m
    let a := word_add x (i2w off)
    (nb = n2w 0 → w2n a % (dimindex α / 8) = 0) ∧ IN a s.shared_mem_domain ∧
      match call_FFI s.ffi (SharedMem op) [nb] (payload op nb y a) with
      | .FFI_final f => (machine_result.Halt (.FFI_outcome f), s) = (res, s')
      | .FFI_return st data => evaluate (after_shared s op r st data) = (res, s') := by
  rw [evaluate, if_neg pos, hf] at ev
  obtain ⟨result, hop, run⟩ : ∃ result, share_mem_op m r (Addr b off) s = some result ∧
      match result with
      | (.FFI_return _ _, t) =>
        evaluate {t with io_regs := shift_seq 1 t.io_regs, io_fp_regs := shift_seq 1 t.io_fp_regs} = (res, s')
      | (.FFI_final f, t) => (machine_result.Halt (.FFI_outcome f), t) = (res, s') := by
    simp only at ev
    split at ev
    · exact (ne (congrArg Prod.fst ev).symm).elim
    · rename_i h; exact ⟨_, h, ev⟩
    · rename_i h; exact ⟨_, h, ev⟩
  clear ev
  have ev := hop
  cases eb : s.regs b with
  | Loc =>
    cases m <;> simp only [share_mem_op, share_mem_load, share_mem_store, addr, eb] at ev
    all_goals try cases er : s.regs r <;> simp only [er] at ev
    all_goals contradiction
  | Word v =>
    specialize base _ eb
    subst v
    have e1 := ne_small 1 0 (by decide) (by decide) (by decide)
    have e2 := ne_small 2 0 (by decide) (by decide) (by decide)
    have e4 := ne_small 4 0 (by decide) (by decide) (by decide)
    have small (n : Nat) (hn : n ≤ 4) : TAKE n (word_to_bytes y False) = word_to_bytes_aux n y False := by
      rcases hd with hd|hd <;> simp only [word_to_bytes, hd, TAKE]
      all_goals
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    cases m <;> simp only [share_mem_op, share_mem_load, share_mem_store, addr, eb,
      Nat.succ_ne_zero, if_true, if_false] at ev
    case' Store | Store8 | Store16 | Store32 =>
      cases er : s.regs r
      case Loc => rw [er] at ev; contradiction
      rename_i w
      rw [er] at ev
      have eq := reg _ er
      subst w
      dsimp only at ev
    all_goals
      simp only [get_memop_info, payload, show (0 : word8) = n2w 0 from rfl,
        show (1 : word8) = n2w 1 from rfl, show (2 : word8) = n2w 2 from rfl,
        show (4 : word8) = n2w 4 from rfl, if_true, if_false, reduceCtorEq, e1, e2, e4,
        read_small 1 (by decide), read_small 2 (by decide), read_small 4 (by decide)]
      split at ev
      · rename_i valid
        refine ⟨?_, ?_, ?_⟩
        · first | exact fun _ => valid.1 | exact fun h => False.elim h
        · first | exact valid.2 | exact closed _ valid
        · try simp only [APPEND, small 1 (by decide), small 2 (by decide), small 4 (by decide)] at ev
          split at ev <;> rename_i h <;> rw [h] <;> cases ev <;>
            simpa only [after_shared, inc_pc, dec_clock, if_true, if_false, reduceCtorEq] using run
      · contradiction

theorem bytes_prefix {α : Type} (a : word α) (xs ys : List word8)
    (m : word α → word8) (d : word α → Prop) :
    misc.bytes_in_memory a (APPEND xs ys) m d → misc.bytes_in_memory a xs m d := by
  induction xs generalizing a with
  | nil => simp [misc.bytes_in_memory]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, misc.bytes_in_memory]
    exact fun h => ⟨h.1, h.2.1, ih _ h.2.2⟩

open labLang (Section sec line)
open backend_common (metadata)

noncomputable def after_install {α φ : Type} (s : state α config φ) (k j : Nat) (prog : List sec)
    (pos len : word α) : state α config φ :=
  { s with
    regs := UPDATE s.ptr_reg (wordSem.Loc k 0) (fun a => targetSem.get_reg_value (s.cc_regs 0 a) (s.regs a) Word)
    fp_regs := s.cc_fp_regs 0, pc := j
    cc_regs := shift_seq 1 s.cc_regs, cc_fp_regs := shift_seq 1 s.cc_fp_regs
    code := APPEND s.code prog, compile_oracle := shift_seq 1 s.compile_oracle
    code_buffer := ⟨pos + len, [], s.code_buffer.space_left - w2n len⟩
    clock := s.clock - 1 }

theorem install_cases {α φ : Type} (s : state α config φ)
    (off : Int) (bs : List word8) (len : Nat) (res : machine_result) (s' : state α config φ)
    (pos : s.clock ≠ 0) (hf : asm_fetch s = some (labLang.LabAsm labLang.Install off bs len))
    (ev : evaluate s = (res, s')) (ne : res ≠ .Error) :
    ∃ u v w a b j bytes cfg k ls md rest cfg',
      s.regs s.ptr_reg = Word u ∧ s.regs s.len_reg = Word v ∧ s.regs s.ptr2_reg = Word w ∧
      s.regs s.link_reg = wordSem.Loc a b ∧ loc_to_pc a b s.code = some j ∧
      read_bytearray u (w2n v) (mem_load_byte_aux s.mem s.mem_domain s.be) = some bytes ∧
      s.code_buffer.buffer = [] ∧ s.code_buffer.position = w ∧ bytes.length ≤ s.code_buffer.space_left ∧
      s.compile_oracle 0 = (cfg, Section k ls md :: rest) ∧
      s.compile cfg (Section k ls md :: rest) = some (bytes, cfg') ∧
      (s.compile_oracle 1).1 = cfg' ∧
      evaluate (after_install s k j (Section k ls md :: rest) w v) = (res, s') := by
  rw [evaluate, if_neg pos, hf] at ev
  simp only [wordSem.code_buffer_install] at ev
  cases link : s.regs s.link_reg <;> simp only [link] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases ep : s.regs s.ptr_reg <;> simp only [ep] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases el : s.regs s.len_reg <;> simp only [el] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  cases ew : s.regs s.ptr2_reg <;> simp only [ew] at ev
  all_goals try exact (ne (congrArg Prod.fst ev).symm).elim
  rename_i a b u v w
  cases rd : read_bytearray u (w2n v) (mem_load_byte_aux s.mem s.mem_domain s.be) with
  | none => simp only [rd] at ev; exact (ne (congrArg Prod.fst ev).symm).elim
  | some bytes =>
    simp only [rd] at ev
    by_cases good : s.code_buffer.buffer = [] ∧ s.code_buffer.position = w ∧ bytes.length ≤ s.code_buffer.space_left
    · simp only [if_pos good] at ev
      cases loc : loc_to_pc a b s.code with
      | none => simp only [loc] at ev; exact (ne (congrArg Prod.fst ev).symm).elim
      | some j =>
        obtain ⟨cfg, prog, oracle⟩ : ∃ cfg prog, s.compile_oracle 0 = (cfg, prog) := ⟨_, _, rfl⟩
        simp only [loc, oracle] at ev
        cases prog with
        | nil => exact (ne (congrArg Prod.fst ev).symm).elim
        | cons sec rest =>
          cases sec with
          | Section k ls md =>
            cases comp : s.compile cfg (Section k ls md :: rest) with
            | none => simp only [comp] at ev; exact (ne (congrArg Prod.fst ev).symm).elim
            | some q =>
              obtain ⟨bytes', cfg'⟩ := q
              simp only [comp] at ev
              split at ev
              · rename_i eq
                obtain ⟨rfl, eq⟩ := eq
                exact ⟨_,_,_,_,_,j,bytes,cfg,k,ls,md,rest,cfg',rfl,rfl,rfl,rfl,loc,rd,
                  good.1,good.2.1,good.2.2,oracle,comp,eq,ev⟩
              · exact (ne (congrArg Prod.fst ev).symm).elim
    · simp only [if_neg good] at ev
      exact (ne (congrArg Prod.fst ev).symm).elim

theorem all_append {α : Type} {P : α → Prop} {xs ys : List α} (h : EVERY P xs) (g : EVERY P ys) :
    EVERY P (APPEND xs ys) := by
  induction xs with
  | nil => exact g
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

theorem all_filter {α : Type} {P : α → Prop} (Q : α → Prop) {xs : List α}
    (h : EVERY P xs) : EVERY P (FILTER Q xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [FILTER]
    split
    · exact ⟨h.1, ih h.2⟩
    · exact ih h.2

theorem subset_union (xs ys zs : List ffiname)
    (h : misc.list_subset (FILTER (fun x => ∃ s, x = ExtCall s) xs) zs)
    (g : misc.list_subset ys zs) :
    misc.list_subset (FILTER (fun x => ∃ s, x = ExtCall s)
      (APPEND ys (FILTER (fun n => ¬MEM n ys) xs))) zs := by
  suffices gen : ∀ (ws : List ffiname), (∀ name, MEM (ExtCall name) ws → MEM (ExtCall name) zs) →
      misc.list_subset (FILTER (fun x => ∃ s, x = ExtCall s) ws) zs by
    apply gen
    intro name hm
    rcases List.mem_append.mp hm with mem | mem
    · exact subset_ext _ ys zs (all_filter _ g) mem
    · apply subset_ext name xs zs h
      clear h hm
      induction xs with
      | nil => exact mem
      | cons x xs ih =>
        rw [FILTER] at mem
        split at mem
        · rcases List.mem_cons.mp mem with eq | rest
          · exact List.mem_cons.mpr (.inl eq)
          · exact List.mem_cons.mpr (.inr (ih rest))
        · exact List.mem_cons.mpr (.inr (ih mem))
  intro ws
  induction ws with
  | nil => intro; trivial
  | cons x ws ih =>
    intro sub
    unfold misc.list_subset
    rw [FILTER]
    have tail := ih fun n hn => sub n (List.mem_cons.mpr (.inr hn))
    split
    · rename_i e
      obtain ⟨n, rfl⟩ := e
      exact ⟨sub n (by simp [MEM]), tail⟩
    · exact tail

theorem fetch_append {pc : Nat} {code : List sec} {x : line}
    (h : asm_fetch_aux pc code = some x) (rest : List sec) :
    asm_fetch_aux pc (APPEND code rest) = some x := by
  induction code generalizing pc with
  | nil => simp [asm_fetch_aux] at h
  | cons s ss ih =>
    cases s with
    | Section k xs md =>
      induction xs generalizing pc with
      | nil =>
        rw [asm_fetch_aux] at h
        simp only [APPEND, List.cons_append, asm_fetch_aux]
        exact ih h
      | cons y ys go =>
        simp only [asm_fetch_aux, APPEND, List.cons_append] at h ⊢
        split at h <;> rename_i lab
        · rw [if_pos lab]; exact go h
        · rw [if_neg lab]
          split at h <;> rename_i pc0
          · rw [if_pos pc0]; exact h
          · rw [if_neg pc0]; exact go h

theorem gen_cons {α : Type} (f : Nat → α) (n : Nat) :
    GENLIST f (n + 1) = f 0 :: GENLIST (fun i => f (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GENLIST, ih, GENLIST, SNOC]

end Aux.M17PartH
