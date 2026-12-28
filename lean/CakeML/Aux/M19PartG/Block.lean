import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Prelude.M19Library

open Classical HOL
noncomputable section
namespace Aux.M19PartG
open sptree

theorem clean {α : Type} (t : spt α) (i : Nat) : lookup i (mk_wf t) = lookup i t := by
  induction t generalizing i with
  | LN | LS => rfl
  | BN l r hl hr | BS l _ r hl hr =>
    rw [mk_wf]
    first | rw [Aux.lookup_mk_BN] | rw [Aux.lookup_mk_BS]
    by_cases h : EVEN i <;> simp [lookup, h, hl, hr]

open wordSem (word_loc Word)
open data_to_word_memoryProof

theorem iNat {α : Type} (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  have hn : Num (Int.ofNat n) = n := by
    unfold Num
    have he := Classical.epsilon_spec (p := fun m : Nat =>
      if 0 ≤ Int.ofNat n then Int.ofNat n = (m : Int) else Int.ofNat n = -(m : Int))
      (show ∃ m : Nat, if 0 ≤ Int.ofNat n then Int.ofNat n = (m : Int) else Int.ofNat n = -(m : Int)
       from ⟨n, by simp⟩)
    rw [if_pos (show 0 ≤ Int.ofNat n from Int.natCast_nonneg n)] at he
    exact (Int.ofNat_inj.mp he).symm
  rw [i2w, if_neg (show ¬Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg n)), hn]

theorem advance {α : Type} (a : word α) (n : Nat) :
    word_add (word_add a (word_mul bytes_in_word (n2w n))) bytes_in_word =
      word_add a (word_mul bytes_in_word (n2w (n+1))) := by
  simp only [word_add, word_mul, n2w, BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc]
  simp

theorem offset0 {α : Type} (a : word α) :
    word_add a (word_mul bytes_in_word (n2w 0)) = a := by
  simp [word_add, word_mul, n2w]

theorem zipAppend {α β : Type} (xs : List α) (ys : List β) (us : List α) (vs : List β)
    (h : LENGTH xs = LENGTH ys) :
    ZIP (xs ++ us, ys ++ vs) = ZIP (xs,ys) ++ ZIP (us,vs) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LENGTH, ZIP]
  | cons x xs ih =>
    cases ys <;> simp_all [LENGTH, ZIP]

theorem takeDropStep {α : Type} [Nonempty α] (l : List α) (i n : Nat)
    (h : i + (n+1) ≤ LENGTH l) :
    TAKE (n+1) (DROP i l) = EL i l :: TAKE n (DROP (i+1) l) := by
  induction i generalizing l with
  | zero => cases l <;> simp_all [LENGTH, TAKE, DROP, EL, HD]
  | succ i ih =>
    cases l with
    | nil => simp [LENGTH] at h
    | cons a l =>
      simp only [LENGTH, List.length_cons] at h
      simpa [TAKE, DROP, EL, TL] using ih l (by unfold LENGTH; omega)

open data_to_word (config encode_header part_to_words)
open asm (arch_width_bits Arch32)
open dataSem (lim_safe_part arch_size)

theorem numAbs (i : Int) : Num (ABS i) = i.natAbs := by
  have h : 0 ≤ ABS i := by unfold ABS; split <;> omega
  have hh : ABS i = (i.natAbs : Int) := by unfold ABS; split <;> omega
  unfold Num
  have he := Classical.epsilon_spec (p := fun m : Nat =>
    if 0 ≤ ABS i then ABS i = (m : Int) else ABS i = -(m : Int))
    (show ∃ m : Nat, if 0 ≤ ABS i then ABS i = (m : Int) else ABS i = -(m : Int)
     from ⟨i.natAbs, by rw [if_pos h, hh]⟩)
  rw [if_pos h] at he
  exact Int.ofNat_inj.mp (he.symm.trans hh)

theorem headerSmall (c : config) (tag len : Nat) (ht : tag ≤ 11)
    (hl : len < 2 ^ c.len_size) (hb : c.len_size + 9 < arch_width_bits c.arch_width) :
    ∃ hd, encode_header c tag len = some hd := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ arch_width_bits c.arch_width - c.len_size - 2 by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 8 ≤ arch_width_bits c.arch_width by omega)
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show c.len_size ≤ arch_width_bits c.arch_width - 4 by omega)
  unfold encode_header
  rw [if_pos (by omega)]
  exact ⟨_, rfl⟩

theorem smallInt (c : config) (i : Int) :
    dataSem.small_num (arch_width_bits c.arch_width = 64) i ↔
    data_to_word.small_int (arch_width_bits c.arch_width) i := by
  cases c.arch_width <;> simp only [arch_width_bits, dataSem.small_num, data_to_word.small_int]
  · rw [if_neg (by decide)]
    rfl
  · rw [if_pos trivial]
    rfl

theorem partSome (c : config) (lims : dataSem.limits) (m : spt (Prop × Int)) (p : closLang.const_part)
    (off : Int) (hb : c.len_size + 9 < arch_width_bits c.arch_width)
    (hl : lims.length_limit = c.len_size) (ha : lims.arch_64_bit = (arch_width_bits c.arch_width = 64))
    (hd : ∀ i : Int, dataSem.bignum_size lims.arch_64_bit i =
       (if c.arch_width = Arch32 then (n2mw i.natAbs : List word32).length
        else (n2mw i.natAbs : List word64).length) + 1)
    (hs : lim_safe_part lims p) : ∃ r, part_to_words c m p off = some r := by
  have he : arch_size lims = arch_width_bits c.arch_width := by
    unfold arch_size
    rw [ha]
    cases c.arch_width <;> simp [arch_width_bits]
  cases p with
  | Con t ns =>
    simp only [lim_safe_part, he, hl, LENGTH] at hs
    simp only [part_to_words]
    split
    next h =>
      rw [if_pos h] at hs
      rw [if_pos (by omega)]
      exact ⟨_, rfl⟩
    next h =>
      rw [if_neg h] at hs
      unfold encode_header
      rw [if_pos ⟨hs.2.2.2, hs.2.2.1, hs.2.1, hs.1⟩]
      exact ⟨_, rfl⟩
  | W64 w =>
    simp only [lim_safe_part, hl] at hs
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ c.len_size by omega)
    simp only [part_to_words]
    split
    next hnone =>
      exfalso
      revert hnone
      have aux (len : Nat) (hl : len < 2 ^ c.len_size) : encode_header c data_to_word.word64_tag len ≠ none := by
        obtain ⟨x, hx⟩ := headerSmall c data_to_word.word64_tag len (by decide) hl hb
        simp [hx]
      apply aux
      split <;> simp <;> omega
    · exact ⟨_, rfl⟩
  | Str s =>
    simp only [lim_safe_part, he, hl] at hs
    have hs' := hs.2.1
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show c.len_size ≤ arch_width_bits c.arch_width - 4 by omega)
    have hlen : (mlstring.explode s).length = mlstring.strlen s := mlstring.LENGTH_explode s
    simp only [part_to_words, List.length_map, hlen]
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · unfold data_to_word.byte_len
      cases hw : c.arch_width <;> simp [hw, arch_width_bits] at hs' hpow ⊢ <;> omega
  | Int i =>
    simp only [lim_safe_part, hl, hd] at hs
    simp only [ha, smallInt] at hs
    simp only [part_to_words, i2mw]
    split
    · exact ⟨_, rfl⟩
    next h =>
      rw [if_neg h] at hs
      split
      next hnone =>
        have aux (tag len : Nat) (ht : tag ≤ 11) (hl : len < 2 ^ c.len_size) :
            encode_header c tag len ≠ none := by
          obtain ⟨x, hx⟩ := headerSmall c tag len ht hl hb
          simp [hx]
        exfalso
        apply aux _ _ _ _ hnone
        · by_cases hsign : i < 0 <;> simp [hsign]
        · by_cases hw : c.arch_width = Arch32 <;> simp [hw] at hs ⊢ <;> omega
      · exact ⟨_, rfl⟩

open data_to_word (MemCopy_code MemCopy_location list_Seq)
open wordSem (Loc Result evaluate get_var)
open backendProps (option_le)

theorem maxBound (x y : Option Nat) : option_le x (OPTION_MAP2 MAX x y) := by
  cases x <;> cases y <;> simp [option_le, OPTION_MAP2, MAX] <;> split <;> omega

theorem maxAgain (x y : Option Nat) :
    OPTION_MAP2 MAX (OPTION_MAP2 max x y) y = OPTION_MAP2 MAX x y := by
  cases x <;> cases y <;> simp [OPTION_MAP2, MAX] <;> repeat' first | split | omega

theorem decTwo {α : Type} (n : Nat) :
    (n2w (2 * (n+1)) : word α) - i2w 2 = n2w (2 * n) := by
  rw [show (i2w 2 : word α) = n2w 2 from iNat 2, Nat.mul_add, Nat.mul_one]
  simp [n2w, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem n2wPos {α : Type} (n : Nat) (hn : n ≠ 0) (h : n < dimword α) :
    (n2w n : word α) ≠ n2w 0 := by
  intro he
  have := congrArg BitVec.toNat he
  simp [n2w, Nat.mod_eq_of_lt (show n < 2 ^ dimindex α from h), hn] at this

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]

def copyState (s : wordSem.state α γ ffi) (a b : word α) (k : Nat) (l1 l2 : Nat) (ret : word_loc α) :=
  wordSem.call_env [Loc l1 l2, Word (n2w (2*k)), Word (a + bytes_in_word), Word (b + bytes_in_word), ret]
    (lookup MemCopy_location s.stack_size)
    (wordSem.dec_clock {s with memory := UPDATE b (s.memory a) s.memory})

set_option maxHeartbeats 900000 in
theorem copyStep (s : wordSem.state α γ ffi) (c : config) (a b : word α) (k l1 l2 : Nat)
    (ret : word_loc α) (ha : s.mdomain a) (hb : s.mdomain b)
    (har : arch_width_bits c.arch_width = dimindex α)
    (hc : ∃ md, lookup MemCopy_location s.code = some (5, MemCopy_code c, md))
    (hclock : s.clock ≠ 0) (hk : 2 * (k+1) < dimword α)
    (h0 : get_var 0 s = some (Loc l1 l2)) (h2 : get_var 2 s = some (Word (n2w (2 * (k+1)))))
    (h4 : get_var 4 s = some (Word a)) (h6 : get_var 6 s = some (Word b)) (h8 : get_var 8 s = some ret) :
    evaluate (MemCopy_code c, s) =
      let r := evaluate (MemCopy_code c, copyState s a b k l1 l2 ret)
      if wordSem.bad_fun_return r.1 then (some wordSem.Error, r.2) else r := by
  have hn := n2wPos _ (by omega) hk
  have hi : (i2w (↑(asm.arch_bytes c.arch_width)) : word α) = bytes_in_word :=
    (iNat _).trans (data_to_word_assign_commonProof.arch_bytes_word c har)
  obtain ⟨md, hc⟩ := hc
  unfold get_var at h0 h2 h4 h6 h8
  conv => lhs; rw [MemCopy_code]
  simp [evaluate, wordSem.get_var_imm, get_var, h2, wordSem.word_cmp, BitVec.and_self, hn, list_Seq,
    wordSem.word_exp, wordSem.mem_load, ha, h4, wordSem.fix_clock, wordSem.set_var,
    Aux.lookup_insert, wordSem.the_words, wordSem.word_op, decTwo, hi, word_add, h6,
    wordSem.mem_store, hb, wordSem.get_vars, h0, h8, wordSem.bad_dest_args,
    wordSem.add_ret_loc, wordSem.find_code, hc, hclock, copyState] <;> rfl

open data_to_word_gcProof (state_rel join_env_locals flat the_global)
open data_to_word (adjust_var shift_length)
open stackLang (NextFree Globals)
open dataSem (v)
open closLang (BlockOp)
open semanticPrimitives (Rval)

def tailVars (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) :=
  (the_global s.global, FAPPLY t.store Globals) :: flat s.stack t.stack

def roots (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) :=
  join_env_locals s.locals t.locals ++ tailVars s t

theorem rootMem {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) :
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain (roots s t) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold roots tailVars join_env_locals memory_rel
  simpa only [APPEND, List.nil_append, List.append_assoc, List.cons_append] using hm

theorem joinSub (d : spt v) (l l' : spt (word_loc α))
    (hl : ∀ i, lookup (adjust_var i) l = lookup (adjust_var i) l') (p : v × word_loc α)
    (hp : p ∈ join_env_locals d l) : p ∈ join_env_locals d l' := by
  simp only [join_env_locals, data_to_word_gcProof.join_env, MAP, Aux.FILTER_eq, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hp ⊢
  obtain ⟨⟨i, w⟩, ⟨hw, hn, he⟩, rfl⟩ := hp
  refine ⟨(i,w), ⟨?_, hn, he⟩, rfl⟩
  have hi : adjust_var ((i-2)/2) = i := by
    rw [Aux.EVEN_iff] at he
    unfold adjust_var
    omega
  have hh := hl ((i-2)/2)
  rw [hi] at hh
  rw [Aux.M12PartC.mem_toAList, Aux.lookup_inter, ← hh]
  rwa [Aux.M12PartC.mem_toAList, Aux.lookup_inter] at hw

theorem finish {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (dest : Nat) (x : v) (w : word_loc α) (refs : spt (bvlSem.ref v)) (ts : Option Nat)
    (sp : Nat) (sm : Option Nat) (safe : Prop) (mem : word α → word_loc α)
    (st : fmap stackLang.store_name (word_loc α)) (ll : spt (word_loc α))
    (ht : IS_SOME ts) (hsm : option_le s.stack_max sm)
    (hst : st = t.store ∨ ∃ nf, st = FUPDATE t.store (NextFree, Word nf))
    (h0 : lookup 0 ll = lookup 0 t.locals)
    (hl : ∀ i, lookup (adjust_var i) ll = lookup (adjust_var i) (sptree.insert (adjust_var dest) w t.locals))
    (hm : memory_rel c t.be (THE ts) refs sp st mem t.mdomain ((x,w)::roots s t)) :
    state_rel c l1 l2 (dataSem.set_var dest x
      {s with refs := refs, tstamps := ts, space := sp, stack_max := sm, safe_for_space := safe})
      {t with locals := ll, memory := mem, store := st} none locs := by
  obtain ⟨hffi, hclock, har, hh, hgc, hcode, hor, hg, hsh, _, hgl, hret, hdom, hstack, hloc,
    hmax, hmax', hs, hls, hlim, _⟩ := h
  refine ⟨hffi, hclock, har, hh, hgc, hcode, ?_, hg, hsh, ht, ?_, fun he => h0.trans (hret he),
    ?_, hstack, hloc, hmax, backendProps.option_le_trans _ _ _ ⟨hmax', hsm⟩, hs, hls, ?_, ?_⟩
  · rcases hst with rfl | ⟨nf,rfl⟩
    · exact hor
    · exact (data_to_word_gcProof.code_oracle_rel_NextFree _ _ _ _ _ _ _ _ _).mpr hor
  · rcases hst with rfl | ⟨nf,rfl⟩
    · exact hgl
    · simpa [EVERY, FDOM, FUPDATE, IN] using hgl
  · intro i
    change IS_SOME (lookup i (sptree.insert dest x s.locals)) → IS_SOME (lookup (adjust_var i) ll)
    rw [hl, Aux.lookup_insert, Aux.lookup_insert]
    by_cases hi : i = dest
    · simp [hi, IS_SOME]
    · have hne : adjust_var i ≠ adjust_var dest := by unfold adjust_var; omega
      simp only [if_neg hi, if_neg hne]
      exact hdom i
  · rcases hst with rfl | ⟨nf,rfl⟩
    · exact hlim
    · simpa [FUPDATE, FLOOKUP] using hlim
  · have hi := data_to_word_gcProof.memory_rel_insert c t.be (THE ts) refs sp st mem t.mdomain
      x w s.locals t.locals (tailVars s t) dest (by simpa [roots, APPEND, join_env_locals] using hm)
    have hglob : FAPPLY st Globals = FAPPLY t.store Globals := by
      rcases hst with rfl | ⟨nf,rfl⟩
      · rfl
      · simp [FAPPLY, FUPDATE]
    change memory_rel c t.be (THE ts) refs sp st mem t.mdomain
      ((([] ++ join_env_locals (sptree.insert dest x s.locals) ll) ++
        [(the_global s.global, FAPPLY st Globals)]) ++ flat s.stack t.stack)
    rw [hglob, List.nil_append, List.append_assoc]
    refine memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hi
    intro p hp
    exact List.mem_append.mpr ((List.mem_append.mp hp).imp (joinSub _ _ _ hl p) id)

open data_space (op_space_req)
open dataSem (do_stack do_app_aux do_lim_safe do_app)
open data_to_word_gcProof (state_rel_arch_width)
open data_to_word_assign_commonProof (get_real_addr_lemma)

def afterSpace (s : dataSem.state γ ffi) (op : closLang.op) (vs : List v) :=
  do_stack op vs (do_lim_safe {s with space := s.space - op_space_req op vs.length} op vs)

theorem stackAfter (s : dataSem.state γ ffi) (op : closLang.op) (vs : List v) :
    option_le s.stack_max (afterSpace s op vs).stack_max := maxBound _ _

theorem simpleApp {s x s2 : dataSem.state γ ffi} {op : closLang.op} {names} {vs : List v} {y : v}
    (hn : ¬dataLang.op_requires_names op = (names = none))
    (hc : dataSem.cut_state_opt names s = some x)
    (ha : do_app op vs x = Rval (y, s2)) (hn' : ¬dataLang.op_requires_names op)
    (hi : op ≠ closLang.Install) :
    names = none ∧ op_space_req op vs.length ≤ s.space ∧
    do_app_aux op vs (afterSpace s op vs) = Rval (y,s2) := by
  have hr : ¬dataLang.op_space_reset op := fun h => hn' (.inl h)
  have he : names = none := by
    apply Classical.byContradiction
    intro h
    exact hn (propext ⟨fun h => (hn' h).elim, fun h' => (h h').elim⟩)
  subst names
  simp [dataSem.cut_state_opt] at hc
  subst x
  rw [do_app, if_neg hi] at ha
  split at ha
  · contradiction
  simp only [dataSem.do_space, if_neg hr, LENGTH, dataSem.consume_space] at ha
  refine ⟨rfl, ?_⟩
  by_cases hz : op_space_req op vs.length = 0
  · refine ⟨by omega, ?_⟩
    simpa [afterSpace, hz] using ha
  rw [if_neg hz] at ha
  by_cases hl : s.space < op_space_req op vs.length
  · rw [if_pos hl] at ha
    contradiction
  · rw [if_neg hl] at ha
    exact ⟨by omega, ha⟩

theorem plainFinish {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (dest : Nat) (x : v) (w : word_loc α) (op : closLang.op) (vs : List v)
    (hz : op_space_req op vs.length = 0)
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain ((x,w)::roots s t)) :
    state_rel c l1 l2 (dataSem.set_var dest x (afterSpace s op vs))
      (wordSem.set_var (adjust_var dest) w t) none locs := by
  have h0 : lookup 0 (sptree.insert (adjust_var dest) w t.locals) = lookup 0 t.locals := by
    simp [Aux.lookup_insert, adjust_var]
  exact finish h dest x w s.refs s.tstamps (s.space - op_space_req op vs.length)
    _ (afterSpace s op vs).safe_for_space t.memory t.store _ h.2.2.2.2.2.2.2.2.2.1
    (stackAfter s op vs) (.inl rfl) h0 (fun _ => rfl) (by simpa [hz] using hm)

theorem elemApp {s s2 : dataSem.state γ ffi} {vs : List v} {y : v} {i : Nat}
    (ha : do_app_aux (BlockOp (.ElemAt i)) vs s = Rval (y,s2)) :
    ∃ z l, vs = [z] ∧ i < LENGTH l ∧ y = EL i l ∧ s2 = s ∧
      ((∃ ts tag, z = v.Block ts tag l) ∨ ∃ b p, z = v.RefPtr b p ∧ lookup p s.refs = some (bvlSem.ValueArray l)) := by
  rcases vs with _ | ⟨z, _ | ⟨z',zs⟩⟩
  · change semanticPrimitives.Rerr _ = Rval _ at ha
    contradiction
  · cases z with
    | Block ts tag l =>
      by_cases h : i < LENGTH l
      · have he : do_app_aux (BlockOp (.ElemAt i)) [v.Block ts tag l] s = Rval (EL i l,s) := by
          simp [do_app_aux, h]
        rw [he] at ha
        cases ha
        exact ⟨_, l, rfl, h, rfl, rfl, .inl ⟨ts, tag, rfl⟩⟩
      · simp [do_app_aux, h] at ha
    | RefPtr b p =>
      cases he : lookup p s.refs with
      | none => simp [do_app_aux, he] at ha
      | some r =>
        cases r <;> simp [do_app_aux, he] at ha
        split at ha
        next h =>
          cases ha
          exact ⟨_, _, rfl, h, rfl, rfl, .inr ⟨b,p,rfl,he⟩⟩
        · contradiction
    | _ => contradiction
  · change semanticPrimitives.Rerr _ = Rval _ at ha
    contradiction

theorem scaled (c : config) (n : Nat) (ha : arch_width_bits c.arch_width = dimindex α) :
    (i2w (Int.ofNat (asm.arch_bytes c.arch_width * n)) : word α) = word_mul bytes_in_word (n2w n) := by
  rw [iNat, Nat.mul_comm, data_to_word_assign_commonProof.arch_bytes_scaled_word c n ha]
  exact BitVec.mul_comm _ _

theorem elemEval {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (dest reg i : Nat) (z : v) (l : List v)
    (hz : dataSem.get_var reg s.locals = some z) (hi : i < LENGTH l)
    (hkind : (∃ ts tag, z = v.Block ts tag l) ∨ ∃ b p, z = v.RefPtr b p ∧ lookup p s.refs = some (bvlSem.ValueArray l)) :
    ∃ w, wordSem.word_exp t (.Load (.Op .Add [data_to_word.real_addr c (adjust_var reg),
        .Const (Int.ofNat (asm.arch_bytes c.arch_width * (i+1)))])) = some w ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((EL i l,w)::roots s t) := by
  obtain ⟨ptr, hp⟩ := data_to_word_gcProof.state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h hz
  have hm := data_to_word_gcProof.memory_rel_get_var_IMP reg (THE s.tstamps) t t.store s.space s
    t.memory (tailVars s t) t.mdomain c t.be z ptr ⟨rootMem h, hz, hp⟩
  have hg := h.2.2.2.2.2.2.2.1
  have ha := state_rel_arch_width _ _ _ _ _ _ _ h
  suffices haux : ∃ pw a, ptr = Word pw ∧ get_real_addr c t.store pw = some a ∧
      let k := word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w i))
      t.mdomain k ∧ memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((EL i l,t.memory k)::(z,ptr)::roots s t) by
    obtain ⟨pw, a, rfl, hr, hd, hm'⟩ := haux
    have he := get_real_addr_lemma c _ t _ _ ⟨h.2.2.2.2.2.2.2.2.1,hg,ha,hp,hr⟩
    refine ⟨t.memory (word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w i))), ?_,
      memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hm'⟩
    · have hs := scaled c (i+1) ha
      have heq : word_add a (word_mul bytes_in_word (n2w (i+1))) =
          word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w i)) := by
        rw [← advance]
        simp only [word_add, BitVec.add_assoc, BitVec.add_comm (word_mul _ _) bytes_in_word]
      simp only [wordSem.word_exp, he, hs, List.map_cons, List.map_nil, wordSem.the_words,
        wordSem.word_op, List.foldr, Option.map_some]
      rw [show ∀ w : word α, word_add w (n2w 0) = w by simp [word_add,n2w], heq]
      exact if_pos hd
    · simp [MEM]; grind
  rcases hkind with ⟨ts,tag,rfl⟩ | ⟨b,p,rfl,hr⟩
  · obtain ⟨pw,a,_,he,hi,hd,hm⟩ := memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg,hi⟩
    exact ⟨pw,a,he,hi,hd,hm⟩
  · exact memory_rel_Deref' _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hr,hg,hi⟩

open data_to_word (assign GiveUp StoreAnyConsts)
open wordSem (NotEnoughSpace)
open stackLang (CurrHeap)

def correct (c : config) (l1 l2 dest : Nat) (locs : List (Nat × Nat))
    (v : dataSem.v) (s2 : dataSem.state γ ffi) (p : wordLang.prog) (t : wordSem.state α γ ffi) : Prop :=
  ∃ q r, evaluate (p,t) = (q,r) ∧
    (q = some NotEnoughSpace → r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
      (¬c.gc_kind = data_to_word.None → ¬s2.safe_for_space)) ∧
    (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none)

theorem success {c : config} {l1 l2 dest : Nat} {locs} {x : v} {s2 : dataSem.state γ ffi}
    {p : wordLang.prog} {t r : wordSem.state α γ ffi}
    (he : evaluate (p,t) = (none,r)) (hr : state_rel c l1 l2 (dataSem.set_var dest x s2) r none locs) :
    correct c l1 l2 dest locs x s2 p t := ⟨none,r,he,by simp,fun _ => ⟨hr,rfl⟩⟩

theorem giveUp {c : config} {l1 l2 dest : Nat} {locs} {x : v} {s s2 : dataSem.state γ ffi}
    {t : wordSem.state α γ ffi} (h : state_rel c l1 l2 s t none locs)
    (hmax : option_le s.stack_max s2.stack_max) (hs : ¬s2.safe_for_space) :
    correct c l1 l2 dest locs x s2 GiveUp t := by
  obtain ⟨r, he, hffi, ht, hr⟩ := data_to_word_assign_commonProof.evaluate_GiveUp2 _ _ _ _ _ _ h
  have hstack := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨_,r,he,fun _ => ⟨hffi.trans ht.symm, backendProps.option_le_trans _ _ _
    ⟨hr,backendProps.option_le_trans _ _ _ ⟨hstack,hmax⟩⟩, fun _ => hs⟩, by simp⟩

theorem adjusted (i : Nat) : adjust_var i ≠ 0 ∧ adjust_var i ≠ 1 ∧ adjust_var i ≠ 3 := by
  unfold adjust_var
  omega

theorem allocated {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (dest : Nat) (x : v) (w : word_loc α) (refs : spt (bvlSem.ref v)) (ts sp : Nat)
    (sm : Option Nat) (safe : Prop) (mem : word α → word_loc α)
    (nf : word α) (ll : spt (word_loc α))
    (hsm : option_le s.stack_max sm)
    (hw : lookup (adjust_var dest) ll = some w)
    (hl : ∀ n, ¬ IN n (LIST_TO_SET [adjust_var dest, 1, 3]) → lookup n ll = lookup n t.locals)
    (hm : memory_rel c t.be ts refs sp (FUPDATE t.store (NextFree, Word nf)) mem t.mdomain
        ((x,w)::roots s t)) :
    state_rel c l1 l2 (dataSem.set_var dest x
      {s with refs := refs, tstamps := some ts, space := sp, stack_max := sm, safe_for_space := safe})
      {t with locals := ll, memory := mem, store := FUPDATE t.store (NextFree, Word nf)} none locs := by
  refine finish h dest x w refs (some ts) sp sm safe mem _ ll (by trivial) hsm (.inr ⟨nf,rfl⟩) ?_ ?_ hm
  · apply hl
    simp [IN, LIST_TO_SET, adjust_var]
  · intro i
    rw [Aux.lookup_insert]
    split
    next he => rwa [he]
    next he =>
      apply hl
      simp [IN, LIST_TO_SET, he, (adjusted i).2.1, (adjusted i).2.2]

theorem shiftArch {c : config} (h : arch_width_bits c.arch_width = dimindex α) :
    asm.arch_shift c.arch_width = backend_common.word_shift (dimindex α) := by
  rw [← h]
  cases c.arch_width <;> rfl

theorem shiftCount (n : Nat) (hn : n < dimindex α) :
    w2n (i2w (Int.ofNat n) : word α) = n := by
  have hle : n < 2 ^ dimindex α := Nat.lt_trans hn (Nat.lt_two_pow_self)
  rw [iNat]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hle)

def shifted (c : config) (a : word α) :=
  word_lsl a (shift_length c - backend_common.word_shift (dimindex α))

def buildStart (c : config) (free curr : word α) (t : wordSem.state α γ ffi) :=
  wordSem.set_var 3 (Word (shifted c (free - curr))) (wordSem.set_var 1 (Word free) t)

theorem buildEval (c : config) (parts : List closLang.const_part) (n l dest : Nat)
    (t : wordSem.state α γ ffi) (free curr : word α) (ws : List (Prop × Int)) (w : Prop × Int)
    (hparts : data_to_word.const_parts_to_words c parts = some (w,ws))
    (ha : arch_width_bits c.arch_width = dimindex α) (hs : shift_length c < dimindex α)
    (hf : FLOOKUP t.store NextFree = some (Word free)) (hc : FLOOKUP t.store CurrHeap = some (Word curr)) :
    evaluate ((data_to_word.assign_Build c n l dest none parts).1, t) =
    evaluate (StoreAnyConsts (adjust_var dest) 1 3 ws w, buildStart c free curr t) := by
  have hn : shift_length c - asm.arch_shift c.arch_width < dimindex α := by omega
  have he := shiftCount _ hn
  change w2n (i2w (↑(shift_length c - asm.arch_shift c.arch_width)) : word α) = _ at he
  simp [data_to_word.assign_Build, hparts, list_Seq, evaluate, wordSem.word_exp, wordSem.get_store,
    hf, hc, wordSem.set_var, wordSem.fix_clock, wordSem.get_var, Aux.lookup_insert, wordSem.the_words,
    wordSem.word_op, wordLang.ShiftN, he, wordSem.word_sh, Nat.not_le.mpr hn, buildStart, shifted,
    ← shiftArch ha]

theorem buildApp {s s2 : dataSem.state γ ffi} {vs : List v} {x : v} {parts}
    (ha : do_app_aux (BlockOp (.Build parts)) vs s = Rval (x,s2)) :
    vs = [] ∧ ∃ refs ts, dataSem.do_build_const parts s.refs s.tstamps = (x,refs,ts) ∧
      s2 = {s with refs := refs, tstamps := ts} := by
  cases vs with
  | cons => contradiction
  | nil =>
    obtain ⟨y,r,t,hb⟩ : ∃ y r t, dataSem.do_build_const parts s.refs s.tstamps = (y,r,t) := by
      cases dataSem.do_build_const parts s.refs s.tstamps with
      | mk y z => cases z; exact ⟨_,_,_,rfl⟩
    simp [do_app_aux, hb] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨rfl,r,t,hb,rfl⟩

theorem badPart {α : Type} (p : α → Prop) (xs : List α) (h : EXISTS ((fun x => ¬x) ∘ p) xs) :
    ¬ EVERY p xs := by
  induction xs with
  | nil => exact False.elim h
  | cons a xs ih =>
    rintro ⟨ha,ht⟩
    exact Or.elim h (fun hn => hn ha) (fun ht' => ih ht' ht)

open data_to_word_assign_commonProof (state_rel_small_shift_length compiler_ptr_bits_i2w i2w_int_or i2w_mod_pow2)
open backend_common (is_exn_tag word_shift)
open data_to_word (StoreEach)

theorem getRoots {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) {args vs} (hv : dataSem.get_vars args s.locals = some vs) :
    ∃ ws, wordSem.get_vars (MAP adjust_var args) t = some ws ∧
      args.length = ws.length ∧ vs.length = ws.length ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        (ZIP (vs,ws) ++ roots s t) := by
  obtain ⟨ws,hw,hl⟩ := data_to_word_gcProof.state_rel_get_vars_IMP _ _ _ _ _ _ _ _ h hv
  have he := wordProps.get_vars_length_lemma _ _ _ hw
  refine ⟨ws,hw,by simpa [MAP] using he.symm,hl,?_⟩
  have hm := data_to_word_gcProof.memory_rel_get_vars_IMP c t.be (THE s.tstamps) s s.space
    t.store t.memory t.mdomain t (tailVars s t) args vs ws ⟨rootMem h,hv,hw⟩
  simpa [roots, join_env_locals, APPEND] using hm

theorem consApp {s s2 : dataSem.state γ ffi} {vs : List v} {x : v} {tag ts : Nat}
    (ht : s.tstamps = some ts)
    (ha : do_app_aux (BlockOp (.Cons tag)) vs s = Rval (x,s2)) :
    x = v.Block (if vs = [] then 0 else ts) tag vs ∧
    ∃ safe, (safe → s.safe_for_space) ∧
      s2 = {s with tstamps := some (if vs = [] then ts else ts+1), safe_for_space := safe} := by
  by_cases hn : vs = []
  · subst vs
    simp [do_app_aux] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨by simp, s.safe_for_space, id, by simp [← ht]⟩
  · simp [do_app_aux, hn, dataSem.with_fresh_ts, ht] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨by simp [hn], LENGTH vs < 2 ^ s.limits.length_limit ∧ s.safe_for_space,
      And.right, by simp [dataSem.check_lim, hn]⟩

theorem archSize {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) :
    arch_size s.limits = arch_width_bits c.arch_width ∧ s.limits.length_limit = c.len_size := by
  have hlim := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_,hlim.2.1⟩
  unfold arch_size
  rw [hlim.2.2.1, state_rel_arch_width _ _ _ _ _ _ _ h]
  rcases h.2.2.2.2.2.2.2.1 with he | he <;> simp [he]

theorem consLow {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (tag n : Nat) (a : word α) :
    Word (word_or (shifted c a) (i2w (data_to_word.get_lowerbits c (data_to_word.ptr_bits c tag n)))) =
      make_cons_ptr c a tag n := by
  have hs := state_rel_small_shift_length _ _ _ _ _ _ _ h
  unfold data_to_word.get_lowerbits make_cons_ptr
  rw [data_to_word_assign_commonProof.i2w_int_or, show (i2w 1 : word α) = n2w 1 from iNat 1]
  have hx := i2w_mod_pow2 _ (data_to_word.ptr_bits c tag n) hs
  erw [hx,data_to_word_assign_commonProof.compiler_ptr_bits_i2w]
  have hl := get_lowerbits_or_1 (α := α) c (Word (ptr_bits c tag n))
  have he : word_or (n2w 1) (get_lowerbits c (Word (ptr_bits c tag n)) : word α) =
      get_lowerbits c (Word (ptr_bits c tag n)) := (BitVec.or_comm _ _).trans hl.symm
  rw [he]
  rfl

theorem blockNilVal (tag : Nat) (hg : misc.good_dimindex α) : (i2w (Int.ofNat (2*tag)) : word α) = BlockNil tag := by
  rw [iNat]
  unfold BlockNil word_lsl n2w
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [Nat.mul_comm, BitVec.ofNat_mul]
  have h : BitVec.ofNat (dimindex α) 2 = BitVec.twoPow (dimindex α) 1 := by
    rcases hg with h | h <;> rw [h] <;> decide
  rw [h]

def tmp (t : wordSem.state α γ ffi) (free : word α) (hd : Nat) :=
  wordSem.set_var 3 (Word (n2w hd)) (wordSem.set_var 1 (Word free) t)

theorem storeArgs (c : config) (args : List Nat) (ws : List (word_loc α)) (t : wordSem.state α γ ffi)
    (free : word α) (hd : Nat) (m1 : word α → word_loc α)
    (ha : arch_width_bits c.arch_width = dimindex α)
    (hw : wordSem.get_vars (MAP adjust_var args) t = some ws)
    (hm : store_list free (Word (n2w hd) :: ws) t.memory t.mdomain = some m1) :
    evaluate (StoreEach c 1 (3 :: args.map adjust_var) 0, tmp t free hd) =
      (none, {tmp t free hd with memory := m1}) := by
  have hws : wordSem.get_vars (MAP adjust_var args) (tmp t free hd) = some ws := by
    unfold tmp wordSem.set_var
    rw [data_to_word_assign_commonProof.get_vars_adjust_var 3 _ _ _ t (by simp [ODD]),
        data_to_word_assign_commonProof.get_vars_adjust_var 1 _ _ _ t (by simp [ODD])]
    exact hw
  apply data_to_word_assign_commonProof.evaluate_StoreEach (Word (n2w hd) :: ws)
  refine ⟨hm,?_,?_,ha⟩
  · rw [wordSem.get_vars, hws]
    simp [get_var,tmp,wordSem.set_var,Aux.lookup_insert]
  · simp [get_var,tmp,wordSem.set_var,Aux.lookup_insert]

theorem seqSame {p : wordLang.prog} (q : wordLang.prog) {t r : wordSem.state α γ ffi}
    (he : evaluate (p,t) = (none,r)) (hc : r.clock = t.clock) (ht : r.termdep = t.termdep) :
    evaluate (.Seq p q,t) = evaluate (q,r) := by
  rw [evaluate, he]
  simp [wordSem.fix_clock, ← hc, ← ht]

set_option maxHeartbeats 600000 in
theorem consEval {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (args : List Nat) (ws : List (word_loc α))
    (tag hd l dest : Nat) (free curr : word α) (m1 : word α → word_loc α)
    (hw : wordSem.get_vars (MAP adjust_var args) t = some ws)
    (hlen : args.length = ws.length) (hx : ¬ (args = [] ∧ ¬is_exn_tag tag))
    (hh : encode_header c (4*tag) ws.length = some hd)
    (hf : FLOOKUP t.store NextFree = some (Word free)) (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hm : store_list free (Word (n2w hd) :: ws) t.memory t.mdomain = some m1) :
    evaluate ((data_to_word.assign_Cons c l dest tag args).1,t) =
      (none,{t with
        locals := sptree.insert (adjust_var dest) (make_cons_ptr c (free-curr) tag ws.length) (tmp t free hd).locals,
        memory := m1,
        store := FUPDATE t.store (NextFree, Word (word_add free (word_mul bytes_in_word (n2w (ws.length+1)))))}) := by
  have ha := state_rel_arch_width _ _ _ _ _ _ _ h
  have hs := h.2.2.2.2.2.2.2.2.1
  have hstep := storeArgs c args ws t free hd m1 ha hw hm
  have he1 : evaluate (.Assign 1 (.Lookup NextFree),t) = (none, wordSem.set_var 1 (Word free) t) := by
    simp [evaluate, wordSem.word_exp, wordSem.get_store, hf]
  have he2 : evaluate (.Assign 3 (.Const (Int.ofNat hd)), wordSem.set_var 1 (Word free) t) =
      (none,tmp t free hd) := by
    rw [evaluate,wordSem.word_exp,iNat]; rfl
  simp only [data_to_word.assign_Cons,if_neg hx,hlen,hh,list_Seq]
  rw [seqSame _ he1 rfl rfl,seqSame _ he2 rfl rfl,seqSame _ hstep rfl rfl]
  have hn : shift_length c - asm.arch_shift c.arch_width < dimindex α := by omega
  have he := shiftCount _ hn
  change w2n (i2w (↑(shift_length c - asm.arch_shift c.arch_width)) : word α) = _ at he
  have hsc := scaled c (ws.length+1) ha
  change (i2w (↑(asm.arch_bytes c.arch_width * (ws.length + 1))) : word α) = _ at hsc
  simp [n2w] at hsc
  rw [← consLow h]
  simp [evaluate, wordSem.word_exp, wordSem.get_store, hc, wordSem.set_var, wordSem.fix_clock,
    wordSem.get_var, Aux.lookup_insert, wordSem.the_words, wordSem.word_op, wordLang.ShiftN,
    he, wordSem.word_sh, Nat.not_le.mpr hn, wordSem.set_store, tmp, shifted, ← shiftArch ha,
    show 1 ≠ adjust_var dest from Ne.symm (adjusted dest).2.1, hsc, word_add,word_or,n2w]

end Aux.M19PartG
