import CakeML.Aux.M19PartG.Calls

open Classical HOL
noncomputable section
namespace Aux.M19PartG
open sptree (lookup domain list_insert)
open data_to_word (config adjust_var adjust_sets MemCopy_location MemCopy_code AllocVar BignumHalt
  list_Seq GiveUp StoreEach Make_ptr_bits_code shift_length encode_header real_addr)
open data_to_word_gcProof (state_rel cut_locals)
open wordSem (word_loc Word Loc evaluate MustTerminate_limit stack_size get_var cut_envs word_exp NotEnoughSpace)
open wordLang (Assign Var Op Const ShiftN Lookup)
open backendProps (option_le option_le_trans)
open dataSem (v cut_env get_vars)
open closLang (BlockOp ConsExtend)
open semanticPrimitives (Rval)
open data_to_word_memoryProof (memory_rel make_cons_ptr memcopy store_list)
open asm (arch_width_bits arch_bytes arch_shift)
open stackLang (NextFree CurrHeap)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]

def extVals (ts tag : Nat) (xs : List v) (start len total : Nat) (ys : List v) :=
  v.Block ts tag xs :: v.Number (↑start) :: v.Number (↑len) :: v.Number (↑total) :: ys

def fields (xs : List v) (start len : Nat) (ys : List v) := ys ++ (xs.drop start).take len

def extOp (tag : Nat) := BlockOp (ConsExtend tag)

def output (x : dataSem.state γ ffi) (vs : List v) (ts tag total : Nat) :=
  let s := reset x (extOp tag) vs
  dataSem.check_lim {s with tstamps := some (ts+1)} total

theorem numNat (n : Nat) : Num (↑n) = n := by
  have h := numAbs (↑n)
  simpa [ABS] using h

theorem fieldLength {xs ys : List v} {i len : Nat} (hi : i+len ≤ xs.length) :
    (fields xs i len ys).length = ys.length + len := by
  simp [fields]; omega

theorem extendApp {x s2 : dataSem.state γ ffi} {vs : List v} {y : v} {tag ts : Nat}
    (ht : x.tstamps = some ts)
    (ha : dataSem.do_app (BlockOp (ConsExtend tag)) vs x = Rval (y,s2)) :
    ∃ ts' tag' xs i len total ys, vs = extVals ts' tag' xs i len total ys ∧
      i+len ≤ xs.length ∧ total = ys.length + len ∧ total ≠ 0 ∧
      y = v.Block ts tag (fields xs i len ys) ∧ s2 = output x vs ts tag total := by
  have hb := resetApp ha (by trivial) (by simp)
  generalize he : reset x (BlockOp (ConsExtend tag)) vs = s at hb
  have hts : s.tstamps = some ts := he ▸ (show (reset x (BlockOp (ConsExtend tag)) vs).tstamps = some ts from ht)
  clear ha
  rcases vs with _ | ⟨a,tail⟩
  · contradiction
  cases a <;> try contradiction
  rename_i stamp old xs
  rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,ys⟩⟩⟩ <;> try contradiction
  cases c <;> try contradiction
  cases b <;> try contradiction
  cases a <;> try contradiction
  rename_i tot len start
  simp only [dataSem.do_app_aux, LENGTH, int_of_num] at hb
  split at hb
  · contradiction
  next hn =>
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ start by omega)
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ len by omega)
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ tot by omega)
    have hi : i+k ≤ xs.length := by omega
    have hn' : n = ys.length + k := by omega
    simp only [dataSem.with_fresh_ts,hts,numNat] at hb
    cases hb
    refine ⟨stamp,old,xs,i,k,n,ys,rfl,hi,hn',by omega,rfl,?_⟩
    unfold output extOp
    rw [he]
    change dataSem.check_lim _ (fields xs i k ys).length = _
    rw [fieldLength hi,← hn']

def limit (c : config) := min (2 ^ c.len_size) (2 ^ arch_width_bits c.arch_width / 16)

theorem safeOut {x : dataSem.state γ ffi} {vs : List v} {ts tag total : Nat}
    (hs : (output x vs ts tag total).safe_for_space) :
    dataSem.lim_safe x.limits (extOp tag) vs ∧ dataSem.no_thunks_in_refs x.refs ∧
    dataSem.size_of_heap_args vs x + dataSem.space_consumed x (extOp tag) vs ≤ x.limits.heap_limit := by
  simp only [output,reset,dataSem.check_lim,dataSem.do_stack,dataSem.do_lim_safe] at hs
  exact ⟨hs.2.1.1,hs.2.1.2.2⟩

theorem spaceExt (x : dataSem.state γ ffi) (tag stamp old i len total : Nat) (xs ys : List v)
    (hi : i+len ≤ xs.length) (htot : total = ys.length + len) :
    dataSem.space_consumed x (extOp tag) (extVals stamp old xs i len total ys) = total+1 := by
  change LENGTH (APPEND ys (TAKE (Num (↑len)) (DROP (Num (↑i)) xs))) + 1 = total + 1
  rw [numNat,numNat]
  have hlen : (fields xs i len ys).length = total := (fieldLength hi).trans htot.symm
  exact congrArg (· + 1) hlen

theorem safeExt {x : dataSem.state γ ffi} {ts tag stamp old i len total : Nat} {xs ys : List v}
    (hi : i+len ≤ xs.length) (htot : total = ys.length + len) (hn : total ≠ 0)
    (hs : (output x (extVals stamp old xs i len total ys) ts tag total).safe_for_space)
    (c : config) (har : dataSem.arch_size x.limits = arch_width_bits c.arch_width)
    (hl : x.limits.length_limit = c.len_size) :
    total < limit c ∧ (∃ hd, encode_header c (4*tag) 0 = some hd) ∧
    dataSem.no_thunks_in_refs x.refs ∧
    dataSem.size_of_heap_args (extVals stamp old xs i len total ys) x + (total+1) ≤ x.limits.heap_limit := by
  obtain ⟨hb,hm⟩ := safeOut hs
  clear hs
  have hlen : LENGTH (APPEND ys (TAKE len (DROP i xs))) = total :=
    (fieldLength hi).trans htot.symm
  unfold extOp extVals at hb
  rw [dataSem.lim_safe,numNat,numNat,hlen,har,hl] at hb
  split at hb
  · unfold LENGTH int_of_num at *
    omega
  rw [spaceExt _ _ _ _ _ _ _ _ _ hi htot] at hm
  refine ⟨by unfold limit; omega,?_,hm⟩
  unfold encode_header
  rw [if_pos ⟨hb.2.2.2,hb.2.2.1,Nat.two_pow_pos _,Nat.two_pow_pos _⟩]
  exact ⟨_,rfl⟩

theorem narrow {s x : dataSem.state γ ffi} {names : spt Unit}
    (h : dataSem.cut_state_opt (some names) s = some x) :
    ∃ d, cut_env names s.locals = some d ∧ x = {s with locals := d} := by
  simp only [dataSem.cut_state_opt,dataSem.cut_state] at h
  split at h
  · contradiction
  next he => exact ⟨_,he,(Option.some.inj h).symm⟩

theorem wide {sl d : spt v} {args : List Nat} {names : spt Unit} {vs}
    (hc : cut_env names sl = some d) (hv : get_vars args sl = some vs) :
    ∃ ll, cut_env (list_insert args names) sl = some ll ∧ cut_env names ll = some d ∧
      EVERY (fun i => IN i (domain (list_insert args names))) args := by
  have hsub : SUBSET (domain names) (domain sl) := by
    unfold cut_env at hc
    split at hc <;> first | assumption | contradiction
  have hwide : SUBSET (domain (list_insert args names)) (domain sl) := by
    rw [data_to_word_assign_commonProof.domain_list_insert_thm]
    intro k hk
    exact Or.elim hk (fun h => dataProps.get_vars_IMP_domain _ _ _ _ ⟨h,hv⟩) (hsub k)
  have he : cut_env (list_insert args names) sl = some (sptree.mk_wf (sptree.inter sl (list_insert args names))) :=
    if_pos hwide
  refine ⟨_,he,data_to_word_assign_commonProof.cut_env_cut_env_list_insert _ _ _ _ _ ⟨he,hc⟩,?_⟩
  rw [data_to_word_assign_commonProof.domain_list_insert_thm]
  suffices aux : ∀ (xs : List Nat), (∀ i ∈ xs, i ∈ args) →
      EVERY (fun i => IN i (UNION (LIST_TO_SET args) (domain names))) xs from aux _ (fun _ h => h)
  intro xs
  induction xs with
  | nil => intro; trivial
  | cons a xs ih =>
    intro h
    exact ⟨Or.inl (h a (.head _)), ih (fun i hi => h i (.tail _ hi))⟩

theorem getCons {xs : List Nat} {x : v} {vs : List v} {env : spt v}
    (hv : get_vars xs env = some (x :: vs)) :
    ∃ i is, xs = i :: is ∧ dataSem.get_var i env = some x ∧ get_vars is env = some vs := by
  cases xs with
  | nil => simp [get_vars] at hv
  | cons a xs =>
    rw [get_vars] at hv
    split at hv
    · contradiction
    next he =>
      split at hv
      · contradiction
      next hh =>
        cases hv
        exact ⟨a,xs,rfl,he,hh⟩

theorem getFour {args : List Nat} {a b c d : v} {vs : List v} {env : spt v}
    (hv : get_vars args env = some (a::b::c::d::vs)) :
    ∃ i j k l rest, args = i::j::k::l::rest ∧ dataSem.get_var l env = some d := by
  obtain ⟨i,_,rfl,_,h⟩ := getCons hv
  obtain ⟨j,_,rfl,_,h⟩ := getCons h
  obtain ⟨k,_,rfl,_,h⟩ := getCons h
  obtain ⟨l,rs,rfl,h,_⟩ := getCons h
  exact ⟨_,_,_,_,_,rfl,h⟩

theorem smallNat (n bits : Nat) :
    data_to_word.small_int bits (↑n) ↔ n < 2 ^ bits / 4 := by
  unfold data_to_word.small_int
  simp only [Int.ofNat_eq_natCast]
  omega

theorem numTag (n : Nat) : (data_to_word_memoryProof.Smallnum (↑n) : word α) = n2w (2*n) := by
  rw [data_to_word_memoryProof.Smallnum_i2w]
  have he : int_of_num 2 * (n : Int) = Int.ofNat (2*n) := by simp [int_of_num]
  rw [he,iNat]

theorem readNumber {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (i n : Nat) (hi : dataSem.get_var i s.locals = some (v.Number (↑n)))
    (hn : n < dimword α / 4) : get_var (adjust_var i) t = some (Word (n2w (2*n))) := by
  obtain ⟨_,he⟩ := data_to_word_assign_commonProof.state_rel_get_var_Number_IMP (δ := Unit)
    _ _ _ _ _ _ _ i n ⟨h,hi,(smallNat _ _).mpr hn⟩
  rw [← numTag]
  exact he

theorem beforeAlloc {c : config} {l1 l2 : Nat} {s s2 : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (ht : t.termdep > 1)
    (dest total reg : Nat) (y : v) (names : spt Unit) (args : List Nat) (vs : List v)
    (ll : spt v) (rest : wordLang.prog)
    (hv : get_vars args s.locals = some vs)
    (hcut : cut_env (list_insert args names) s.locals = some ll)
    (htot : dataSem.get_var reg s.locals = some (v.Number (↑total)))
    (hmax : option_le s.stack_max s2.stack_max)
    (hsafe : s2.safe_for_space → total < limit c ∧ dataSem.no_thunks_in_refs s.refs ∧
      dataSem.size_of_heap_args vs (cut_locals names s) + (total+1) ≤ s.limits.heap_limit)
    (cont : ∀ r : wordSem.state α γ ffi, r.termdep > 1 → total < limit c →
      state_rel c l1 l2 {s with locals := ll, space := total+1} r none locs →
      correct c l1 l2 dest locs y s2 rest r) :
    correct c l1 l2 dest locs y s2
      (.Seq (BignumHalt (adjust_var reg))
        (.Seq (.Assign 1 (.Var (adjust_var reg)))
          (.Seq (AllocVar c (limit c) (list_insert args names)) rest))) t := by
  have har := data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h
  have hg := h.2.2.2.2.2.2.2.1
  have hlim : limit c < dimword α / 8 := by
    unfold limit
    change min _ (2 ^ arch_width_bits c.arch_width / 16) < _
    rw [har]
    unfold dimword
    rcases hg with h|h <;> rw [h] <;> omega
  obtain ⟨w,hw⟩ := data_to_word_gcProof.state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h htot
  obtain ⟨ww,rfl,hbit⟩ := data_to_word_assign_commonProof.state_rel_get_var_Number_IMP_alt
    _ _ _ _ _ _ _ _ _ ⟨h,htot,hw⟩
  obtain ⟨r,he,hffi,htffi,hr⟩ := data_to_word_assign_commonProof.evaluate_BignumHalt2
    _ _ _ _ _ _ _ _ ⟨h,hw⟩
  rw [hbit,smallNat] at he
  by_cases hsmall : total < dimword α / 4
  · erw [if_neg (not_not.mpr hsmall)] at he
    have htreg := readNumber h reg total htot hsmall
    let t' := wordSem.set_var 1 (Word (n2w (2*total))) t
    have hset : evaluate (.Assign 1 (.Var (adjust_var reg)), t) = (none,t') := by
      rw [evaluate,word_exp,htreg]
    have ht' : state_rel c l1 l2 s t' none locs :=
      (data_to_word_gcProof.state_rel_insert_1 _ _ _ _ _ _ _ _).mpr h
    obtain ⟨q,u,hu⟩ : ∃ q u, evaluate (AllocVar c (limit c) (list_insert args names),t') = (q,u) := by
      cases evaluate (AllocVar c (limit c) (list_insert args names),t')
      exact ⟨_,_,rfl⟩
    obtain ⟨herr,hok⟩ := data_to_word_gcProof.AllocVar_thm_nary c l1 l2 s t' locs args names ll vs
      total (limit c) q u ⟨ht',hcut,hv,by simp [t',get_var,wordSem.set_var,Aux.lookup_insert],by omega,hu,hlim⟩
    unfold correct
    rw [seqSame _ he rfl rfl,seqSame _ hset rfl rfl,evaluate,hu]
    by_cases hq : q = some NotEnoughSpace
    · obtain ⟨hu1,hu2,hu3⟩ := herr hq
      subst q
      refine ⟨some NotEnoughSpace,(wordSem.fix_clock t' (some (NotEnoughSpace (α := α)),u)).2,?_,
        fun _ => ⟨hu1.trans htffi.symm,option_le_trans _ _ _ ⟨hu2,hmax⟩,?_⟩,by simp⟩
      · simp [wordSem.fix_clock]
      · intro hgc hs
        obtain ⟨h1,h2,h3⟩ := hsafe hs
        exact Nat.not_lt.mpr h3 (hu3 ⟨hgc,h1,h2⟩)
    · obtain ⟨hlt,hrel,_,_,_,_,_,rfl⟩ := hok hq
      have hclock : u.clock = t'.clock := hrel.2.1.trans h.2.1.symm
      simp only [wordSem.fix_clock, if_true, Nat.min_eq_right (Nat.le_of_eq hclock)]
      rw [show t.ffi = u.ffi from htffi.trans hrel.1.symm]
      exact cont {u with termdep := t.termdep} ht hlt hrel
  · erw [if_pos hsmall] at he
    refine ⟨some NotEnoughSpace,(wordSem.fix_clock t (some (NotEnoughSpace (α := α)),r)).2,?_,
      fun _ => ⟨hffi.trans htffi.symm, option_le_trans _ _ _ ⟨hr,
        option_le_trans _ _ _ ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hmax⟩⟩,?_⟩,by simp⟩
    · rw [evaluate, he]
      simp [wordSem.fix_clock]
    · intro _ hs
      have := (hsafe hs).1
      omega

theorem natShift (n k : Nat) : word_lsl (n2w n : word α) k = n2w (n * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp [word_lsl,n2w,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem half (n : Nat) (h : 2*n < dimword α) : word_lsr (n2w (2*n) : word α) 1 = n2w n := by
  apply BitVec.eq_of_toNat_eq
  unfold dimword at h
  simp [word_lsr,n2w,Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2^dimindex α by omega),
    Nat.shiftRight_eq_div_pow]

theorem twoShift (n k : Nat) (hk : 0 < k) :
    word_lsl (n2w (2*n) : word α) (k-1) = n2w (n * 2^k) := by
  rw [natShift, (data_to_word_assign_commonProof.EXP_LEMMA1 n (k-1)).2.1,Nat.sub_add_cancel hk]

theorem bytesShift (c : config) (ha : arch_width_bits c.arch_width = dimindex α) (i : Nat) :
    word_lsl (n2w i : word α) (arch_shift c.arch_width) = word_mul bytes_in_word (n2w i) ∧
    word_lsl (n2w (2*i) : word α) (arch_shift c.arch_width-1) = word_mul bytes_in_word (n2w i) := by
  have he : 2 ^ arch_shift c.arch_width = arch_bytes c.arch_width := by cases c.arch_width <;> rfl
  have hp : 0 < arch_shift c.arch_width := by cases c.arch_width <;> decide
  rw [twoShift _ _ hp,natShift,he,data_to_word_assign_commonProof.arch_bytes_scaled_word c i ha]
  exact ⟨BitVec.mul_comm _ _,BitVec.mul_comm _ _⟩

theorem header (c : config) (tag hd total : Nat)
    (ha : arch_width_bits c.arch_width = dimindex α) (hn : c.len_size ≠ 0)
    (hb : c.len_size + 9 < dimindex α)
    (hh : encode_header c (4*tag) 0 = some hd) (hlt : total < limit c) :
    encode_header c (4*tag) total = some (data_to_word.make_header c (4*tag) total) ∧
    tag < dimword α ∧
    word_or (word_lsl (n2w (2*total) : word α) (arch_width_bits c.arch_width-c.len_size-1)) (n2w hd) =
      n2w (data_to_word.make_header c (4*tag) total) := by
  unfold encode_header at hh
  split at hh
  next h =>
    cases hh
    unfold limit at hlt
    have hlen : total < 2^c.len_size := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show c.len_size ≤ arch_width_bits c.arch_width - 4 by omega)
    refine ⟨if_pos ⟨h.1,h.2.1,Nat.lt_of_lt_of_le hlen hp,hlen⟩,?_,?_⟩
    · unfold dimword
      rw [← ha]
      omega
    · let k := arch_width_bits c.arch_width - c.len_size
      have hb' : data_to_word.make_header c (4*tag) 0 < 2^k := by
        have he : 2^k = 2^(k-2) * 4 := by
          rw [show (4:Nat) = 2^2 by decide,← Nat.pow_add,Nat.sub_add_cancel (by unfold k; omega)]
        simp only [data_to_word.make_header,Nat.zero_mul,Nat.zero_add]
        rw [he]
        unfold k
        omega
      rw [twoShift _ _ (by omega), data_to_word_assign_commonProof.multiplied_header_or _ _ _
        ⟨by omega,hb'⟩]
      simp [data_to_word.make_header,Nat.add_assoc,k]
  · contradiction

theorem addrCongr {s t : wordSem.state α γ ffi} (c : config) (i : Nat)
    (hc : FLOOKUP s.store CurrHeap = FLOOKUP t.store CurrHeap)
    (hi : get_var i s = get_var i t) :
    word_exp s (real_addr c i) = word_exp t (real_addr c i) := by
  unfold real_addr
  dsimp only
  split
  · simp only [word_exp,wordSem.get_store,hc,hi,List.map_cons,List.map_nil]
  split <;> simp only [word_exp,ShiftN,wordSem.get_store,hc,hi,List.map_cons,List.map_nil]

theorem shiftExp (t : wordSem.state α γ ffi) (i k : Nat) (w : word α)
    (he : get_var i t = some (Word w)) (hk : k < dimindex α) :
    word_exp t (ShiftN .Lsl (.Var i) k) = some (Word (word_lsl w k)) ∧
    word_exp t (ShiftN .Lsr (.Var i) k) = some (Word (word_lsr w k)) := by
  simp only [ShiftN,word_exp,he,shiftCount _ hk,wordSem.word_sh,show ¬(k ≠ 0 ∧ k ≥ dimindex α) by omega,
    if_false,Option.map_some]
  exact ⟨trivial,trivial⟩

def headRegs (t : wordSem.state α γ ffi) (free : word α) (full total tag : Nat) :=
  wordSem.set_var 9 (Word (n2w tag)) (wordSem.set_var 7 (Word (n2w total))
    (wordSem.set_var 5 (Word (n2w full)) (wordSem.set_var 1 (Word free) t)))

def headCode (c : config) (tag hd rt : Nat) (rs : List Nat) (p : wordLang.prog) :=
  wordLang.Seq (.Assign 1 (.Lookup NextFree))
    (.Seq (.Assign 5 (.Op .Or [ShiftN .Lsl (.Var (adjust_var rt)) (arch_width_bits c.arch_width-c.len_size-1),
        .Const (Int.ofNat hd)]))
      (.Seq (.Assign 7 (ShiftN .Lsr (.Var (adjust_var rt)) 1))
        (.Seq (.Assign 9 (.Const (Int.ofNat tag)))
          (.Seq (StoreEach c 1 (5 :: rs.map adjust_var) 0)
            (.Seq (Make_ptr_bits_code c 9 7 3) p)))))

theorem assignStep {t : wordSem.state α γ ffi} {e : wordLang.exp} {w : word_loc α}
    (i : Nat) (p : wordLang.prog) (he : word_exp t e = some w) :
    evaluate (.Seq (.Assign i e) p,t) = evaluate (p,wordSem.set_var i w t) := by
  have hv : evaluate (.Assign i e,t) = (none,wordSem.set_var i w t) := by rw [evaluate,he]
  exact seqSame _ hv rfl rfl

theorem addZero (w : word α) : word_add w (n2w 0) = w ∧ word_or w (n2w 0) = w := by
  simp [word_add,word_or,n2w]

theorem fixed (i : Nat) :
    adjust_var i ≠ 1 ∧ adjust_var i ≠ 3 ∧ adjust_var i ≠ 5 ∧ adjust_var i ≠ 7 ∧
    adjust_var i ≠ 9 ∧ adjust_var i ≠ 11 ∧ adjust_var i ≠ 13 ∧ adjust_var i ≠ 15 := by
  unfold adjust_var
  omega

theorem evenGet (t : wordSem.state α γ ffi) (i : Nat) (vs : List Nat) (w : word_loc α) (hi : ODD i) :
    wordSem.get_vars (MAP adjust_var vs) (wordSem.set_var i w t) =
    wordSem.get_vars (MAP adjust_var vs) t :=
  data_to_word_assign_commonProof.get_vars_adjust_var i vs w t.locals t hi

theorem headRun (c : config) (tag hd rt total full : Nat) (rs : List Nat) (p : wordLang.prog)
    (t : wordSem.state α γ ffi) (free curr : word α) (m1 : word α → word_loc α)
    (ws : List (word_loc α))
    (har : arch_width_bits c.arch_width = dimindex α) (hs : shift_length c < dimindex α)
    (hb : c.len_size + 9 < dimindex α) (ht : tag < dimword α) (hn : 2*total < dimword α)
    (hh : word_or (word_lsl (n2w (2*total) : word α) (arch_width_bits c.arch_width-c.len_size-1))
      (n2w hd) = n2w full)
    (hf : FLOOKUP t.store NextFree = some (Word free)) (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hr : get_var (adjust_var rt) t = some (Word (n2w (2*total))))
    (hw : wordSem.get_vars (MAP adjust_var rs) t = some ws)
    (hm : store_list free (Word (n2w full) :: ws) t.memory t.mdomain = some m1) :
    evaluate (headCode c tag hd rt rs p,t) =
      evaluate (p,wordSem.set_var 3 (make_cons_ptr c (free-curr) tag total)
        {headRegs t free full total tag with memory := m1}) := by
  let u := wordSem.set_var 1 (Word free) t
  let z := wordSem.set_var 5 (Word (n2w full)) u
  let r := headRegs t free full total tag
  have h1 : word_exp t (.Lookup NextFree) = some (Word free) := by rw [word_exp]; exact hf
  have hu : get_var (adjust_var rt) u = some (Word (n2w (2*total))) := by
    simpa [u,wordSem.set_var,get_var,Aux.lookup_insert,(fixed rt).1] using hr
  have hz : get_var (adjust_var rt) z = some (Word (n2w (2*total))) := by
    simpa [z,wordSem.set_var,get_var,Aux.lookup_insert,(fixed rt).2.2.1] using hu
  have h5 : word_exp u (.Op .Or [ShiftN .Lsl (.Var (adjust_var rt)) (arch_width_bits c.arch_width-c.len_size-1),
      .Const (Int.ofNat hd)]) = some (Word (n2w full)) := by
    have he := (shiftExp u _ (arch_width_bits c.arch_width-c.len_size-1) _ hu (by omega)).1
    rw [word_exp, List.map_cons, he]
    simp only [List.map_cons,List.map_nil,word_exp,iNat,wordSem.the_words,wordSem.word_op,List.foldr,
      (addZero _).2,hh,Option.map_some]
  have h7 := (shiftExp z _ 1 _ hz (by omega)).2
  rw [half total hn] at h7
  have h9 : word_exp (wordSem.set_var 7 (Word (n2w total)) z) (.Const (Int.ofNat tag)) =
      some (Word (n2w tag)) := by rw [word_exp,iNat]
  have hw' : wordSem.get_vars (MAP adjust_var rs) r = some ws := by
    unfold r headRegs
    rw [evenGet _ _ _ _ (by simp [ODD]),evenGet _ _ _ _ (by simp [ODD]),
      evenGet _ _ _ _ (by simp [ODD]),evenGet _ _ _ _ (by simp [ODD])]
    exact hw
  have hstore := data_to_word_assign_commonProof.evaluate_StoreEach (Word (n2w full)::ws)
    (5::rs.map adjust_var) r 1 c free m1 ⟨hm,by
      rw [wordSem.get_vars,hw']
      simp [r,headRegs,wordSem.set_var,get_var,Aux.lookup_insert],
      by simp [r,headRegs,wordSem.set_var,get_var,Aux.lookup_insert],har⟩
  unfold shift_length at hs
  obtain ⟨_,hptr⟩ := data_to_word_assign_commonProof.Make_ptr_bits_thm (β := Unit) c 9 3 tag 7 total
    {r with memory := m1} free curr ⟨har,by decide,ht,show c.tag_bits < dimindex α by omega,by decide,
      by omega, show c.len_bits < dimindex α by omega, show c.len_bits+1 < dimindex α by omega,
      hf,hc,by simp [r,headRegs,wordSem.set_var,Aux.lookup_insert],
      by simp [r,headRegs,wordSem.set_var,Aux.lookup_insert],by unfold shift_length; omega⟩
  unfold headCode
  erw [assignStep _ _ h1,assignStep _ _ h5,assignStep _ _ h7,assignStep _ _ h9,
    seqSame _ hstore rfl rfl,seqSame _ hptr rfl rfl]

def addr (free : word α) (n : Nat) := word_add free (word_mul bytes_in_word (n2w n))
def readAddr (wx : word α) (i : Nat) := addr (word_add wx bytes_in_word) i

def writeCode (c : config) (ro ri rl nr : Nat) (p : wordLang.prog) :=
  wordLang.Seq (.Set NextFree (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width)),
    ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]))
    (.Seq (.Assign 15 (.Var (adjust_var rl)))
      (.Seq (.Assign 13 (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width * (nr+1)))]))
        (.Seq (.Assign 11 (.Op .Add [real_addr c (adjust_var ro),.Const (Int.ofNat (arch_bytes c.arch_width)),
          data_to_word.ShiftVar (arch_width_bits c.arch_width) .Lsl (adjust_var ri)
            (arch_shift c.arch_width-1)])) p)))

def written (t : wordSem.state α γ ffi) (ptr : word_loc α) (free : word α)
    (full total tag : Nat) (m1 : word α → word_loc α) :=
  wordSem.set_store NextFree (Word (addr free (total+1)))
    (wordSem.set_var 3 ptr {headRegs t free full total tag with memory := m1})

def regs (s : wordSem.state α γ ffi) (len : Nat) (dst src : word α) :=
  wordSem.set_var 11 (Word src) (wordSem.set_var 13 (Word dst) (wordSem.set_var 15 (Word (n2w (2*len))) s))

theorem fixedLookup (i : Nat) (l : spt (word_loc α)) (k : Nat) (v : word_loc α) (h : ODD k) :
    lookup (adjust_var i) (sptree.insert k v l) = lookup (adjust_var i) l := by
  rw [Aux.lookup_insert,if_neg]
  rw [Aux.ODD_iff] at h
  unfold adjust_var
  omega

theorem shiftIndex (c : config) (ha : arch_width_bits c.arch_width = dimindex α)
    (i reg : Nat) (u : wordSem.state α γ ffi)
    (hv : get_var (adjust_var reg) u = some (Word (n2w (2*i)))) :
    word_exp u (data_to_word.ShiftVar (arch_width_bits c.arch_width) .Lsl
      (adjust_var reg) (arch_shift c.arch_width-1)) = some (Word (word_mul bytes_in_word (n2w i))) := by
  have hk : arch_shift c.arch_width-1 < arch_width_bits c.arch_width ∧ arch_shift c.arch_width-1 ≠ 0 := by
    cases c.arch_width <;> decide
  have he := (shiftExp u _ _ _ hv (show arch_shift c.arch_width-1 < dimindex α by omega)).1
  rw [(bytesShift c ha i).2] at he
  simp [data_to_word.ShiftVar,hk.2,Nat.not_le.mpr hk.1,he]

theorem writeRun (c : config) (ro ri rl nr i len full total tag : Nat) (p : wordLang.prog)
    (t : wordSem.state α γ ffi) (free wx : word α) (m1 : word α → word_loc α) (ptr : word_loc α)
    (ha : arch_width_bits c.arch_width = dimindex α)
    (hi : get_var (adjust_var ri) t = some (Word (n2w (2*i))))
    (hl : get_var (adjust_var rl) t = some (Word (n2w (2*len))))
    (haddr : word_exp t (real_addr c (adjust_var ro)) = some (Word wx)) :
    evaluate (writeCode c ro ri rl nr p,wordSem.set_var 3 ptr {headRegs t free full total tag with memory := m1}) =
    evaluate (p, regs (written t ptr free full total tag m1) len (addr free (nr+1)) (readAddr wx i)) := by
  let u := wordSem.set_var 3 ptr {headRegs t free full total tag with memory := m1}
  let z := written t ptr free full total tag m1
  let r := wordSem.set_var 15 (Word (n2w (2*len))) z
  let s := wordSem.set_var 13 (Word (addr free (nr+1))) r
  have hget (k : Nat) : get_var (adjust_var k) z = get_var (adjust_var k) t ∧
      get_var (adjust_var k) s = get_var (adjust_var k) t := by
    simp [z,s,r,written,headRegs,get_var,wordSem.set_var,wordSem.set_store,
      fixedLookup _ _ _ _ (show ODD 1 by simp [ODD]),
      Aux.lookup_insert,(fixed k).1,(fixed k).2.1,(fixed k).2.2.1,(fixed k).2.2.2.1,
      (fixed k).2.2.2.2.1,(fixed k).2.2.2.2.2.2.1,(fixed k).2.2.2.2.2.2.2]
  have h1 : word_exp u (.Var 1) = some (Word free) := by
    simp [u,headRegs,word_exp,get_var,wordSem.set_var,Aux.lookup_insert]
  have h7 : get_var 7 u = some (Word (n2w total)) := by
    simp [u,headRegs,get_var,wordSem.set_var,Aux.lookup_insert]
  have hk : arch_shift c.arch_width < dimindex α := by
    rw [← ha]; cases c.arch_width <;> decide
  have hshift := (shiftExp u 7 _ _ h7 hk).1
  rw [(bytesShift c ha total).1] at hshift
  have hbytes : (i2w (Int.ofNat (arch_bytes c.arch_width)) : word α) = bytes_in_word :=
    (iNat _).trans (data_to_word_assign_commonProof.arch_bytes_word _ ha)
  have hset : evaluate (.Set NextFree (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width)),
      ShiftN .Lsl (.Var 7) (arch_shift c.arch_width)]),u) = (none,z) := by
    have he : word_add free (word_add bytes_in_word (word_mul bytes_in_word (n2w total))) =
        addr free (total+1) := by
      rw [addr,← advance]
      simp only [word_add, BitVec.add_assoc, BitVec.add_comm bytes_in_word]
    rw [evaluate,if_neg (by simp),word_exp,List.map_cons,h1,List.map_cons,List.map_cons,hshift]
    simp only [word_exp,hbytes,List.map_nil,wordSem.the_words,wordSem.word_op,List.foldr,(addZero _).1,he,Option.map_some]
    rfl
  have he15 : word_exp z (.Var (adjust_var rl)) = some (Word (n2w (2*len))) := by
    rw [word_exp,(hget rl).1,hl]
  have he13 : word_exp r (.Op .Add [.Var 1,.Const (Int.ofNat (arch_bytes c.arch_width * (nr+1)))]) =
      some (Word (addr free (nr+1))) := by
    have hv : get_var 1 r = some (Word free) := by
      simp [r,z,written,headRegs,wordSem.set_var,wordSem.set_store,get_var,Aux.lookup_insert]
    simp only [word_exp,List.map_cons,List.map_nil,hv,scaled _ _ ha,wordSem.the_words,
      wordSem.word_op,List.foldr,(addZero _).1,Option.map_some,addr]
  have he11 : word_exp s (.Op .Add [real_addr c (adjust_var ro),.Const (Int.ofNat (arch_bytes c.arch_width)),
      data_to_word.ShiftVar (arch_width_bits c.arch_width) .Lsl (adjust_var ri) (arch_shift c.arch_width-1)]) =
      some (Word (readAddr wx i)) := by
    have he := (addrCongr (s := s) (t := t) c (adjust_var ro)
      (by simp [s,r,z,written,headRegs,wordSem.set_var,wordSem.set_store,FUPDATE,FLOOKUP]) (hget ro).2).trans haddr
    have hv := shiftIndex c ha i ri s ((hget ri).2.trans hi)
    rw [word_exp,List.map_cons,he,List.map_cons,List.map_cons,hv]
    simp only [word_exp,hbytes,List.map_nil,wordSem.the_words,wordSem.word_op,List.foldr,
      (addZero _).1,Option.map_some,readAddr,addr,word_add,BitVec.add_assoc]
  unfold writeCode
  erw [seqSame _ hset rfl rfl,assignStep _ _ he15,assignStep _ _ he13,assignStep _ _ he11]
  rfl

open wordSem (Result)

def CopySpec (α γ ffi : Type) : Prop :=
  ∀ (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (k : Nat) (c : config) (a1 : word α) (a2 : word α) (s : wordSem.state α γ ffi) (m : word α → word_loc α) (dm : word α → Prop) (m1 : word α → word_loc α),
    memcopy k a1 a2 m dm = some m1 ∧
        arch_width_bits (c.arch_width) = dimindex α ∧
          wordSem.state.memory s = m ∧
            wordSem.state.mdomain s = dm ∧
              (∃ md, lookup MemCopy_location (wordSem.state.code s) = some (5, MemCopy_code c, md)) ∧
                k ≤ wordSem.state.clock s ∧
                  2 * k < dimword α ∧
                    wordSem.get_var 0 s = some (Loc l1 l2) ∧
                      wordSem.get_var 2 s = some (Word (n2w (2 * k))) ∧
                        wordSem.get_var 4 s = some (Word a1) ∧
                          wordSem.get_var 6 s = some (Word a2) ∧ wordSem.get_var 8 s = some ret_val →
      ∃ smx,
        evaluate (MemCopy_code c, s) =
            (some (Result (Loc l1 l2) [ret_val]),
              { s with
                locals := LN, locals_size := some 0, stack_max := smx, memory := m1,
                clock := wordSem.state.clock s - k }) ∧
          option_le smx
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                (lookup MemCopy_location (wordSem.state.stack_size s))))

def endCode (names : spt Unit) (n l dest : Nat) :=
  wordLang.If .Test 15 (.Reg 15) (.Assign (adjust_var dest) (.Var 3))
    (invoke names n l MemCopy_location (adjust_var dest) [15,11,13,3])

def extRegs (t : wordSem.state α γ ffi) (ptr : word_loc α) (free : word α)
    (full total tag : Nat) (m1 : word α → word_loc α) (len : Nat) (dst src : word α) :=
  regs (written t ptr free full total tag m1) len dst src

theorem extCut (t : wordSem.state α γ ffi) (ptr : word_loc α) (free : word α)
    (full total tag : Nat) (m1 : word α → word_loc α) (len : Nat) (dst src : word α)
    (names : spt Unit) :
    cut_envs (adjust_sets names) (extRegs t ptr free full total tag m1 len dst src).locals =
    cut_envs (adjust_sets names) t.locals := by
  simp only [extRegs,regs,written,headRegs,wordSem.set_var,wordSem.set_store]
  repeat' rw [data_to_word_gcProof.cut_envs_adjust_sets_insert_ODD _ _ _ _ (by simp [ODD])]

theorem extLookup (t : wordSem.state α γ ffi) (ptr : word_loc α) (free : word α)
    (full total tag : Nat) (m1 : word α → word_loc α) (len : Nat) (dst src : word α)
    (k : Nat) (hk : k % 2 = 0) :
    lookup k (extRegs t ptr free full total tag m1 len dst src).locals = lookup k t.locals := by
  simp only [extRegs,regs,written,headRegs,wordSem.set_var,wordSem.set_store,Aux.lookup_insert]
  repeat' first | rfl | split | omega

theorem cutRoots {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi} {d : spt v}
    {names : spt Unit} {ll : spt (word_loc α)} (hc : cut_env names s.locals = some d)
    (hw : ll = t.locals ∨ wordSem.cut_env (adjust_sets names) t.locals = some ll)
    (p : v × word_loc α) (hp : p ∈ roots {s with locals := d} {t with locals := ll}) :
    p ∈ roots s t := by
  have hsub : ∀ k w, lookup k d = some w → lookup k s.locals = some w := by
    intro k w hh
    unfold cut_env at hc
    split at hc <;> cases hc
    rw [clean,Aux.lookup_inter] at hh
    split at hh
    · exact hh
    · contradiction
  have hsub' : ∀ k w, lookup k ll = some w → lookup k t.locals = some w := by
    intro k w hh
    rcases hw with rfl | h
    · exact hh
    · exact data_to_word_assign_commonProof.cut_env_lookup _ _ _ _ _ ⟨h,hh⟩
  rcases List.mem_append.mp hp with he | he
  · exact List.mem_append.mpr (.inl (data_to_word_assign_commonProof.join_env_submap_MEM _ _ _ _ _ ⟨hsub,hsub',he⟩))
  · exact List.mem_append.mpr (.inr he)

theorem copyStack {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (n l : Nat) (env : spt (word_loc α) × spt (word_loc α)) (vs : List (word_loc α))
    (sm : Option Nat) (tag : Nat) (vals : List v)
    (hm : option_le sm (OPTION_MAP2 MAX (callIn t n l MemCopy_location env vs).stack_max
      (OPTION_MAP2 HAdd.hAdd (stack_size (callIn t n l MemCopy_location env vs).stack)
        (lookup MemCopy_location t.stack_size)))) :
    option_le sm (reset s (extOp tag) vals).stack_max := by
  have he := callBound h n l MemCopy_location env vs sm _ (backendProps.option_le_refl _) hm
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hsize] at he
  exact he

open wordSem (call_env)

theorem runCopy (spec : CopySpec α γ ffi)
    {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (ht : t.termdep > 1)
    (ptr : word_loc α) (free : word α) (full total tag : Nat) (m1 m2 : word α → word_loc α)
    (len : Nat) (dst src : word α) (names : spt Unit) (n l dest : Nat) (vals : List v)
    (a b : spt (word_loc α)) (hcut : cut_envs (adjust_sets names) t.locals = some (a,b))
    (hk : 2*len < dimword α) (hm : memcopy len src dst m1 t.mdomain = some m2) :
    ∃ sm pm, option_le sm (reset s (extOp tag) vals).stack_max ∧
      evaluate (invoke names n l MemCopy_location (adjust_var dest) [15,11,13,3],
        extRegs t ptr free full total tag m1 len dst src) =
        (none,wordSem.set_var (adjust_var dest) ptr
          (returned {extRegs t ptr free full total tag m1 len dst src with memory := m2}
            (sptree.union b a) sm pm)) := by
  let u := extRegs t ptr free full total tag m1 len dst src
  let vs := [Word (n2w (2*len)), Word src, Word dst, ptr]
  let cs := callIn u n l MemCopy_location (a,b) vs
  have hv : wordSem.get_vars [15,11,13,3] u = some vs := by
    simp [u, vs, extRegs,regs,written,wordSem.set_store,wordSem.set_var,
      wordSem.get_vars,get_var,Aux.lookup_insert]
  have hc := (codes h).2.2.2.2
  have hclock : len ≤ cs.clock := by
    change len ≤ MustTerminate_limit α - 1
    exact Nat.le_of_lt (data_to_word_assign_commonProof.IMP_LESS_MustTerminate_limit _ (α := α) (by omega))
  have ha := data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h
  obtain ⟨sm,he,hs⟩ := spec ptr n l len c src dst cs m1 t.mdomain m2
    ⟨hm,ha,rfl,rfl,hc,hclock,hk,by simp [cs,vs,callIn,call_env,get_var,misc.fromList2,FOLDL,Aux.lookup_insert],
      by simp [cs,vs,callIn,call_env,get_var,misc.fromList2,FOLDL,Aux.lookup_insert],
      by simp [cs,vs,callIn,call_env,get_var,misc.fromList2,FOLDL,Aux.lookup_insert],
      by simp [cs,vs,callIn,call_env,get_var,misc.fromList2,FOLDL,Aux.lookup_insert],
      by simp [cs,vs,callIn,call_env,get_var,misc.fromList2,FOLDL,Aux.lookup_insert]⟩
  refine ⟨sm,cs.permute,copyStack h n l (a,b) vs sm tag vals hs,?_⟩
  exact runCall u names n l MemCopy_location (adjust_var dest) _ vs (MemCopy_code c) a b sm cs.permute
    (cs.clock-len) ptr m2 ht hv ((extCut _ _ _ _ _ _ _ _ _ _ _).trans hcut) hc he

theorem endRun (spec : CopySpec α γ ffi)
    {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (ht : t.termdep > 1)
    (ptr : word_loc α) (free : word α) (full total tag : Nat) (m1 m2 : word α → word_loc α)
    (len : Nat) (dst src : word α) (names : spt Unit) (n l dest : Nat) (vals : List v)
    (d : spt v) (hd : cut_env names s.locals = some d)
    (hk : 2*len < dimword α) (hm : memcopy len src dst m1 t.mdomain = some m2) :
    ∃ sm pm ll ll', option_le t.stack_max sm ∧ option_le sm (reset s (extOp tag) vals).stack_max ∧
      state_rel c l1 l2 {s with locals := d} {t with locals := ll} none locs ∧
      (ll = t.locals ∨ wordSem.cut_env (adjust_sets names) t.locals = some ll) ∧
      (∀ k, k % 2 = 0 → lookup k ll' = lookup k ll) ∧
      evaluate (endCode names n l dest,extRegs t ptr free full total tag m1 len dst src) =
        (none, wordSem.set_var (adjust_var dest) ptr
          (returned {t with memory := m2,store := FUPDATE t.store (NextFree,Word (addr free (total+1)))} ll' sm pm)) := by
  let u := extRegs t ptr free full total tag m1 len dst src
  have h15 : get_var 15 u = some (Word (n2w (2*len))) := by
    simp [u,extRegs,regs,get_var,wordSem.set_var,Aux.lookup_insert]
  have he : evaluate (endCode names n l dest,u) =
      if n2w (2*len) = (n2w 0 : word α) then (none,wordSem.set_var (adjust_var dest) ptr u)
      else evaluate (invoke names n l MemCopy_location (adjust_var dest) [15,11,13,3],u) := by
    have h3 : get_var 3 u = some ptr := by
      simp [u,extRegs,regs,written,wordSem.set_store,get_var,wordSem.set_var,Aux.lookup_insert]
    rw [endCode,evaluate]
    simp only [wordSem.get_var_imm,h15,wordSem.word_cmp,BitVec.and_self]
    split
    · rw [evaluate,word_exp,h3]
    · rfl
  have hopt : dataSem.cut_state_opt (some names) s = some {s with locals := d} := by
    simp [dataSem.cut_state_opt,dataSem.cut_state,hd]
  obtain ⟨ll,_,hc,_,_,_,h1,h2⟩ := data_to_word_assign_commonProof.state_rel_cut_state_opt_SOME
    c l1 l2 s t locs [] [] names _ ⟨h,rfl,hopt⟩
  by_cases hz : len = 0
  · subst len
    rw [memcopy,if_pos rfl] at hm
    cases hm
    rw [if_pos rfl] at he
    exact ⟨t.stack_max,t.permute,t.locals,u.locals,backendProps.option_le_refl _,
      option_le_trans _ _ _ ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,maxBound _ _⟩,
      h1,.inl rfl,fun k hk => extLookup _ _ _ _ _ _ _ _ _ _ k hk,he⟩
  · rw [if_neg (n2wPos _ (by omega) hk)] at he
    obtain ⟨a,b,hcut,rfl⟩ := data_to_word_gcProof.cut_env_IMP_cut_envs _ _ _ hc
    obtain ⟨sm,pm,hsm,hev⟩ := runCopy spec h ht ptr free full total tag m1 m2 len dst src names n l dest vals a b hcut hk hm
    exact ⟨sm,pm,_,sptree.union b a,wordProps.evaluate_stack_max_le _ _ _ _ hev,hsm,h2,.inr hc,
      fun _ _ => rfl, he.trans hev⟩

open misc (good_dimindex word_list)
open set_sep (STAR SEP_T fun2set)

def FieldSpec (α γ ffi : Type) [Nonempty α] [Nonempty γ] [Nonempty ffi] : Prop :=
  ∀ (c : config) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi)
    (stamp old : Nat) (xs ys : List v) (ws : List (word_loc α)) (i len ro full : Nat) (w : word α),
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((v.Block stamp old xs,Word w)::(ZIP (ys,ws) ++ roots s t)) →
    get_var (adjust_var ro) t = some (Word w) → good_dimindex α → shift_length c < dimindex α →
    i+len ≤ xs.length → ys.length = ws.length → ws.length + len < s.space →
    ∃ free curr wx m1 m2 ws2,
      FLOOKUP t.store NextFree = some (Word free) ∧ FLOOKUP t.store CurrHeap = some (Word curr) ∧
      word_exp t (real_addr c (adjust_var ro)) = some (Word wx) ∧
      store_list free (Word (n2w full) :: ws) t.memory t.mdomain = some m1 ∧
      memcopy len (readAddr wx i) (addr free (ws.length+1)) m1 t.mdomain = some m2 ∧
      STAR (word_list free (Word (n2w full) :: (ws ++ ws2))) SEP_T (fun2set (m2,t.mdomain)) ∧
      ws2.length = len ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store m2 t.mdomain
        (ZIP (fields xs i len ys, ws ++ ws2) ++ roots s t)

theorem wordCons {i : Nat} {rs : List Nat} {ws : List (word_loc α)} {t : wordSem.state α γ ffi}
    (h : wordSem.get_vars (MAP adjust_var (i::rs)) t = some ws) :
    ∃ w ws', ws = w::ws' ∧ get_var (adjust_var i) t = some w ∧ wordSem.get_vars (MAP adjust_var rs) t = some ws' := by
  simp only [MAP,List.map_cons,wordSem.get_vars] at h
  split at h
  next he hf => cases h; exact ⟨_,_,rfl,he,hf⟩
  · contradiction

theorem blockLength {c : config} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {stamp old : Nat} {xs : List v} {w : word_loc α} {vars}
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((v.Block stamp old xs,w)::vars)) (hg : good_dimindex α) :
    ∃ ptr, w = Word ptr ∧ xs.length < dimword α / 4 := by
  obtain ⟨ptr,rfl,hb⟩ := data_to_word_memoryProof.memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
  refine ⟨_, rfl,?_⟩
  split at hb
  next he =>
    rw [he.1]
    unfold dimword
    rcases hg with h|h <;> rw [h] <;> decide
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := hb
    unfold LENGTH at hl
    unfold dimword
    rcases hg with h|h <;> rw [h] at hl ⊢ <;> omega

theorem extArgs {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    {ro ri rl rt stamp old i len total : Nat} {rs : List Nat} {xs ys : List v}
    (hv : get_vars (ro::ri::rl::rt::rs) s.locals = some (extVals stamp old xs i len total ys))
    (hi : i+len ≤ xs.length) (ht : total < limit c) :
    ∃ w ws, get_var (adjust_var ro) t = some (Word w) ∧
      get_var (adjust_var ri) t = some (Word (n2w (2*i))) ∧
      get_var (adjust_var rl) t = some (Word (n2w (2*len))) ∧
      get_var (adjust_var rt) t = some (Word (n2w (2*total))) ∧
      wordSem.get_vars (MAP adjust_var rs) t = some ws ∧
      rs.length = ws.length ∧ ys.length = ws.length ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((v.Block stamp old xs,Word w)::(ZIP (ys,ws) ++ roots s t)) := by
  obtain ⟨_,hw,h1,h2,hm⟩ := getRoots h hv
  obtain ⟨w,_,rfl,hwo,hw⟩ := wordCons hw
  obtain ⟨_,_,rfl,_,hw⟩ := wordCons hw
  obtain ⟨_,_,rfl,_,hw⟩ := wordCons hw
  obtain ⟨_,ws,rfl,_,hwLast⟩ := wordCons hw
  simp only [extVals,ZIP,List.cons_append,List.length_cons,Nat.succ.injEq] at hm h1 h2
  obtain ⟨ptr,rfl,hlen⟩ := blockLength (s := s) (t := t) hm h.2.2.2.2.2.2.2.1
  have har := data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h
  change arch_width_bits c.arch_width = dimindex α at har
  unfold limit at ht
  rw [har] at ht
  have hn : total < dimword α / 4 := by unfold dimword; omega
  unfold extVals at hv
  obtain ⟨_,_,he,_,hv1⟩ := getCons hv
  cases he
  obtain ⟨_,_,he,hr1,hv2⟩ := getCons hv1
  cases he
  obtain ⟨_,_,he,hr2,hv3⟩ := getCons hv2
  cases he
  obtain ⟨_,_,he,hr3,_⟩ := getCons hv3
  cases he
  refine ⟨ptr,ws,hwo,readNumber h _ _ hr1 (by omega),readNumber h _ _ hr2 (by omega),
    readNumber h _ _ hr3 hn,hwLast,h1,h2,?_⟩
  refine data_to_word_memoryProof.memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hm
  simp [MEM]; grind

theorem extMemory {c : config} {t : wordSem.state α γ ffi} {s : dataSem.state γ ffi}
    {tag total full ts : Nat} {xs : List v} {ws : List (word_loc α)}
    {m : word α → word_loc α} {free curr : word α}
    (hf : FLOOKUP t.store NextFree = some (Word free)) (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hg : good_dimindex α) (hsp : s.space = total+1) (ht : s.tstamps = some ts)
    (hh : encode_header c (4*tag) total = some full)
    (hlen : xs.length = total) (hw : ws.length = total) (hn : total ≠ 0)
    (hstar : STAR (word_list free (Word (n2w full) :: ws)) SEP_T (fun2set (m,t.mdomain)))
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store m t.mdomain
        (ZIP (xs,ws) ++ roots s t)) :
    memory_rel c t.be (ts+1) s.refs 0 (FUPDATE t.store (NextFree, Word (addr free (total+1)))) m t.mdomain
      ((v.Block ts tag xs,make_cons_ptr c (free-curr) tag total)::roots s t) := by
  have hx : xs ≠ [] := by intro he; simp [he] at hlen; omega
  rw [ht,THE] at hm
  obtain ⟨f,d,_,hf',hc',he⟩ := data_to_word_memoryProof.memory_rel_Cons_alt (β := Unit)
    c t.be ts s.refs s.space t.store m t.mdomain xs ws (roots s t) tag full
    ⟨hm,hlen.trans hw.symm,fun e => (hx e).elim,by simpa [LENGTH,hw] using hh,by unfold LENGTH; omega,hg⟩
  rw [hf] at hf'
  rw [hc] at hc'
  cases hf'
  cases hc'
  have hr := he hstar
  simp only [if_neg hx,LENGTH,hw,hsp,Nat.sub_self] at hr
  exact hr

theorem extFinish {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} {names : spt Unit} {d : spt v} {ll ll' : spt (word_loc α)}
    (hd : cut_env names s.locals = some d)
    (hl : ll = t.locals ∨ wordSem.cut_env (adjust_sets names) t.locals = some ll)
    (hl' : ∀ k, k % 2 = 0 → lookup k ll' = lookup k ll)
    (h : state_rel c l1 l2 {s with locals := d} {t with locals := ll} none locs)
    (vs : List v) (sp ts tag total dest : Nat) (x : v) (w : word_loc α)
    (sm : Option Nat) (pm : Nat → Nat → Nat) (nf : word α) (m : word α → word_loc α)
    (hlo : option_le t.stack_max sm) (hhi : option_le sm (reset s (extOp tag) vs).stack_max)
    (hm : memory_rel c t.be (ts+1) s.refs 0 (FUPDATE t.store (NextFree, Word nf)) m t.mdomain
      ((x,w)::roots s t)) :
    state_rel c l1 l2 (dataSem.set_var dest x (output {s with locals := d,space := sp} vs ts tag total))
      (wordSem.set_var (adjust_var dest) w
        (returned {t with memory := m,store := FUPDATE t.store (NextFree,Word nf)} ll' sm pm)) none locs := by
  have hr := resetRel h (extOp tag) vs sm pm hlo hhi
  have hm' : memory_rel c t.be (ts+1) s.refs 0 (FUPDATE t.store (NextFree, Word nf)) m t.mdomain
      ((x,w)::roots {s with locals := d} {t with locals := ll}) := by
    refine data_to_word_memoryProof.memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hm
    intro p hp
    exact List.mem_cons.mpr ((List.mem_cons.mp hp).imp id (cutRoots (t := t) (s := s) hd hl p))
  have hlo' : lookup 0 (sptree.insert (adjust_var dest) w ll') = lookup 0 ll := by
    simp [Aux.lookup_insert,adjust_var,hl' 0 rfl]
  have hreg (k : Nat) : lookup (adjust_var k) (sptree.insert (adjust_var dest) w ll') =
      lookup (adjust_var k) (sptree.insert (adjust_var dest) w ll) := by
    rw [Aux.lookup_insert, Aux.lookup_insert, hl' _ (by unfold adjust_var; omega)]
  exact finish hr dest x w s.refs (some (ts+1)) 0 _ True m _ _ (by trivial)
    (backendProps.option_le_refl _) (.inr ⟨nf,rfl⟩) hlo' hreg hm'

def tailCode (c : config) (tag hd ro ri rl rt : Nat) (rs : List Nat)
    (names : spt Unit) (n l dest : Nat) :=
  headCode c tag hd rt rs (writeCode c ro ri rl rs.length (endCode names n l dest))

set_option maxHeartbeats 800000 in
theorem afterAlloc (cspec : CopySpec α γ ffi) (fspec : FieldSpec α γ ffi)
    {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (ht : t.termdep > 1)
    {ro ri rl rt stamp old i len total : Nat} {rs : List Nat} {xs ys : List v}
    (hv : get_vars (ro::ri::rl::rt::rs) s.locals = some (extVals stamp old xs i len total ys))
    (hi : i+len ≤ xs.length) (he : total = ys.length+len) (hn : total ≠ 0)
    (hlt : total < limit c) (hsp : s.space = total+1)
    {names : spt Unit} {d : spt v} (hd : cut_env names s.locals = some d)
    {ts tag header0 : Nat} (hts : s.tstamps = some ts)
    (hh : encode_header c (4*tag) 0 = some header0) (sp n l dest : Nat) :
    correct c l1 l2 dest locs (v.Block ts tag (fields xs i len ys))
      (output {s with locals := d,space := sp} (extVals stamp old xs i len total ys) ts tag total)
      (tailCode c tag header0 ro ri rl rt rs names n l dest) t := by
  let vs := extVals stamp old xs i len total ys
  let full := data_to_word.make_header c (4*tag) total
  have hg := h.2.2.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.2.2.1
  have ha : arch_width_bits c.arch_width = dimindex α :=
    data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,hhp,_⟩ := rootMem h
  have hb : c.len_size+9 < dimindex α := hhp.2.2.2.2.2.1
  obtain ⟨hh',htag,hor⟩ := header c tag header0 total ha hhp.2.2.2.1 hb hh hlt
  have hsmall : 2*total < dimword α := by
    unfold limit at hlt
    rw [ha] at hlt
    unfold dimword
    omega
  obtain ⟨w,ws,hwo,hwi,hwl,hwt,hw,hrest,hwlen,hm⟩ := extArgs h hv hi hlt
  obtain ⟨free,curr,wx,m1,m2,ws2,hf,hcurr,haddr,hstore,hcopy,hstar,hlen,hm'⟩ :=
    fspec c s t stamp old xs ys ws i len ro full w hm hwo hg hs hi hwlen (by omega)
  let ptr := make_cons_ptr c (free-curr) tag total
  have hmem := extMemory (s := s) (t := t) hf hcurr hg hsp hts hh'
    ((fieldLength hi).trans he.symm) (show (ws++ws2).length = total by rw [List.length_append,hlen,← hwlen,he]) hn hstar hm'
  obtain ⟨sm,pm,ll,ll',hlo,hhi,hrel,hmode,hl',hev⟩ :=
    endRun cspec h ht ptr free full total tag m1 m2 len (addr free (ws.length+1)) (readAddr wx i)
      names n l dest vs d hd (by omega) hcopy
  have hrun := headRun c tag header0 rt total full rs
    (writeCode c ro ri rl rs.length (endCode names n l dest)) t free curr m1 ws ha hs hb htag hsmall
      hor hf hcurr hwt hw hstore
  have hwrite := writeRun c ro ri rl rs.length i len full total tag (endCode names n l dest)
    t free wx m1 ptr ha hwi hwl haddr
  unfold tailCode
  rw [hrest] at hwrite hrun ⊢
  exact success (hrun.trans (hwrite.trans hev))
    (extFinish (s := s) (t := t) hd hmode hl' hrel vs sp ts tag total dest _ ptr sm pm _ m2 hlo hhi hmem)

theorem extend (cspec : CopySpec α γ ffi) (fspec : FieldSpec α γ ffi)
    {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (ht : t.termdep > 1)
    {args : List Nat} {stamp old i len total : Nat} {xs ys : List v}
    (hv : get_vars args s.locals = some (extVals stamp old xs i len total ys))
    (hi : i+len ≤ xs.length) (he : total = ys.length+len) (hn : total ≠ 0)
    {names : spt Unit} {d ll : spt v} (hd : cut_env names s.locals = some d)
    (hwide : cut_env (list_insert args names) s.locals = some ll)
    (hd' : cut_env names ll = some d)
    (hv' : get_vars args ll = some (extVals stamp old xs i len total ys))
    {ts : Nat} (hts : s.tstamps = some ts)
    (tag n l dest : Nat) :
    correct c l1 l2 dest locs (v.Block ts tag (fields xs i len ys))
      (output {s with locals := d} (extVals stamp old xs i len total ys) ts tag total)
      (data_to_word.assign_ConsExtend c n l dest (some names) tag args).1 t := by
  let vs := extVals stamp old xs i len total ys
  let x := {s with locals := d}
  let s2 := output x vs ts tag total
  have hmax : option_le s.stack_max s2.stack_max := maxBound _ _
  obtain ⟨har,hsize⟩ := archSize h
  have hsafe := fun hs : s2.safe_for_space => safeExt hi he hn hs c har hsize
  obtain ⟨ro,ri,rl,rt,rs,rfl,hr⟩ := getFour hv
  cases hh : encode_header c (4*tag) 0 with
  | none =>
    simp only [data_to_word.assign_ConsExtend,hh]
    apply giveUp h
    · exact hmax
    intro hs
    obtain ⟨_,hhe⟩ := (hsafe hs).2.1
    rw [hh] at hhe
    contradiction
  | some hd0 =>
    simp only [data_to_word.assign_ConsExtend,hh]
    refine beforeAlloc h ht dest total rt (v.Block ts tag (fields xs i len ys)) names
      (ro::ri::rl::rt::rs) vs ll (tailCode c tag hd0 ro ri rl rt rs names n l dest) hv hwide hr hmax ?_ ?_
    · intro hs
      obtain ⟨h1,_,h2,h3⟩ := hsafe hs
      rw [cut_locals,hd]
      exact ⟨h1,h2,h3⟩
    · intro r hrt hlt hrel
      exact afterAlloc cspec fspec hrel hrt hv' hi he hn hlt rfl hd' hts hh s.space n l dest

end Aux.M19PartG
