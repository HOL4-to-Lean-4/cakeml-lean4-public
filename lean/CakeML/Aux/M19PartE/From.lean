import CakeML.Aux.M19PartE.Return

open Classical HOL wordSem wordLang
open sptree (lookup inter toAList fromList)
open dataSem (v do_app size_of_stack size_of_heap_args size_of_heap no_thunks_in_refs small_num)
open closLang (BlockOp FromList ListAppend)
open semanticPrimitives (Rval)
open data_to_word (config adjust_var encode_header list_Seq FromList1_location FromList1_code
  FromList_location FromList_code Append_location Append_code AppendMainLoop_location AppendMainLoop_code
  AppendLenLoop_location AppendLenLoop_code)
open data_to_word_gcProof
open data_to_word_memoryProof
open data_to_word_assign_commonProof (is_env shifted_header_or Make_ptr_bits_thm IMP_LESS_MustTerminate_limit memory_rel_len_size)
open backendProps (option_le option_le_trans option_le_refl)
open backend_common (is_exn_tag)
open asm (arch_width_bits)
open misc (good_dimindex)
open stackLang (Globals NextFree HeapLength CurrHeap)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {s s1 s2 : dataSem.state γ ffi} {l1 l2 r1 r2 tag n : Nat}
  {locs : List (Nat × Nat)} {vals xs : List v} {z lv : v} {w : word α}

variable {k hd : Nat} {a : word_loc α}

theorem shiftNat {e : exp} (i : Nat)
    (h : word_exp t e = some (Word w)) (hi : i < dimindex α) (sh : ast.shift) :
    word_exp t (ShiftN sh e i) =
      (word_sh sh w i).map Word := by
  have hp : i < 2 ^ dimindex α := Nat.lt_trans hi (Nat.lt_two_pow_self)
  rw [ShiftN,word_exp,h,constNat]
  simp only [w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]

theorem rightNat {e : exp} (i : Nat)
    (h : word_exp t e = some (Word (n2w n))) (hi : i < dimindex α)
    (hn : n < dimword α) :
    word_exp t (ShiftN .Lsr e i) = some (Word (n2w (n / 2^i))) := by
  rw [shiftNat i h hi,word_sh,if_neg (by omega)]
  have ht : n / 2^i < 2 ^ dimindex α := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  unfold dimword at hn
  have he : (word_lsr (n2w n) i : word α) = n2w (n / 2^i) := by
    rw [← BitVec.toNat_inj,word_lsr,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    simp only [n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hn]
  simp only [he,Option.map_some]

theorem headerMath (hg : good_dimindex α) (ha : arch_width_bits c.arch_width = dimindex α)
    (hl : c.len_size ≠ 0) (hu : c.len_size+9 < dimindex α)
    (he : encode_header c (4*tag) k = some hd) :
    word_or (word_lsl (n2w (2*k)) (arch_width_bits c.arch_width-c.len_size-1))
      (word_or (n2w 3) (n2w (16*tag))) = (n2w hd : word α) := by
  unfold encode_header at he
  split at he <;> try contradiction
  rename_i h
  cases he
  let sh := arch_width_bits c.arch_width - c.len_size
  have hsh : sh < dimindex α := by unfold sh; omega
  have hsl : 2 ≤ sh := by unfold sh; omega
  have ht : 4*tag < 2^(sh-2) := h.1
  have hpow : 2^sh = 2^(sh-2)*4 := by
    conv => lhs; rw [show sh = sh-2+2 by omega, Nat.pow_add]
  have h16 : (word_or (n2w 3) (n2w (16*tag)) : word α) = n2w (16*tag+3) := by
    rw [word_or,BitVec.or_comm]
    have hh := data_to_word_assign_commonProof.multiplied_header_or (α := α) 4 3 tag
      ⟨by omega,by decide⟩
    rw [Nat.mul_comm 16]
    exact hh
  have hshift : (word_lsl (n2w (2*k)) (sh-1) : word α) = word_lsl (n2w k) sh := by
    have aux (v i : Nat) : (word_lsl (n2w v) i : word α) = n2w (v * 2^i) := by
      rw [← Nat.shiftLeft_eq, word_lsl, n2w, n2w]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, Nat.testBit_shiftLeft,
        hj, decide_true, Bool.true_and]
      have : j - i < dimindex α := by omega
      simp [this]
      grind
    rw [aux,aux,Nat.mul_comm 2 k,Nat.mul_assoc,← Nat.pow_succ',show (sh-1).succ = sh by omega]
  rw [h16,hshift,shifted_header_or sh _ _ ⟨hsh,by omega⟩]
  unfold data_to_word.make_header
  change n2w _ = (n2w (k * 2^sh + 4*tag*4 + 3) : word α)
  congr 1
  omega

theorem orZero (w : word α) : word_or w (n2w 0) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [word_or,n2w]

theorem headerExp
    (hg : good_dimindex α) (ha : arch_width_bits c.arch_width = dimindex α)
    (hl : c.len_size ≠ 0) (hu : c.len_size+9 < dimindex α)
    (he : encode_header c (4*tag) k = some hd)
    (h2 : get_var 2 t = some (Word (n2w (2*k))))
    (h6 : get_var 6 t = some (Word (n2w (16*tag)))) :
    word_exp t (.Op .Or [ShiftN .Lsl (.Var 2) (arch_width_bits c.arch_width-c.len_size-1),
        .Const 3,.Var 6]) = some (Word (n2w hd)) := by
  let i := arch_width_bits c.arch_width-c.len_size-1
  have hi : i < dimindex α := by unfold i; omega
  have hh := shiftNat i (var h2) hi .Lsl
  rw [word_sh,if_neg (by omega)] at hh
  unfold i at hh
  rw [word_exp]
  have h3 : word_exp t (.Const 3) = some (Word (n2w 3)) := constNat _ 3
  simp only [List.map_cons,List.map_nil,hh,h3,var h6,Option.map_some,the_words,word_op,
    List.foldr,orZero,headerMath hg ha hl hu he]

def fromTail (c : config) := list_Seq [
    .Assign 1 (.Lookup .NextFree),
    .Assign 5 (.Op .Or [ShiftN .Lsl (.Var 2) (arch_width_bits c.arch_width-c.len_size-1), .Const 3,.Var 6]),
    .Assign 7 (ShiftN .Lsr (.Var 2) 1), .Assign 9 (ShiftN .Lsr (.Var 6) 4),
    data_to_word.Make_ptr_bits_code c 9 7 3,
    .Call none (some FromList1_location) [0,1,4,2,3,5] none]

theorem tailFrom {b curr b1 : word α} {m1 : word α → word_loc α}
    (hs : state_rel c l1 l2 s t none locs)
    (h2 : get_var 2 t = some (Word (n2w (2*k)))) (h4 : get_var 4 t = some a)
    (h6 : get_var 6 t = some (Word (n2w (16*tag))))
    (hh : encode_header c (4*tag) k = some hd) (hk : 2*k < dimword α)
    (htag : 16*tag < dimword α) (ht : k < t.clock)
    (hf : FLOOKUP t.store NextFree = some (Word b))
    (hu : FLOOKUP t.store CurrHeap = some (Word curr))
    (hcopy : copy_list c t.store k (a, Word (n2w hd), b, t.memory, t.mdomain) = some (b1,m1)) :
    evaluate (fromTail c,t) =
      (some (Result (Loc l1 l2) [make_cons_ptr c (b-curr) tag k]),
      finish t (FUPDATE t.store (NextFree,Word b1)) m1 (peak t FromList1_location) (t.clock-k-1)) := by
  have hg := good hs
  obtain ⟨hshift,ha⟩ := widths (memRoot hs)
  obtain ⟨hl,hlen⟩ := memory_rel_len_size _ _ _ _ _ _ _ _ _ (memRoot hs)
  change c.len_size + 9 < dimindex α at hlen
  have h0 : get_var 0 t = some (Loc l1 l2) := hs.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h1 : word_exp t (.Lookup .NextFree) = some (Word b) := by rw [word_exp]; exact hf
  let u := set_var 1 (Word b) t
  let y := set_var 5 (Word (n2w hd)) u
  let z := set_var 7 (Word (n2w k)) y
  let q := set_var 9 (Word (n2w tag)) z
  have h5 := headerExp (t := u) hg ha hl hlen hh (by simp [u,getSet,h2]) (by simp [u,getSet,h6])
  have h7 : word_exp y (ShiftN .Lsr (.Var 2) 1) = some (Word (n2w k)) := by
    have hy : get_var 2 y = some (Word (n2w (2*k))) := by simp [y,u,getSet,h2]
    rw [rightNat 1 (var hy) (by omega) hk]
    rw [show 2*k/2^1 = k by omega]
  have h9 : word_exp z (ShiftN .Lsr (.Var 6) 4) = some (Word (n2w tag)) := by
    have hz : get_var 6 z = some (Word (n2w (16*tag))) := by simp [z,y,u,getSet,h6]
    rw [rightNat 4 (var hz) (by omega) htag]
    rw [show 16*tag/2^4 = tag by omega]
  have hq9 : get_var 9 q = some (Word (n2w tag)) := by simp [q,getSet]
  have hq7 : get_var 7 q = some (Word (n2w k)) := by simp [q,z,getSet]
  unfold data_to_word.shift_length at hshift
  obtain ⟨_,hptr⟩ := Make_ptr_bits_thm (β := Unit) c 9 3 tag 7 k q b curr
    ⟨ha,by decide,by omega,by change c.tag_bits < _; omega,by decide,by omega,
      by change c.len_bits < _; omega,by change c.len_bits + 1 < _; omega,hf,hu,hq9,hq7,
      by unfold data_to_word.shift_length; omega⟩
  let r := set_var 3 (make_cons_ptr c (b-curr) tag k) q
  have hr : get_vars [0,1,4,2,3,5] r = some
      (copyArgs l1 l2 k a b (make_cons_ptr c (b-curr) tag k) (Word (n2w hd))) := by
    simp [r,q,z,y,u,get_vars,getSet,h2,h4,h0,copyArgs]
  obtain ⟨md,hc⟩ := (stubsFrom hs).2
  simp only [fromTail,list_Seq]
  rw [assignNext h1,assignNext h5,assignNext h7,assignNext h9,seq,hptr,if_pos rfl]
  erw [tailCall hr hc (show r.clock ≠ 0 by change t.clock ≠ 0; omega)]
  exact copySpec (s := r) hc ha hshift hg ht hk hcopy

def num (n : Nat) := v.Number (int_of_num n)

theorem fromFacts (hs : state_rel c l1 l2 s t none locs)
    (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack))
    (ha : do_app (BlockOp (FromList tag)) [num xs.length,lv] s1 = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs) :
    saved s s2 ∧
    z = v.Block (if xs = [] then 0 else THE s.tstamps) tag xs ∧
    THE s2.tstamps = (if xs = [] then THE s.tstamps else THE s.tstamps + 1) ∧
    option_le (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd (size_of_stack s.stack)
      (lookup FromList1_location s.stack_frame_sizes))) s2.stack_max := by
  obtain ⟨ss,env,stk,hstk,rfl⟩ := popped hp henv
  have hts := hs.2.2.2.2.2.2.2.2.2.1
  have hsz := (sizes hs).1
  have hle := (sizes hs).2.1
  have he := (sizes hs).2.2.1
  rw [hstk] at hsz
  change stack_size t.stack = OPTION_MAP2 HAdd.hAdd ss (size_of_stack stk) at hsz
  obtain ⟨x,ys,ts,hv,hx,_,rfl⟩ := fromResult ha
  obtain ⟨rfl,rfl⟩ : lv = x ∧ xs = ys := by
    have : lv = x := (List.cons.inj (List.cons.inj hv).2).1
    subst x
    exact ⟨rfl,Option.some.inj (hl.symm.trans hx)⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    change IS_SOME (if xs = [] then s.tstamps else OPTION_MAP Nat.succ s.tstamps)
    split
    · exact hts
    · cases ht : s.tstamps <;> simp [ht,IS_SOME,OPTION_MAP] at hts ⊢
  · rw [start,fromAux] at ha
    simp only [num,hl] at ha
    cases xs with
    | nil => simp [LENGTH,int_of_num] at ha; exact ha.1.symm
    | cons x ys =>
      simp only [if_true,dataSem.with_fresh_ts] at ha
      split at ha
      · rename_i ht
        change s.tstamps = none at ht
        simp [IS_SOME,ht] at hts
      · rename_i st ht
        change s.tstamps = some st at ht
        have hv := (Prod.mk.inj (semanticPrimitives.result.Rval.inj ha)).1
        simpa [ht,THE] using hv.symm
  · change THE (if xs = [] then s.tstamps else OPTION_MAP Nat.succ s.tstamps) = _
    split
    · rfl
    · cases ht : s.tstamps <;> simp [ht,IS_SOME,THE,OPTION_MAP] at hts ⊢
  · change option_le (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd (size_of_stack s.stack)
        (lookup FromList1_location s.stack_frame_sizes))) (OPTION_MAP2 MAX s.stack_max
      (OPTION_MAP2 HAdd.hAdd
        (OPTION_MAP2 MAX (lookup FromList_location s.stack_frame_sizes) (lookup FromList1_location s.stack_frame_sizes))
        (OPTION_MAP2 HAdd.hAdd (size_of_stack stk) ss)))
    rw [hstk]
    change option_le (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd
      (OPTION_MAP2 HAdd.hAdd ss (size_of_stack stk)) _)) _
    generalize lookup FromList_location s.stack_frame_sizes = a
    generalize lookup FromList1_location s.stack_frame_sizes = b
    generalize size_of_stack stk = m
    generalize t.stack_max = r at hle ⊢
    generalize s.stack_max = q at hle ⊢
    cases r <;> cases q <;> cases a <;> cases b <;> cases m <;> cases ss <;>
      simp [option_le,OPTION_MAP2,← maxEq] at hle ⊢ <;> omega

def fromLimit (c : config) := min (2^c.len_size) (2^arch_width_bits c.arch_width/16)

theorem fromBounds (hs : state_rel c l1 l2 s t none locs) (he : encode_header c (4*tag) 0 ≠ none) :
    16*tag < dimword α ∧ 8*tag < dimword α/4 ∧ tag < dimword α/4 ∧
    fromLimit c < dimword α/8 ∧
    ∀ n, n < fromLimit c → ∃ hd, encode_header c (4*tag) n = some hd := by
  have hw := (widths (memRoot hs)).2
  unfold encode_header at he
  split at he <;> try contradiction
  rename_i h
  rw [hw] at h
  unfold fromLimit dimword
  rw [hw]
  have hd : 16 < 2^dimindex α := by rcases good hs with e|e <;> rw [e] <;> decide
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro n hn
  refine ⟨data_to_word.make_header c (4*tag) n,?_⟩
  unfold encode_header
  have hp : n < 2^(dimindex α - 4) := by
    rcases good hs with e|e <;> rw [e] at hn ⊢ <;> omega
  rw [hw,if_pos ⟨h.1,h.2.1,hp,by omega⟩]

def outcome (c : config) (l1 l2 r1 r2 : Nat) (s s2 : dataSem.state γ ffi)
    (t : state α γ ffi) (locs : List (Nat × Nat)) (z : v) (fail : Prop)
    (res : Option (result α) × state α γ ffi) :=
  (res.1 = some NotEnoughSpace ∧ res.2.ffi = t.ffi ∧ option_le res.2.stack_max s2.stack_max ∧ fail) ∨
  ∃ u k, res.1 = some (Result (Loc l1 l2) [u]) ∧
    state_rel c r1 r2 (back s s2 k) res.2 (some [(z,u)]) locs

theorem fromSuccess {failure : Prop} {env : spt v} {t' : state α γ ffi}
    (hs : state_rel c l1 l2 s t none locs) (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack))
    (ha : do_app (BlockOp (FromList tag)) [num xs.length,lv] s1 = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs) (hnil : xs = [] → is_exn_tag tag)
    (he : encode_header c (4*tag) 0 ≠ none)
    (ht : t.clock = MustTerminate_limit α - 1)
    (hv : dataSem.get_vars [0,1,2] env = some [num xs.length,lv,num (8*tag)])
    (hr : state_rel c l1 l2 {s with locals := env, space := xs.length+1} t' none locs)
    (hk : xs.length < fromLimit c) :
    outcome c l1 l2 r1 r2 s s2 t locs z failure (evaluate (fromTail c,t')) := by
  obtain ⟨hd,hz,hts,_⟩ := fromFacts hs hp henv ha hl
  obtain ⟨htg,h8,_,_,he'⟩ := fromBounds hs he
  obtain ⟨header,hh⟩ := he' _ hk
  have hw := (widths (memRoot hs)).2
  have hk' : xs.length < dimword α/16 := by
    unfold fromLimit at hk
    rw [hw] at hk
    unfold dimword; omega
  simp only [dataCons] at hv
  have h2 := smallReg hr hv.1 (by omega)
  have h6 := smallReg hr hv.2.2.1 h8
  rw [show 2*(8*tag) = 16*tag by omega] at h6
  obtain ⟨u,h4,hm⟩ := varRest hr hv.2.1
  obtain ⟨b,d,m,b1,_,hf,hu,hcopy,hout⟩ := memory_rel_FromList (β := Unit) lv xs tag c _ _ _ _ _ _ _ _ _ header
    ⟨hl,hnil,hm,hh,by simp [LENGTH],good hs⟩
  have hclock : t'.clock = t.clock := hr.2.1.trans hs.2.1.symm
  have ht' : xs.length < t'.clock := by
    rw [hclock, ht]
    exact IMP_LESS_MustTerminate_limit _ (by omega)
  rw [tailFrom hr h2 h4 h6 hh (by omega) htg ht' hf hu hcopy]
  refine Or.inr ⟨_,t'.clock-xs.length-1,rfl,?_⟩
  have hsd : saved {s with locals := env,space := xs.length+1} s2 := hd
  have hpeak : option_le (peak t' FromList1_location) s2.stack_max := by
    obtain ⟨hsz,hle,hss,_⟩ := sizes hr
    unfold peak
    rw [hsz,hss]
    have hbound := (fromFacts hs hp henv ha hl).2.2.2
    have hx := (backendProps.option_le_max _ _ _).mp hbound
    exact (backendProps.option_le_max _ _ _).mpr ⟨option_le_trans _ _ _ ⟨hle,hx.1⟩,hx.2⟩
  apply doneRel hr hsd (lowerMax _ _) hpeak (.inr ⟨b1,rfl⟩)
  rw [hts,hz]
  exact memory_rel_zero_space _ _ _ _ _ _ _ _ _ hout

def fromFail (c : config) (s s1 : dataSem.state γ ffi) (lv : v) (n d : Nat) :=
  c.gc_kind ≠ data_to_word.None ∧ no_thunks_in_refs s.refs →
    ¬small_num s.limits.arch_64_bit (int_of_num n) ∨ ¬n < d/16 ∨ ¬n < 2^c.len_size ∨
      s1.limits.heap_limit < size_of_heap_args [num n,lv] s1 + n + 1

def fromSlow (c : config) : prog := .Seq (data_to_word.BignumHalt 2)
  (.Seq (.Assign 1 (.Var 2)) (.Seq (data_to_word.AllocVar c (fromLimit c) names3) (fromTail c)))

theorem slowPath
    (hs : state_rel c l1 l2 s t none locs) (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack))
    (ha : do_app (BlockOp (FromList tag)) [num xs.length,lv] s1 = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs) (hnil : xs = [] → is_exn_tag tag)
    (he : encode_header c (4*tag) 0 ≠ none)
    (ht : t.clock = MustTerminate_limit α - 1)
    (hv : dataSem.get_vars [0,1,2] s.locals = some [num xs.length,lv,num (8*tag)])
    (hb : option_le s.stack_max s2.stack_max)
    (hsize : size_of_heap (cut_locals names3 s) ≤ size_of_heap_args [num xs.length,lv] s1)
    (hw : get_var 2 t = some (Word w)) :
    outcome c l1 l2 r1 r2 s s2 t locs z (fromFail c s s1 lv xs.length (dimword α))
      (evaluate (fromSlow c,t)) := by
  obtain ⟨_,_,_,hlim,_⟩ := fromBounds hs he
  have hg := good hs
  obtain ⟨r,hev,hf,hf',hstack⟩ := data_to_word_assign_commonProof.evaluate_BignumHalt2
    _ _ _ _ _ _ _ _ ⟨hs,hw⟩
  have hnum := (dataCons.mp hv).1
  obtain ⟨_,hw',hbit⟩ := data_to_word_assign_commonProof.state_rel_get_var_Number_IMP_alt
    _ _ _ _ _ _ (Word w) 0 _ ⟨hs,hnum,hw⟩
  cases hw'
  rw [smallNat hg] at hbit
  rw [fromSlow,seq,hev]
  by_cases hsmall : xs.length < dimword α/4
  · rw [if_neg (show ¬fcp_index w 0 by rw [hbit];simp [hsmall]), if_pos rfl]
    have h2 : get_var 2 t = some (Word (n2w (2*xs.length))) := smallReg hs hnum hsmall
    obtain ⟨env,hcut,hv'⟩ := cutThree hv
    let u := set_var 1 (Word (n2w (2*xs.length))) t
    have hu := scratchRel hs (n2w (2*xs.length))
    have g1 : get_var 1 u = some (Word (n2w (2*xs.length))) := by simp [u,getSet]
    obtain ⟨q,t',heval⟩ : ∃ q t', evaluate (data_to_word.AllocVar c (fromLimit c) names3,u) = (q,t') :=
      ⟨_,_,rfl⟩
    obtain ⟨hf,hok⟩ := AllocVar_thm _ _ _ _ u _ _ _ _ _ _ _ ⟨hu,hcut,g1,heval,hlim⟩
    have hn : w2n (n2w (2*xs.length) : word α) / 2 = xs.length := by
      unfold dimword at hsmall
      rw [w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hn] at hf hok
    erw [assignNext (var h2),seq,heval]
    by_cases hq : q = some NotEnoughSpace
    · obtain ⟨hffi,hmax,hheap⟩ := hf hq
      subst q
      rw [if_neg (by simp)]
      refine Or.inl ⟨rfl,hffi.trans hs.1.symm,option_le_trans _ _ _ ⟨hmax,hb⟩,?_⟩
      intro hgc
      by_cases hlt : xs.length < fromLimit c
      · have hh := hheap ⟨hgc.1,hlt,hgc.2⟩
        have heq : s1.limits = s.limits := by
          obtain ⟨_,_,_,_,rfl⟩ := popped hp henv
          rfl
        rw [heq]
        exact Or.inr (Or.inr (Or.inr (by omega)))
      · unfold fromLimit at hlt
        rw [(widths (memRoot hs)).2] at hlt
        unfold dimword
        exact Or.inr (by omega)
    · obtain ⟨hlt,hr,_,_,_,_,_,rfl⟩ := hok hq
      rw [if_pos rfl]
      exact fromSuccess hs hp henv ha hl hnil he ht hv' hr hlt
  · rw [if_pos (hbit.mpr hsmall),if_neg (by simp)]
    refine Or.inl ⟨rfl,hf.trans hf'.symm,
      option_le_trans _ _ _ ⟨hstack,option_le_trans _ _ _ ⟨(sizes hs).2.1,hb⟩⟩,?_⟩
    intro _
    exact Or.inl (fun h => hsmall ((smallArch hs).mp h))

def immBody : prog := .Seq (.Assign 6 (ShiftN .Lsr (.Var 6) 3)) (.Return 0 [6])

theorem earlyReturn {failure : Prop}
    (hs : state_rel c l1 l2 s t none locs) (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack))
    (ha : do_app (BlockOp (FromList tag)) [num 0,lv] s1 = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some []) (hnot : ¬is_exn_tag tag)
    (he : encode_header c (4*tag) 0 ≠ none) (hb : option_le s.stack_max s2.stack_max)
    (h6 : get_var 6 t = some (Word (n2w (16*tag)))) :
    outcome c l1 l2 r1 r2 s s2 t locs z failure (evaluate (immBody,t)) := by
  obtain ⟨hd,hz,hts,_⟩ := fromFacts hs hp henv ha hl
  obtain ⟨htg,_,ht,_,_⟩ := fromBounds hs he
  have hg := good hs
  have h0 : get_var 0 t = some (Loc l1 l2) := hs.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h3 : 3 < dimindex α := by rcases hg with hg|hg <;> omega
  have hh := rightNat 3 (var h6) h3 htg
  rw [show 16*tag / 2^3 = 2*tag by omega] at hh
  let r := set_var 6 (Word (n2w (2*tag))) t
  have hr0 : get_var 0 r = some (Loc l1 l2) := by simp [r,getSet,h0]
  have hr6 : get_var 6 r = some (Word (n2w (2*tag))) := by simp [r,getSet]
  rw [immBody,assignNext hh,ret1 hr0 hr6]
  refine Or.inr ⟨_,t.clock,rfl,?_⟩
  apply doneRel (st := t.store) (m := t.memory) (sm := t.stack_max) (k := t.clock)
    hs hd (option_le_refl _) (option_le_trans _ _ _ ⟨(sizes hs).2.1,hb⟩) (.inl rfl)
  rw [hts,hz,if_pos rfl,if_pos rfl]
  apply IMP_memory_rel_Cons_empty _ _ _ _ _ _ _ _ _ _ _
  refine ⟨memory_rel_zero_space _ _ _ _ _ _ _ _ _ (toRest hs),ht,hnot,hg,?_⟩
  unfold dimword at ht
  rw [BlockNil,word_lsl,← BitVec.toNat_inj,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp only [n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show tag < 2^dimindex α by omega)]
  rw [Nat.mul_comm 2 tag]

theorem fromRun
    (hs : state_rel c l1 l2 s t none locs) (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack))
    (ha : do_app (BlockOp (FromList tag)) [num xs.length,lv] s1 = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs)
    (he : encode_header c (4*tag) 0 ≠ none)
    (ht : t.clock = MustTerminate_limit α - 1)
    (hv : dataSem.get_vars [0,1,2] s.locals = some [num xs.length,lv,num (8*tag)])
    (hb : option_le s.stack_max s2.stack_max)
    (hsize : size_of_heap (cut_locals names3 s) ≤ size_of_heap_args [num xs.length,lv] s1)
    (hw : get_var 2 t = some (Word w)) (hw0 : (w = n2w 0) = (xs = []))
    (htest : good_dimindex α ∧ 16*tag < dimword α ∧ get_var 6 t = some (Word (n2w (16*tag))) →
       evaluate (.If .Lower 6 (.Imm 160) immBody (.If .Test 6 (.Imm 16) .Skip immBody),t) =
         if is_exn_tag tag then (none,t) else evaluate (immBody,t)) :
    outcome c l1 l2 r1 r2 s s2 t locs z (fromFail c s s1 lv xs.length (dimword α))
      (evaluate (FromList_code c,t)) := by
  obtain ⟨htg,h8,_,_,_⟩ := fromBounds hs he
  have h6 : get_var 6 t = some (Word (n2w (16*tag))) := by
    have h := smallReg hs (dataCons.mp (dataCons.mp (dataCons.mp hv).2).2).1 h8
    rw [show 2*(8*tag) = 16*tag by omega] at h
    exact h
  change outcome _ _ _ _ _ _ _ _ _ _ _ (evaluate (.Seq
    (.If .Equal 2 (.Imm 0) (.If .Lower 6 (.Imm 160) immBody (.If .Test 6 (.Imm 16) .Skip immBody)) .Skip)
    (fromSlow c),t))
  rw [seq,equalZero hw]
  by_cases hnil : xs = []
  · rw [if_pos (hw0.mpr hnil),htest ⟨good hs,htg,h6⟩]
    by_cases hex : is_exn_tag tag
    · rw [if_pos hex,if_pos rfl]
      exact slowPath hs hp henv ha hl (fun _ => hex) he ht hv hb hsize hw
    · rw [if_neg hex]
      subst xs
      have ho := earlyReturn (r1 := r1) (r2 := r2) (failure := fromFail c s s1 lv 0 (dimword α))
        hs hp henv ha hl hex he hb h6
      have hn : (evaluate (immBody,t)).1 ≠ none := by
        rcases ho with ⟨h,_⟩|⟨_,_,h,_⟩ <;> rw [h] <;> simp
      rw [if_neg hn]
      exact ho
  · rw [if_neg (fun h => hnil (hw0.mp h)),skipEval,if_pos rfl]
    exact slowPath hs hp henv ha hl (fun h => (hnil h).elim) he ht hv hb hsize hw

end
end Aux.M19PartE
