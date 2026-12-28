import CakeML.Aux.M19PartE.Call

open Classical HOL wordSem wordLang
open sptree (lookup inter toAList fromList)
open dataSem (v do_app size_of_stack size_of_heap_args size_of_heap no_thunks_in_refs small_num)
open closLang (BlockOp FromList ListAppend)
open semanticPrimitives (Rval)
open data_to_word (adjust_sets config adjust_var encode_header list_Seq FromList1_location FromList1_code
  FromList_location FromList_code Append_location Append_code AppendMainLoop_location AppendMainLoop_code
  AppendLenLoop_location AppendLenLoop_code)
open data_to_word_gcProof
open data_to_word_memoryProof
open data_to_word_assign_commonProof (domain_adjust_sets evaluate_IMP_domain_union state_rel_push_env_loc is_env shifted_header_or Make_ptr_bits_thm IMP_LESS_MustTerminate_limit memory_rel_len_size)
open backendProps (option_le option_le_trans option_le_refl)
open backend_common (is_exn_tag)
open asm (arch_width_bits)
open misc (good_dimindex)
open stackLang (Temp TriggerGC Globals NextFree HeapLength CurrHeap)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {s s1 s2 : dataSem.state γ ffi} {l1 l2 r1 r2 tag n : Nat}
  {locs : List (Nat × Nat)} {vals xs : List v} {z lv : v} {w : word α}

variable {k hd : Nat} {a : word_loc α}

variable {i d q l : Nat} {p : prog} {args : List Nat} {ns : spt Unit}
  {ws : List (word_loc α)} {env : spt v} {y1 y2 : spt (word_loc α)} {md : backend_common.metadata}

open data_to_word (shift_length small_shift_length make_header)
open asm (arch_shift)
open dataSem (v_to_list list_to_v)
open set_sep (STAR fun2set SEP_T)
open misc (word_list_exists word_list fromList2)
variable {sp : Nat} {nf curr trig ptr : word α} {u v2 : word_loc α} {x y : v}

theorem tempRel (h : state_rel c l1 l2 s t none locs) (i : word (Fin 5)) (w : word_loc α) :
    state_rel c l1 l2 s (set_store (.Temp i) w t) none locs := by
  obtain ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,hm⟩ := h
  refine ⟨a,b,c1,e,f,g,?_,h2,h3,h4,?_,h6,h7,h8,h9,h10,h11,h12,h13,?_,?_⟩
  · simpa [code_oracle_rel,set_store,FLOOKUP,FUPDATE] using h1
  · simpa [EVERY,IN,FDOM,set_store,FUPDATE] using h5
  · simpa [set_store,FLOOKUP,FUPDATE] using h14
  · change memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain _ at hm
    change memory_rel c t.be (THE s.tstamps) s.refs s.space (FUPDATE t.store (Temp i,w)) t.memory t.mdomain _
    rw [memory_rel_Temp]
    simpa [set_store,FAPPLY,FUPDATE] using hm

def temps (t : state α γ ffi) (u v2 : word_loc α) (p : word α) :=
  set_store (.Temp 2) (Word p) (set_store (.Temp 1) v2 (set_store (.Temp 0) u t))

theorem tempData (h : state_rel c l1 l2 s t none locs) (u v2 : word_loc α) (p : word α) :
    state_rel c l1 l2 s (temps t u v2 p) none locs :=
  tempRel (tempRel (tempRel h _ _) _ _) _ _

theorem tempSlots (t : state α γ ffi) (u v2 : word_loc α) (p : word α) :
    FLOOKUP (temps t u v2 p).store (Temp (n2w 0)) = some u ∧
    FLOOKUP (temps t u v2 p).store (Temp (n2w 1)) = some v2 ∧
    FLOOKUP (temps t u v2 p).store (Temp (n2w 2)) = some (Word p) ∧
    FLOOKUP (temps t u v2 p).store NextFree = FLOOKUP t.store NextFree ∧
    FLOOKUP (temps t u v2 p).store TriggerGC = FLOOKUP t.store TriggerGC ∧
    FLOOKUP (temps t u v2 p).store CurrHeap = FLOOKUP t.store CurrHeap ∧
    rest s (temps t u v2 p) = rest s t := by
  have hd : dimindex (Fin 5) = 5 := Aux.dimindex_fin 5 (by decide)
  have ne (a b : Nat) (ha : a < 32) (hb : b < 32) (h : a ≠ b) :
      (n2w a : word (Fin 5)) ≠ n2w b := by
    rw [Ne,← BitVec.toNat_inj]
    simp only [n2w,BitVec.toNat_ofNat,hd,Nat.mod_eq_of_lt (show a < 2^5 from ha),
      Nat.mod_eq_of_lt (show b < 2^5 from hb),h,not_false_eq_true]
  have h01 := ne 0 1 (by decide) (by decide) (by decide)
  have h02 := ne 0 2 (by decide) (by decide) (by decide)
  have h12 := ne 1 2 (by decide) (by decide) (by decide)
  simp [temps,set_store,FLOOKUP,FUPDATE,rest,FAPPLY,show (0 : word (Fin 5)) = n2w 0 by rfl,show (1 : word (Fin 5)) = n2w 1 by rfl,show (2 : word (Fin 5)) = n2w 2 by rfl,h01,h02,h12]

theorem archShift (ha : arch_width_bits c.arch_width = dimindex α) :
    arch_shift c.arch_width = backend_common.word_shift (dimindex α) := by
  rw [← ha]
  cases c.arch_width <;> rfl

def initPtr (c : config) (nf curr : word α) :=
  word_or (word_lsl (nf-curr) (shift_length c - backend_common.word_shift (dimindex α)))
    (word_or (n2w 1) (ptr_bits c 0 2))

theorem initPtrExp
    (ha : arch_width_bits c.arch_width = dimindex α) (hsh : shift_length c < dimindex α)
    (h1 : get_var 1 t = some (Word nf)) (hcurr : FLOOKUP t.store CurrHeap = some (Word curr)) :
    word_exp t (.Op .Or [ShiftN .Lsl (.Op .Sub [.Var 1,.Lookup .CurrHeap])
      (shift_length c-arch_shift c.arch_width), .Const (data_to_word.get_lowerbits c (data_to_word.ptr_bits c 0 2))]) =
      some (Word (initPtr c nf curr)) := by
  have hcur : word_exp t (.Lookup .CurrHeap) = some (Word curr) := by rw [word_exp];exact hcurr
  have hsub := minus (var h1) hcur
  have hi : shift_length c - arch_shift c.arch_width < dimindex α := by omega
  have hshift := shiftNat _ hsub hi .Lsl
  rw [word_sh, if_neg (by omega)] at hshift
  have hl : 0 < small_shift_length c ∧ small_shift_length c ≤ dimindex α := by
    unfold shift_length at hsh
    unfold small_shift_length
    omega
  have hlower : (i2w (data_to_word.get_lowerbits c (data_to_word.ptr_bits c 0 2)) : word α) =
      word_or (n2w 1) (ptr_bits c 0 2) := by
    rw [data_to_word.get_lowerbits,i2w_int_or]
    have he := data_to_word_assign_commonProof.i2w_mod_pow2 (α := α) _ (data_to_word.ptr_bits c 0 2) hl
    change i2w (int_mod _ (Int.ofNat _)) = _ at he
    rw [he,compiler_ptr_bits_i2w,show (i2w 1 : word α) = n2w 1 from i2nat 1]
    have hg := get_lowerbits_ptrbits (α := α) c 0 2
    rw [get_lowerbits] at hg
    rw [hg,word_or,BitVec.or_comm]
  rw [word_exp]
  simp only [List.map_cons,List.map_nil,hshift,Option.map_some,word_exp.eq_1,hlower,
    the_words,word_op,List.foldr,orZero,initPtr]
  rw [archShift ha]

theorem storeAny {i : stackLang.store_name} {e : exp} (h : word_exp t e = some u)
    (hi : i ≠ .Handler ∧ i ≠ .BitmapBase) :
    evaluate (.Seq (.Set i e) p,t) = evaluate (p,set_store i u t) := by
  rw [seq,evaluate]
  simp [h,hi]

def beginMain (t : state α γ ffi) (c : config) (l1 l2 : Nat) (u : word_loc α)
    (nf curr w : word α) (sp : Nat) :=
  let ptr := initPtr c nf curr
  enter AppendMainLoop_location [Loc l1 l2,Word nf,Word w,Word (n2w (make_header c 0 2)),
    Word (bytes_in_word * n2w sp),Word ptr] (temps t u (Word w) ptr)

theorem enterMain
    (hs : state_rel c l1 l2 s t none locs)
    (hen : encode_header c 0 2 ≠ none)
    (h2 : get_var 2 t = some u) (h4 : get_var 4 t = some (Word w))
    (htest : ¬w &&& n2w 1 = n2w 0)
    (hcurr : FLOOKUP t.store CurrHeap = some (Word curr))
    (hf : FLOOKUP t.store NextFree = some (Word nf))
    (htg : FLOOKUP t.store TriggerGC = some (Word trig))
    (he : trig - nf = bytes_in_word * n2w sp)
    (ht : t.clock ≠ 0) :
    evaluate (Append_code c,t) = checked (evaluate (AppendMainLoop_code c,
      beginMain t c l1 l2 u nf curr w sp)) := by
  obtain ⟨hshift,ha⟩ := widths (memRoot hs)
  have h0 : get_var 0 t = some (Loc l1 l2) := hs.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have henc : encode_header c 0 2 = some (make_header c 0 2) := by
    unfold encode_header at hen ⊢
    split
    · rfl
    · rename_i h
      rw [if_neg h] at hen
      contradiction
  obtain ⟨md,hc⟩ := (stubsAppend hs).2.1
  let t0 := set_store (.Temp 0) u t
  let t1 := set_store (.Temp 1) (Word w) t0
  have h4' : get_var 4 t0 = some (Word w) := h4
  have hf' : word_exp t1 (.Lookup .NextFree) = some (Word nf) := by
    simpa [word_exp,get_store,t1,t0,set_store,FLOOKUP,FUPDATE] using hf
  let r := set_var 3 (Word (n2w (make_header c 0 2))) (set_var 1 (Word nf) t1)
  have g1 : get_var 1 r = some (Word nf) := by simp [r,getSet]
  have ht' : word_exp r (.Lookup .TriggerGC) = some (Word trig) := by
    simpa [word_exp,get_store,r,set_var,t1,t0,set_store,FLOOKUP,FUPDATE] using htg
  let y := set_var 5 (Word (bytes_in_word * n2w sp)) r
  have g1' : get_var 1 y = some (Word nf) := by simp [y,getSet,g1]
  have hcurr' : FLOOKUP y.store CurrHeap = some (Word curr) := by
    simpa [y,set_var,r,t1,t0,set_store,FLOOKUP,FUPDATE] using hcurr
  let ptr := initPtr c nf curr
  let r7 := set_var 7 (Word ptr) y
  have g7 : get_var 7 r7 = some (Word ptr) := by simp [r7,getSet]
  let r2 := set_store (.Temp 2) (Word ptr) r7
  have harg : get_vars [0,1,4,3,5,7] r2 = some [Loc l1 l2,Word nf,Word w,Word (n2w (make_header c 0 2)),
      Word (bytes_in_word * n2w sp),Word ptr] := by
    have hvar (i : Nat) : get_var i r2 = get_var i r7 := rfl
    have hvar' (i : Nat) : get_var i t1 = get_var i t := rfl
    simp [get_vars,hvar,r7,y,r,getSet,hvar',h0,h4]
  rw [Append_code,henc]
  simp only [list_Seq]
  erw [testOne h4,if_neg htest,storeAny (i := Temp 0) (var h2) (by simp),
    storeAny (i := Temp 1) (var h4') (by simp),assignNext hf',assignNext (constNat _ _),
    assignNext (minus ht' (var g1)),he,assignNext (initPtrExp ha hshift g1' hcurr'),
    storeAny (i := Temp 2) (var g7) (by simp),tailCall harg hc ht]
  rfl

theorem mainRegs (t : state α γ ffi) (c : config) (l1 l2 : Nat) (u : word_loc α)
    (nf curr w : word α) (sp : Nat) :
    regs (beginMain t c l1 l2 u nf curr w sp) nf w (n2w (make_header c 0 2)) (initPtr c nf curr)
      sp 0 l1 l2 := by
  simp [regs,beginMain,enter,get_var,call_env,fromList2,FOLDL,Aux.lookup_insert]

theorem mainMem {ts : Nat} {vars : List (v × word_loc α)}
    (hm : memory_rel c t.be ts s.refs sp t.store t.memory t.mdomain vars)
    (l1 l2 : Nat) (u : word_loc α) (nf curr w : word α) :
    let r := beginMain t c l1 l2 u nf curr w sp
    memory_rel c r.be ts s.refs sp r.store r.memory r.mdomain vars := by
  simp only [beginMain,enter,call_env,dec_clock,temps,set_store,memory_rel_Temp]
  exact hm

open dataSem (do_stack do_lim_safe do_app_aux do_space space_consumed with_fresh_ts check_lim)
open semanticPrimitives (Rerr Rabort Rtype_error)

def prepA (s : dataSem.state γ ffi) (vs : List v) :=
  do_stack (BlockOp ListAppend) vs
    (do_lim_safe { s with
      space := 0
      safe_for_space := s.safe_for_space ∧ no_thunks_in_refs s.refs ∧
        size_of_heap_args vs s + space_consumed s (BlockOp ListAppend) vs ≤ s.limits.heap_limit
      peak_heap_length := MAX s.peak_heap_length
        (size_of_heap_args vs s + space_consumed s (BlockOp ListAppend) vs) } (BlockOp ListAppend) vs)

theorem startA (s : dataSem.state γ ffi) (vs : List v) :
    do_app (BlockOp ListAppend) vs s =
      do_app_aux (BlockOp ListAppend) vs (prepA s vs) := by
  simp only [do_app, prepA, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, if_false, do_space, dataLang.op_space_reset, if_true]

set_option maxHeartbeats 800000 in
theorem auxA (s : dataSem.state γ ffi) (vs : List v) :
    do_app_aux (BlockOp ListAppend) vs s =
    match vs with
    | [x,y] =>
      match v_to_list x with
      | none => Rerr (Rabort Rtype_error)
      | some xs =>
        match v_to_list y with
        | none => Rerr (Rabort Rtype_error)
        | some _ => with_fresh_ts s xs.length fun ts s' => Rval (list_to_v ts y xs, check_lim s' 2)
    | _ => Rerr (Rabort Rtype_error) := by
  match vs with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [a,b] =>
    unfold do_app_aux
    dsimp only
    cases v_to_list a <;> cases v_to_list b <;> rfl

theorem resultA (h : do_app (BlockOp ListAppend) vals s = Rval (z,s2)) (ht : IS_SOME s.tstamps) :
    ∃ x y xs ys, vals = [x,y] ∧ v_to_list x = some xs ∧ v_to_list y = some ys ∧
      z = list_to_v (THE s.tstamps) y xs ∧
      s2 = check_lim {prepA s vals with tstamps := some (THE s.tstamps + xs.length)} 2 := by
  rw [startA,auxA] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  unfold with_fresh_ts at h
  split at h
  · rename_i he
    change s.tstamps = none at he
    simp [he,IS_SOME] at ht
  · rename_i ts he
    change s.tstamps = some ts at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (semanticPrimitives.result.Rval.inj h)
    refine ⟨_,_,_,_,rfl,by assumption,by assumption,?_,?_⟩ <;> rw [he] <;> rfl

theorem safeA {ys : List v} (hx : v_to_list x = some xs) (hy : v_to_list y = some ys)
    (h : (prepA s [x,y]).safe_for_space) :
    (1 < s.limits.length_limit ∧ 3 * (xs.length+1) < 2^dataSem.arch_size s.limits / 8) ∧
    no_thunks_in_refs s.refs ∧ size_of_heap_args [x,y] s + (xs.length+1)*3 ≤ s.limits.heap_limit := by
  have hsp : space_consumed s (BlockOp ListAppend) [x,y] = (xs.length+1)*3 := by
    change (match v_to_list x with | none => 0 | some l => Nat.succ l.length * 3) = _
    rw [hx]
  have hb := h.1
  simp only [prepA,do_lim_safe,dataSem.lim_safe,hx,hy,hsp,LENGTH] at hb
  exact ⟨hb.1,hb.2.2⟩

theorem encA (hs : state_rel c l1 l2 s t none locs) (h : 1 < s.limits.length_limit) :
    encode_header c 0 2 = some (make_header c 0 2) := by
  rw [(arch hs).1] at h
  have hh := Nat.pow_lt_pow_right (a := 2) (by decide) h
  rw [encode_header,(widths (memRoot hs)).2]
  rcases good hs with hg|hg <;> rw [hg,if_pos ⟨Nat.two_pow_pos _,by decide,by decide,hh⟩]

def pairMem (c : config) (s : dataSem.state γ ffi) (t : state α γ ffi) (sp : Nat)
    (x y : v) (w : word α) (u : word_loc α) :=
  memory_rel c t.be (THE s.tstamps) s.refs sp t.store t.memory t.mdomain
    ((x,Word w)::(y,u)::rest s t)

theorem inputA (hs : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_vars [0,1] s.locals = some [y,x]) (hx : v_to_list x = some xs) :
    ∃ w u, get_var 2 t = some u ∧ get_var 4 t = some (Word w) ∧
      (w &&& n2w 1 = n2w 0) = (xs = []) ∧ pairMem c s t s.space x y w u := by
  obtain ⟨hy,hv'⟩ := dataCons.mp hv
  have hvx := (dataCons.mp hv').1
  obtain ⟨v2,h4,hm⟩ := varRest hs hvx
  obtain ⟨w,rfl,hbit,_⟩ := listTest hm hx (good hs)
  obtain ⟨u,h2,_⟩ := varRest hs hy
  have hvars : dataSem.get_vars [1,0] s.locals = some [x,y] :=
    dataCons.mpr ⟨hvx,dataCons.mpr ⟨hy,rfl⟩⟩
  have hw : get_vars (MAP adjust_var [1,0]) t = some [Word w,u] := by
    simp [get_vars,MAP,h4,h2]
  have hmem := memory_rel_get_vars_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨memRoot hs,hvars,hw⟩
  refine ⟨w,u,h2,h4,hbit,memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hmem⟩
  intro a ha
  simp [MEM,APPEND,ZIP,rest] at ha ⊢
  grind

theorem currA (hs : state_rel c l1 l2 s t none locs) :
    ∃ curr, FLOOKUP t.store CurrHeap = some (Word curr) := by
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := memRoot hs
  obtain ⟨curr,_,_,_,he,_⟩ := hh.2.2.2.2.2.2.2.2
  exact ⟨curr,he⟩

def successA (c : config) (l1 l2 : Nat) (s s2 : dataSem.state γ ffi)
    (t : state α γ ffi) (locs : List (Nat × Nat)) (y : v) (xs : List v) :=
  outcome c l1 l2 l1 l2 s s2 t locs (list_to_v (THE s.tstamps) y xs)
    (c.gc_kind ≠ data_to_word.None → ¬s2.safe_for_space) (evaluate (Append_code c,t))

theorem topMain (t : state α γ ffi) (c : config) (l1 l2 : Nat) (u : word_loc α)
    (nf curr w : word α) (sp : Nat) :
    top (beginMain t c l1 l2 u nf curr w sp) = top t := by
  simp only [top,beginMain,enterEq,temps,set_store,peak,capEq]

theorem initNf (nf : word α) : nf = nf + bytes_in_word * n2w 0 := by simp [n2w]

theorem enoughA
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hts : THE s2.tstamps = THE s.tstamps + xs.length)
    (hb : option_le (top t) s2.stack_max)
    (hen : encode_header c 0 2 ≠ none)
    (hx : v_to_list x = some xs) (hne : xs ≠ [])
    (hm : pairMem c s t sp x y w u)
    (hcurr : FLOOKUP t.store CurrHeap = some (Word curr))
    (hf : FLOOKUP t.store NextFree = some (Word nf))
    (hsp : sp*(dimindex α/8) < dimword α) (hfit : 3*xs.length ≤ sp)
    (he : evaluate (Append_code c,t) = checked (evaluate (AppendMainLoop_code c,
      beginMain t c l1 l2 u nf curr w sp)))
    (ht : xs.length + 1 ≤ t.clock) : successA c l1 l2 s s2 t locs y xs := by
  let ptr := initPtr c nf curr
  let tt := temps t u (Word w) ptr
  let r := beginMain t c l1 l2 u nf curr w sp
  obtain ⟨h0,_,h2,hf',_,hc',hr⟩ := tempSlots (s := s) t u (Word w) ptr
  rw [hf] at hf'
  rw [hcurr] at hc'
  obtain ⟨md,hcode⟩ := (stubsAppend hs).2.1
  have hm' := mainMem (s := s) (t := t) hm l1 l2 u nf curr w
  have hfr := memory_rel_IMP_word_list_exists _ _ _ _ _ _ _ _ _ _ _ ⟨hm',hfit,hf'⟩
  obtain ⟨m,ws,sx,hev,hlen,hmax,hsep,hmem⟩ := fits (t := r) (k := 0) hm' hne hx
    (mainRegs t c l1 l2 u nf curr w sp) (by omega) (good hs) hsp h0 h2 hf' (initNf nf)
    hcode hfr (by change xs.length ≤ t.clock - 1; omega)
  have hl : 1 < c.len_size := by
    unfold encode_header at hen
    split at hen <;> try contradiction
    rename_i he
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    exact (Nat.not_lt.mpr this) he.2.2.2
  have hm2 := memory_rel_append c t.be (THE s.tstamps) s.refs sp tt.store m t.mdomain
    y u xs ws (rest s t) nf ptr curr
    ⟨memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ (by
      intro a ha
      simp [MEM,APPEND] at ha ⊢
      grind) hmem,hsep,hl,hlen.symm,hne,hfit,good hs,(make_cons_ptr_thm c _ 0 2).symm,hc',hf'⟩
  have hm3 := memory_rel_zero_space _ _ _ _ _ _ _ _ _ hm2
  rw [← hr] at hm3
  change _ = _ + LENGTH xs at hts
  rw [← hts] at hm3
  have hlower : option_le tt.stack_max sx := option_le_trans _ r.stack_max _
    ⟨by rw [show r.stack_max = peak tt AppendMainLoop_location by simp [r,beginMain,enterEq,tt,ptr]]
        exact lowerMax _ _,wordProps.evaluate_stack_max_le _ _ _ _ hev⟩
  rw [topMain] at hmax
  unfold successA
  rw [he,hev]
  simp only [checked,bad_fun_return,if_false]
  refine Or.inr ⟨Word ptr,r.clock - (xs.length - 1),rfl,?_⟩
  exact doneRel (t := tt) (tempData hs u (Word w) ptr) hd hlower (option_le_trans _ _ _ ⟨hmax,hb⟩)
    (Or.inr ⟨_,rfl⟩) hm3

end
end Aux.M19PartE
