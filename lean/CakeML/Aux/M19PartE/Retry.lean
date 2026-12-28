import CakeML.Aux.M19PartE.AppendStart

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

variable {ls : spt (word_loc α)} {sm : Option Nat} {m : word α → word_loc α}

def baseLen (s s2 : dataSem.state γ ffi) (k : Nat) :=
  {s with locals := LN,locals_size := lookup AppendLenLoop_location s.stack_frame_sizes, stack_max := s2.stack_max,clock := k,space := 0}

def wordLen (t : state α γ ffi) (ls : spt (word_loc α)) (sm : Option Nat)
    (m : word α → word_loc α) (k : Nat) :=
  {t with locals := ls, locals_size := lookup AppendLenLoop_location t.stack_size, stack_max := sm,memory := m,clock := k}

theorem baseRel
    (hs : state_rel c l1 l2 s t none locs) (h0 : lookup 0 ls = some (Loc l1 l2))
    (hl : option_le (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size)) sm)
    (hh : option_le sm s2.stack_max)
    (hm : memory_rel c t.be (THE s.tstamps) s.refs 0 t.store m t.mdomain (rest s t)) :
    state_rel c l1 l2 (baseLen s s2 k) (wordLen t ls sm m k) none locs := by
  obtain ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ := hs
  refine ⟨a,rfl,c1,e,f,g,h1,h2,h3,h4,h5,fun _ => h0,?_,h8,h9,hl,hh,h12,?_,h14,?_⟩
  · simp [baseLen,lookup,IS_SOME]
  · simp [baseLen,wordLen,h12]
  · simp only [wordLen,baseLen,emptyLocals s,APPEND,List.nil_append]
    exact hm

theorem restorePair (hs : state_rel c l1 l2 s t none locs) (hem : s.locals = LN)
    (hm : pairMem c s t s.space x y w u) :
    state_rel c l1 l2 {s with locals := fromList [x,y]}
      (set_var 2 (Word w) (set_var 4 u t)) none locs := by
  have hmy := memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm
  have hy : state_rel c l1 l2 (dataSem.set_var 1 y s) (set_var 4 u t) none locs := by
    apply setBoth hs
    simp only [roots,hem,emptyLocals s,APPEND,List.nil_append]
    exact hmy
  have hi := memory_rel_insert c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
    y u s.locals t.locals ((x,Word w)::rest s t) 1 (by
      rw [hem,emptyLocals s]
      exact memory_rel_swap _ _ _ _ _ _ _ _ _ _ _ hm)
  have he : {s with locals := fromList [x,y]} = dataSem.set_var 0 x (dataSem.set_var 1 y s) := by
    simp [dataSem.set_var,hem,fromList,sptree.insert,EVEN]
  rw [he]
  apply setBoth hy
  apply memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ hi
  intro a ha
  simp [MEM,roots,APPEND,rest,dataSem.set_var,set_var,adjust_var] at ha ⊢
  grind

def request (sp n : Nat) := sp + 3*n

def allocData (s s2 : dataSem.state γ ffi) (x y : v) (k : Nat) :=
  {baseLen s s2 k with locals := fromList [x,y]}

def restored (t : state α γ ffi) (w : word α) (u : word_loc α) (sp n : Nat) :=
  set_var 2 (Word w) (set_var 4 u (set_var 1 (Word (n2w (2 * request sp n)))
    (set_var 1 (Word (bytes_in_word * n2w sp)) t)))

theorem allocRel
    (hs : state_rel c l1 l2 s t none locs) (h0 : lookup 0 ls = some (Loc l1 l2))
    (hl : option_le (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size)) sm)
    (hh : option_le sm s2.stack_max)
    (hm : memory_rel c t.be (THE s.tstamps) s.refs sp t.store m t.mdomain
      ((x,Word w)::(y,u)::rest s t)) :
    state_rel c l1 l2 (allocData s s2 x y k)
      (restored (wordLen t ls sm m k) w u sp n) none locs := by
  have h := memory_rel_zero_space _ _ _ _ _ _ _ _ _ hm
  have hr := baseRel (k := k) hs h0 hl hh
    (memory_rel_tl _ _ _ _ _ _ _ _ _ _ (memory_rel_tl _ _ _ _ _ _ _ _ _ _ h))
  exact restorePair (scratchRel (scratchRel hr _) _) rfl h

open data_to_word (ShiftVar AllocVar)
def names2 := fromList [(),()]
def limA (c : config) := 2^arch_width_bits c.arch_width / 8 - 1
def retryCode (c : config) : prog :=
  .Seq (AllocVar c (limA c) names2) (.Call none (some Append_location) [0,4,2] none)

theorem countBytes (hg : good_dimindex α) (ha : arch_width_bits c.arch_width = dimindex α)
    (hb : sp*(dimindex α/8) < dimword α)
    (h1 : get_var 1 t = some (Word (bytes_in_word * n2w sp))) :
    word_exp t (ShiftVar (arch_width_bits c.arch_width) .Lsr 1 (arch_shift c.arch_width-1)) =
      some (Word (n2w (2*sp))) := by
  rw [timesBytes] at h1
  have hi : 0 < arch_shift c.arch_width - 1 ∧ arch_shift c.arch_width - 1 < dimindex α ∧
      sp*(dimindex α/8)/2^(arch_shift c.arch_width-1) = 2*sp := by
    rw [← ha]
    cases c.arch_width <;> simp [arch_width_bits,arch_shift] <;> omega
  rw [ShiftVar,if_neg (by decide),if_neg (by omega),if_neg (by omega),
    rightNat _ (var h1) hi.2.1 hb,hi.2.2]

theorem countEnd
    (hg : good_dimindex α) (ha : arch_width_bits c.arch_width = dimindex α)
    (hb : sp*(dimindex α/8) < dimword α)
    (h2 : get_var 2 t = some (Word (n2w 0))) (h4 : get_var 4 t = some (Word (n2w (6*n))))
    (hf : FLOOKUP t.store NextFree = some (Word nf))
    (ht : FLOOKUP t.store TriggerGC = some (Word trig))
    (he : trig - nf = bytes_in_word * n2w sp)
    (ht0 : FLOOKUP t.store (Temp (n2w 0)) = some u)
    (ht1 : FLOOKUP t.store (Temp (n2w 1)) = some (Word w)) :
    evaluate (AppendLenLoop_code c,t) = evaluate (retryCode c,restored t w u sp n) := by
  have hs : word_exp t (.Op .Sub [.Lookup TriggerGC,.Lookup NextFree]) =
      some (Word (bytes_in_word * n2w sp)) := by
    rw [← he]
    exact minus (by rw [word_exp]; exact ht) (by rw [word_exp]; exact hf)
  let r := set_var 1 (Word (bytes_in_word * n2w sp)) t
  have g4 : get_var 4 r = some (Word (n2w (6*n))) := by simp [r,getSet,h4]
  have g1 : get_var 1 r = some (Word (bytes_in_word * n2w sp)) := by simp [r,getSet]
  have ha' := plus (var g4) (countBytes hg ha hb g1)
  have heq : (n2w (6*n) + n2w (2*sp) : word α) = n2w (2*request sp n) := by
    rw [show 2*request sp n = 6*n+2*sp by unfold request; omega]
    exact (BitVec.ofNat_add _ _).symm
  rw [heq] at ha'
  let r' := set_var 1 (Word (n2w (2*request sp n))) r
  have ht0' : word_exp r' (.Lookup (Temp 0)) = some u := by rw [word_exp]; exact ht0
  have ht1' : word_exp (set_var 4 u r') (.Lookup (Temp 1)) = some (Word w) := by rw [word_exp]; exact ht1
  rw [AppendLenLoop_code,testOne h2,if_pos (by simp [n2w])]
  simp only [list_Seq]
  erw [assignNext hs,assignNext ha',assignNext ht0',assignNext ht1']
  rfl

def lenLaw (α γ ffi : Type) [Nonempty α] [Nonempty γ] [Nonempty ffi] :=
  ∀ (refs : spt (bvlSem.ref v)) (sp k : Nat) (t : state α γ ffi) (c : config)
    (xs : List v) (l1 l2 : Nat) (w : word α) (vars : List (v × word_loc α)) (ts : Nat) (z : v),
    memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,Word w)::vars) ∧
    v_to_list z = some xs ∧ lookup 0 t.locals = some (Loc l1 l2) ∧
    lookup 2 t.locals = some (Word w) ∧ lookup 4 t.locals = some (Word (n2w (6*k))) ∧
    (∃ md, lookup AppendLenLoop_location t.code = some (3,AppendLenLoop_code c,md)) ∧
    t.locals_size = lookup AppendLenLoop_location t.stack_size ∧ good_dimindex α ∧ xs.length ≤ t.clock →
    ∃ ls sm, checked (evaluate (AppendLenLoop_code c,t)) = checked (evaluate (AppendLenLoop_code c,
      {t with locals := ls,stack_max := sm,clock := t.clock-xs.length})) ∧
      lookup 0 ls = some (Loc l1 l2) ∧ lookup 2 ls = some (Word (n2w 0)) ∧
      lookup 4 ls = some (Word (n2w (6*(k+xs.length)))) ∧ option_le t.stack_max sm ∧
      option_le sm (peak t AppendLenLoop_location)

def dropLaw := ∀ (k : Nat) (z : v) (l : List v),
    v_to_list z = some l ∧ k < l.length → v_to_list (THE (block_drop k z)) = some (DROP k l)

def retryA (c : config) (l1 l2 : Nat) (s s2 : dataSem.state γ ffi)
    (t : state α γ ffi) (locs : List (Nat × Nat)) (x y : v) (xs : List v) :=
  ∃ r k i, state_rel c l1 l2 (allocData s s2 x y k) r none locs ∧
    get_var 1 r = some (Word (n2w (2*i))) ∧ 3*xs.length ≤ i ∧ i+1 ≤ 3*(xs.length+1) ∧
    2*i < dimword α ∧ xs.length+2 ≤ k ∧
    evaluate (Append_code c,t) = checked (evaluate (retryCode c,r))

theorem boundA (hs : state_rel c l1 l2 s t none locs)
    (hm : pairMem c s t sp x y w u) (hx : v_to_list x = some xs) :
    12*(xs.length+1) < dimword α := by
  have h := memory_rel_list_limit _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hx,good hs⟩
  unfold LENGTH at h
  rcases good hs with hg|hg <;> rw [hg] at h <;> omega

theorem shortA
    (hs : state_rel c l1 l2 s t none locs)
    (hb : option_le (top t) s2.stack_max)
    (hx : v_to_list x = some xs) (hne : xs ≠ [])
    (hm : pairMem c s t sp x y w u)
    (hf : FLOOKUP t.store NextFree = some (Word nf))
    (htg : FLOOKUP t.store TriggerGC = some (Word trig))
    (hd : trig - nf = bytes_in_word * n2w sp)
    (hsp : sp*(dimindex α/8) < dimword α) (hfit : sp < 3*xs.length)
    (he : evaluate (Append_code c,t) = checked (evaluate (AppendMainLoop_code c,
      beginMain t c l1 l2 u nf curr w sp)))
    (ht : 2*xs.length + 4 ≤ t.clock)
    (hlen : lenLaw α γ ffi) (hdrop : dropLaw) :
    retryA c l1 l2 s s2 t locs x y xs := by
  let ptr := initPtr c nf curr
  let tt := temps t u (Word w) ptr
  let r := beginMain t c l1 l2 u nf curr w sp
  obtain ⟨h0,h1,_,hf',htg',_,hr⟩ := tempSlots (s := s) t u (Word w) ptr
  rw [hf] at hf'
  rw [htg] at htg'
  obtain ⟨_,⟨md,hc⟩,⟨md',hc'⟩⟩ := stubsAppend hs
  have hm' := mainMem (s := s) (t := t) hm l1 l2 u nf curr w
  have hm'' := memory_rel_rearrange ((x,Word w)::(x,Word w)::(y,u)::rest s t) _ _ _ _ _ _ _ _ _
    (by simp [MEM]) hm'
  obtain ⟨m,ww,sx,hev,bl,br,hmem⟩ := runsOut (t := r) (k := 0) hm'' hne hx
    (mainRegs t c l1 l2 u nf curr w sp) (by omega) (good hs) hsp hf' (initNf nf)
    hc hc' (by change xs.length ≤ t.clock - 1; omega)
  rw [topMain] at br
  let l := fromList2 [Loc l1 l2,Word ww,Word (n2w 0)]
  let a := wordLen tt l sx m (t.clock-1-(sp/3+1))
  have hl : (DROP (sp/3) xs).length = xs.length - sp/3 := by simp [DROP]
  have hclock : (DROP (sp/3) xs).length ≤ a.clock := by
    change _ ≤ t.clock-1-(sp/3+1)
    omega
  have g : lookup 0 l = some (Loc l1 l2) ∧ lookup 2 l = some (Word ww) ∧
      lookup 4 l = some (Word (n2w (6*0))) := by simp [l,fromList2,FOLDL,Aux.lookup_insert]
  obtain ⟨ls,sm,he',g0,g2,g4,hlo,hhi⟩ := hlen s.refs sp 0 a c (DROP (sp/3) xs) l1 l2 ww
    ((x,Word w)::(y,u)::rest s t) (THE s.tstamps) (THE (block_drop (sp/3) x))
    ⟨hmem,hdrop _ _ _ ⟨hx,by omega⟩,g.1,g.2.1,g.2.2,⟨md',hc'⟩,rfl,good hs,hclock⟩
  let k := a.clock - (DROP (sp/3) xs).length
  let b := wordLen tt ls sm m k
  let n := (DROP (sp/3) xs).length
  let out := restored b w u sp n
  rw [Nat.zero_add] at g4
  have hev' := countEnd (t := b) (n := n) (good hs) (widths (memRoot hs)).2 hsp g2 g4 hf' htg' hd h0 h1
  have hlow : option_le (OPTION_MAP2 HAdd.hAdd (stack_size tt.stack)
      (lookup AppendLenLoop_location tt.stack_size)) sm := option_le_trans _ sx _ ⟨bl,hlo⟩
  have hhigh : option_le sm s2.stack_max := by
    apply option_le_trans _ (peak a AppendLenLoop_location) _ ⟨hhi,?_⟩
    apply (backendProps.option_le_max _ _ _).mpr
    have hle := option_le_trans _ _ _ ⟨br,hb⟩
    exact ⟨hle,option_le_trans _ _ _ ⟨bl,hle⟩⟩
  have hm2 := memory_rel_tl _ _ _ _ _ _ _ _ _ _ hmem
  rw [← hr] at hm2
  have hbd := boundA hs hm hx
  refine ⟨out,k,request sp n,allocRel (tempData hs u (Word w) ptr) g0 hlow hhigh hm2,
    by simp [out,restored,getSet],?_,?_,?_,?_,?_⟩
  · unfold request n; omega
  · unfold request n; omega
  · unfold request n; omega
  · change xs.length + 2 ≤ t.clock-1-(sp/3+1) - (DROP (sp/3) xs).length
    omega
  · rw [he,hev,checked_twice]
    change checked (evaluate (AppendLenLoop_code c,a)) = _
    rw [he']
    change checked (evaluate (AppendLenLoop_code c,b)) = _
    rw [hev']

def room (s s2 : dataSem.state γ ffi) :=
  option_le s.stack_max s2.stack_max ∧
  option_le (OPTION_MAP2 HAdd.hAdd (size_of_stack s.stack) (lookup Append_location s.stack_frame_sizes))
    s2.stack_max ∧
  option_le (OPTION_MAP2 HAdd.hAdd (OPTION_MAP2 MAX (lookup AppendMainLoop_location s.stack_frame_sizes)
    (lookup AppendLenLoop_location s.stack_frame_sizes)) (size_of_stack s.stack)) s2.stack_max

theorem roomTop (hs : state_rel c l1 l2 s t none locs) (h : room s s2) :
    option_le (top t) s2.stack_max := by
  unfold top cap
  rw [(sizes hs).1,(sizes hs).2.2.1]
  exact (backendProps.option_le_max _ _ _).mpr
    ⟨option_le_trans _ _ _ ⟨(sizes hs).2.1,h.1⟩,h.2.2⟩

theorem emptyA
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hts : THE s2.tstamps = THE s.tstamps) (hb : room s s2)
    (hen : encode_header c 0 2 ≠ none)
    (h2 : get_var 2 t = some u) (h4 : get_var 4 t = some (Word w))
    (hm : pairMem c s t s.space x y w u) (hbit : w &&& n2w 1 = n2w 0) :
    successA c l1 l2 s s2 t locs y [] := by
  have h0 : get_var 0 t = some (Loc l1 l2) := hs.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  obtain ⟨n,he⟩ := Option.ne_none_iff_exists'.mp hen
  unfold successA
  rw [Append_code,he]
  simp only [testOne h4,if_pos hbit,list_to_v]
  rw [ret1 h0 h2]
  have hm' := memory_rel_zero_space _ _ _ _ _ _ _ _ _ (memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm)
  rw [← hts] at hm'
  exact Or.inr ⟨u,t.clock,rfl,doneRel hs hd (option_le_refl _)
    (option_le_trans _ _ _ ⟨(sizes hs).2.1,hb.1⟩) (Or.inl rfl) hm'⟩

theorem dispatch
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hts : THE s2.tstamps = THE s.tstamps + xs.length)
    (hb : room s s2) (hen : encode_header c 0 2 ≠ none)
    (hv : dataSem.get_vars [0,1] s.locals = some [y,x]) (hx : v_to_list x = some xs)
    (ht : 3*xs.length ≤ s.space ∧ xs.length+1 ≤ t.clock ∨
      t.clock = MustTerminate_limit α - 1)
    (hlen : lenLaw α γ ffi) (hdrop : dropLaw) :
    successA c l1 l2 s s2 t locs y xs ∨
      (3*xs.length > s.space ∧ retryA c l1 l2 s s2 t locs x y xs) := by
  obtain ⟨w,u,h2,h4,hbit,hm⟩ := inputA hs hv hx
  by_cases hne : xs = []
  · subst xs
    exact Or.inl (emptyA hs hd hts hb hen h2 h4 hm (hbit.mpr rfl))
  have ht' : 3*xs.length ≤ s.space ∧ xs.length+1 ≤ t.clock ∨ 2*xs.length+4 ≤ t.clock := by
    rcases ht with ht|ht
    · exact Or.inl ht
    right
    have hb' := boundA hs hm hx
    rw [ht,MustTerminate_limit]
    omega
  obtain ⟨curr,hcurr⟩ := currA hs
  obtain ⟨nf,trig,sp,hf,hg,he,hlo,hm',hhi⟩ := memory_rel_space_max _ _ _ _ _ _ _ _ _ hm
  have hsp : sp*(dimindex α/8) < dimword α := by rw [Nat.mul_comm]; exact hhi (good hs)
  have hev := enterMain hs hen h2 h4 (fun h => hne (hbit.mp h)) hcurr hf hg he (by omega)
  have hm2 : pairMem c s t sp x y w u := hm'
  by_cases hfit : 3*xs.length ≤ sp
  · exact Or.inl (enoughA hs hd hts (roomTop hs hb) hen hx hne hm2 hcurr hf hsp hfit hev (by omega))
  exact Or.inr ⟨by omega,shortA hs (roomTop hs hb) hx hne hm2 hf hg he hsp (by omega) hev
    (by omega) hlen hdrop⟩

theorem cutPair (x y : v) : dataSem.cut_env names2 (fromList [x,y]) = some (fromList [x,y]) := by
  have hsub : SUBSET (sptree.domain names2) (sptree.domain (fromList [x,y])) := by
    intro i hi
    change IN i (sptree.domain names2) at hi
    change IN i (sptree.domain (fromList [x,y]))
    rw [← IS_SOME_lookup_domain] at hi ⊢
    by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;>
      simp [names2,fromList,Aux.lookup_insert,h1,h0,IS_SOME,lookup] at hi ⊢
  rw [dataSem.cut_env,if_pos hsub]
  simp [fromList,names2,sptree.insert,inter,sptree.mk_wf,sptree.mk_BN,sptree.mk_BS,EVEN]

theorem costA (s s2 : dataSem.state γ ffi) (env : spt v) (x y : v) (k : Nat) :
    size_of_heap (cut_locals names2 (allocData (source s env [y,x] Append_location) s2 x y k)) =
      size_of_heap_args [x,y] {s with locals := env} := by
  let a := allocData (source s env [y,x] Append_location) s2 x y k
  have h : dataSem.cut_env names2 a.locals = some (fromList [x,y]) := cutPair x y
  have he : sptree.toList (fromList [x,y]) = [x,y] := by
    simp [sptree.toList,sptree.toListA,fromList,sptree.insert,EVEN]
  have hvs : dataSem.stack_to_vs (cut_locals names2 a) =
      APPEND [x,y] (dataSem.stack_to_vs {s with locals := env}) := by
    rw [cut_locals,h]
    simp [dataSem.stack_to_vs,he,a,allocData,baseLen,sourceStack,APPEND,MAP,FLAT,dataSem.extract_stack,
      source,dataSem.push_env,dataSem.dec_clock,dataSem.call_env]
  change size_of_heap (cut_locals names2 a) = _
  rw [size_of_heap,hvs,cut_locals,h,size_of_heap_args]
  dsimp only
  simp only [a,allocData,baseLen,source,if_false,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]

def reenter (s s2 : dataSem.state γ ffi) (x y : v) (k i : Nat) :=
  dataSem.call_env [y,x] (lookup Append_location s.stack_frame_sizes)
    (dataSem.dec_clock {allocData s s2 x y k with space := i+1})

theorem retryRoom (h : room s s2) :
    room (reenter s s2 x y k i) s2 := by
  refine ⟨?_,h.2⟩
  exact (backendProps.option_le_max _ _ _).mpr ⟨option_le_refl _,h.2.1⟩

theorem checkedOut {r : state α γ ffi} {res : Option (result α) × state α γ ffi}
    {fail : Prop} (hf : r.ffi = t.ffi) (hstack : s1.stack = s.stack)
    (h : outcome c l1 l2 l1 l2 s1 s2 r locs z fail res) :
    outcome c l1 l2 l1 l2 s s2 t locs z fail (checked res) := by
  obtain ⟨a,b⟩ := res
  unfold outcome at h ⊢
  dsimp only at h
  rcases h with ⟨rfl,he,hm,hfail⟩ | ⟨v,k,rfl,hr⟩
  · simp only [checked,bad_fun_return,if_false]
    exact Or.inl ⟨trivial,he.trans hf,hm,hfail⟩
  · simp only [checked,bad_fun_return,if_false]
    rw [back,hstack] at hr
    exact Or.inr ⟨v,k,rfl,hr⟩

theorem retrySuccess {r : state α γ ffi}
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hts : THE s2.tstamps = THE s.tstamps + xs.length)
    (hb : room s s2) (hen : encode_header c 0 2 ≠ none)
    (hx : v_to_list x = some xs)
    (hlen : lenLaw α γ ffi) (hdrop : dropLaw)
    (hr : state_rel c l1 l2 {allocData s s2 x y k with space := i+1} r none locs)
    (hsize : 3*xs.length ≤ i) (ht : xs.length+2 ≤ k)
    (hev : evaluate (Append_code c,t) = checked
      (evaluate (.Call none (some Append_location) [0,4,2] none,r))) :
    successA c l1 l2 s s2 t locs y xs := by
  let a := {allocData s s2 x y k with space := i+1}
  have hv : dataSem.get_vars [1,0] a.locals = some [y,x] := by
    simp [a,allocData,dataCons,dataSem.get_var,fromList,Aux.lookup_insert,dataSem.get_vars.eq_1]
  obtain ⟨u,h4⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hr (dataCons.mp hv).1
  obtain ⟨v2,h2⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hr (dataCons.mp (dataCons.mp hv).2).1
  have hw : get_vars (MAP adjust_var [1,0]) r = some [u,v2] := by simp [get_vars,MAP,h4,h2]
  have h0 : get_var 0 r = some (Loc l1 l2) := hr.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have hargs : get_vars [0,4,2] r = some [Loc l1 l2,u,v2] := by
    change get_var 4 r = _ at h4
    change get_var 2 r = _ at h2
    simp [get_vars,h4,h2,h0]
  have hc : r.clock = k := hr.2.1
  obtain ⟨md,hcode⟩ := (stubsAppend hr).1
  rw [tailCall hargs hcode (by omega),checked_twice] at hev
  let b := enter Append_location [Loc l1 l2,u,v2] r
  let sc := reenter s s2 x y k i
  have hrel : state_rel c l1 l2 sc b none locs := by
    unfold b enter
    rw [(sizes hr).2.2.1]
    exact state_rel_call_env _ _ _ _ _ _ _ _ _ _ _ _ ⟨hv,hw,hr⟩
  have hv' : dataSem.get_vars [0,1] sc.locals = some [y,x] := by
    simp [sc,reenter,dataSem.call_env,dataCons,dataSem.get_var,fromList,Aux.lookup_insert,dataSem.get_vars.eq_1]
  have ht' : xs.length+1 ≤ b.clock := by change xs.length+1 ≤ r.clock-1; omega
  have hs' : 3*xs.length ≤ sc.space := by change 3*xs.length ≤ i+1; omega
  rcases dispatch hrel (s2 := s2) hd hts (retryRoom hb) hen hv' hx (Or.inl ⟨hs',ht'⟩) hlen hdrop with
    h | ⟨hf,_⟩
  · unfold successA
    rw [hev]
    exact checkedOut (s1 := sc) (r := b) (hr.1.trans hs.1.symm) rfl h
  · omega

def safeCost (s s2 : dataSem.state γ ffi) (x y : v) (n : Nat) :=
  s2.safe_for_space → 3*(n+1) < 2^dataSem.arch_size s.limits / 8 ∧
    no_thunks_in_refs s.refs ∧ ∀ k, size_of_heap (cut_locals names2 (allocData s s2 x y k)) +
      (n+1)*3 ≤ s.limits.heap_limit

theorem retryRun
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hts : THE s2.tstamps = THE s.tstamps + xs.length)
    (hb : room s s2) (hen : encode_header c 0 2 ≠ none)
    (hx : v_to_list x = some xs)
    (hlen : lenLaw α γ ffi) (hdrop : dropLaw)
    (hsafe : safeCost s s2 x y xs.length)
    (h : retryA c l1 l2 s s2 t locs x y xs) :
    successA c l1 l2 s s2 t locs y xs := by
  obtain ⟨r,k,i,hr,h1,hl,hu,hi,ht,hev⟩ := h
  have ha := (widths (memRoot hs)).2
  have hlim : limA c < dimword α / 8 := by
    rw [limA,ha,dimword]
    rcases good hs with hg|hg <;> rw [hg] <;> decide
  obtain ⟨q,b,he⟩ : ∃ q b, evaluate (AllocVar c (limA c) names2,r) = (q,b) := ⟨_,_,rfl⟩
  obtain ⟨hf,hok⟩ := AllocVar_thm _ _ _ _ r _ _ _ _ _ _ _ ⟨hr,cutPair x y,h1,he,hlim⟩
  have hn : w2n (n2w (2*i) : word α) / 2 = i := by
    unfold dimword at hi
    rw [w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
    omega
  rw [hn] at hf hok
  rw [retryCode,seq,he] at hev
  by_cases hq : q = some NotEnoughSpace
  · obtain ⟨hffi,hmax,hheap⟩ := hf hq
    subst q
    simp only [reduceCtorEq,if_false,checked,bad_fun_return] at hev
    unfold successA
    rw [hev]
    refine Or.inl ⟨rfl,hffi.trans hs.1.symm,hmax,?_⟩
    intro hgc safe
    obtain ⟨hsize,hnt,hcost⟩ := hsafe safe
    rw [(arch hs).2.2] at hsize
    have hi' : i < limA c := by rw [limA,ha]; omega
    have hh := hheap ⟨hgc,hi',hnt⟩
    change s.limits.heap_limit < _ at hh
    specialize hcost k
    omega
  · obtain ⟨_,hrel,_,_,_,_,_,rfl⟩ := hok hq
    rw [if_pos rfl] at hev
    exact retrySuccess hs hd hts hb hen hx hlen hdrop hrel hl ht hev

def outputA (s : dataSem.state γ ffi) (env : spt v) (x y : v) (xs : List v) :=
  dataSem.check_lim {prepA {s with locals := env} [x,y] with
    tstamps := some (THE s.tstamps + xs.length)} 2

theorem maxA (a b d l p m : Option Nat) :
    let out := OPTION_MAP2 MAX m
      (OPTION_MAP2 HAdd.hAdd (OPTION_MAP2 MAX a (OPTION_MAP2 MAX b d)) (OPTION_MAP2 HAdd.hAdd p l))
    let st := OPTION_MAP2 HAdd.hAdd l p
    option_le (OPTION_MAP2 MAX (OPTION_MAP2 MAX m st) (OPTION_MAP2 HAdd.hAdd st a)) out ∧
    option_le (OPTION_MAP2 HAdd.hAdd st a) out ∧
    option_le (OPTION_MAP2 HAdd.hAdd (OPTION_MAP2 MAX d b) st) out := by
  cases a <;> cases b <;> cases d <;> cases l <;> cases p <;> cases m <;>
    simp [option_le,OPTION_MAP2,← maxEq] <;> omega

theorem sourceRoom (s : dataSem.state γ ffi) (env : spt v) (x y : v) (xs : List v) :
    room (source s env [y,x] Append_location) (outputA s env x y xs) := by
  have he : (source s env [y,x] Append_location).stack_frame_sizes = s.stack_frame_sizes := by
    simp [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  unfold room
  rw [sourceMax,sourceStack,he,(dataProps.size_of_stack_eq _ _ _ LN 0).1]
  exact maxA (lookup Append_location s.stack_frame_sizes) (lookup AppendLenLoop_location s.stack_frame_sizes)
    (lookup AppendMainLoop_location s.stack_frame_sizes) s.locals_size (size_of_stack s.stack) s.stack_max

theorem sourceSaved (s : dataSem.state γ ffi) (env : spt v) (x y : v) (xs : List v) :
    saved (source s env [y,x] Append_location) (outputA s env x y xs) := by
  simp only [saved,source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock,if_false]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [outputA,dataSem.check_lim,IS_SOME]⟩

theorem sourceSafe {ys : List v} (hx : v_to_list x = some xs) (hy : v_to_list y = some ys) :
    safeCost (source s env [y,x] Append_location) (outputA s env x y xs) x y xs.length := by
  intro h
  obtain ⟨⟨_,hb⟩,hnt,hcost⟩ := safeA (s := {s with locals := env}) hx hy h.2
  refine ⟨?_,?_,fun k => ?_⟩
  · simpa [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock] using hb
  · simpa [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock] using hnt
  · rw [costA]
    simpa [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock] using hcost

theorem appendCall {a b : Nat} {ys : List v}
    (hs : state_rel c l1 l2 s t none locs)
    (ht : t.clock = MustTerminate_limit α)
    (he : dataSem.cut_env ns s.locals = some env)
    (ha : dataSem.get_var a s.locals = some x) (hb : dataSem.get_var b s.locals = some y)
    (hx : v_to_list x = some xs) (hy : v_to_list y = some ys)
    (hen : encode_header c 0 2 ≠ none) (hlen : lenLaw α γ ffi) (hdrop : dropLaw) :
    valid c l1 l2 d (outputA s env x y xs) t locs (list_to_v (THE s.tstamps) y xs)
      (evaluate (call Append_location q l d ns [adjust_var b,adjust_var a],t)) := by
  obtain ⟨y1,y2,hcut⟩ := envCut hs he
  obtain ⟨wx,hwa⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hs ha
  obtain ⟨wy,hwb⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hs hb
  have hv : dataSem.get_vars [b,a] s.locals = some [y,x] :=
    dataCons.mpr ⟨hb,dataCons.mpr ⟨ha,rfl⟩⟩
  have hw : get_vars [adjust_var b,adjust_var a] t = some [wy,wx] := by simp [get_vars,hwb,hwa]
  let sc := source s env [y,x] Append_location
  let tc := callee t y1 y2 Append_location q l [wy,wx]
  let sx := outputA s env x y xs
  have hr : state_rel c q l sc tc none ((l1,l2)::locs) := enterCall hs hv hw he hcut
  have hargs : dataSem.get_vars [0,1] sc.locals = some [y,x] := by
    simp [dataCons,sc,source,dataSem.call_env,dataSem.get_var,fromList,Aux.lookup_insert,dataSem.get_vars.eq_1]
  have hts : sc.tstamps = s.tstamps := by
    simp [sc,source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  have hts' : THE sx.tstamps = THE sc.tstamps + xs.length := by rw [hts]; rfl
  have hclock : tc.clock = MustTerminate_limit α - 1 := by change t.clock-1 = _; rw [ht]
  have hd : saved sc sx := sourceSaved _ _ _ _ _
  have hroom : room sc sx := sourceRoom _ _ _ _ _
  have hout : successA c q l sc sx tc ((l1,l2)::locs) y xs := by
    rcases dispatch hr hd hts' hroom hen hargs hx (Or.inr hclock) hlen hdrop with h | ⟨_,h⟩
    · exact h
    exact retryRun hr hd hts' hroom hen hx hlen hdrop (sourceSafe hx hy) h
  unfold successA at hout
  rw [hts] at hout
  obtain ⟨md,hc⟩ := (stubsAppend hs).1
  have hpos := data_to_word_assign_commonProof.TWO_LESS_MustTerminate_limit (α := α)
  apply callDone hw hc (by omega) hcut hr hout (option_le_refl _) (fun h => h)
  intro k
  refine ⟨sx.safe_for_space,sx.peak_heap_length,?_⟩
  have hstack : sc.stack = dataSem.stack.Env s.locals_size env :: s.stack := sourceStack _ _ _ _
  rw [back,dataSem.pop_env]
  simp only [hstack]
  rfl

theorem assignAppend (hs : state_rel c l1 l2 s t none locs)
    (he : dataSem.cut_env ns s.locals = some env)
    (hg : dataSem.get_vars args s.locals = some vals) (ht : 1 < t.termdep)
    (ha : do_app (BlockOp ListAppend) vals {s with locals := env} = Rval (z,s2))
    (hlen : lenLaw α γ ffi) (hdrop : dropLaw) (q l d : Nat) :
    assigned c l1 l2 d s2 t locs z
      (data_to_word.assign c q l d (BlockOp ListAppend) args (some ns)).1 := by
  obtain ⟨x,y,xs,ys,rfl,hx,hy,rfl,rfl⟩ := resultA ha hs.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a,b,rfl,ha',hb'⟩ := getPair hg
  change assigned _ _ _ _ (outputA s env x y xs) _ _ _
    (data_to_word.assign_ListAppend c q l d (some ns) a b).1
  rw [data_to_word.assign_ListAppend]
  cases hen : encode_header c 0 2 with
  | none =>
    apply giveUp hs (dataProps.do_app_stack_max _ _ {s with locals := env} _ _ ha)
    intro h
    have hsafe := (safeA (s := {s with locals := env}) hx hy h.2).1.1
    rw [encA hs hsafe] at hen
    contradiction
  | some header =>
    apply finalLimit (s2 := outputA s env x y xs) ht hs.2.1.symm
    exact appendCall (s := {s with clock := MustTerminate_limit α}) (q := q) (l := l) (d := d) (startLimit hs) rfl he ha' hb' hx hy
      (by simp [hen]) hlen hdrop

end
end Aux.M19PartE
