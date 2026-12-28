import CakeML.Aux.M19PartE.From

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
open stackLang (Globals NextFree HeapLength CurrHeap)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {s s1 s2 : dataSem.state γ ffi} {l1 l2 r1 r2 tag n : Nat}
  {locs : List (Nat × Nat)} {vals xs : List v} {z lv : v} {w : word α}

variable {k hd : Nat} {a : word_loc α}

variable {i d q l : Nat} {p : prog} {args : List Nat} {ns : spt Unit}
  {ws : List (word_loc α)} {env : spt v} {y1 y2 : spt (word_loc α)} {md : backend_common.metadata}

def valid (c : config) (l1 l2 d : Nat) (s2 : dataSem.state γ ffi) (t : state α γ ffi)
    (locs : List (Nat × Nat)) (z : v) (res : Option (result α) × state α γ ffi) :=
    (res.1 = some NotEnoughSpace ∧ res.2.ffi = t.ffi ∧ option_le res.2.stack_max s2.stack_max ∧
      (c.gc_kind ≠ data_to_word.None → ¬s2.safe_for_space)) ∨
    (res.1 = none ∧ state_rel c l1 l2 (dataSem.set_var d z {s2 with clock := res.2.clock}) res.2 none locs)

def withLimit (t : state α γ ffi) := {t with clock := MustTerminate_limit α,termdep := t.termdep-1}

theorem startLimit (h : state_rel c l1 l2 s t none locs) :
    state_rel c l1 l2 {s with clock := MustTerminate_limit α} (withLimit t) none locs := by
  exact state_rel_with_clock _ _ _ _ _ _ _ _ h

theorem finalLimit (ht : 1 < t.termdep) (hclock : s2.clock = t.clock)
    (h : valid c l1 l2 d s2 (withLimit t) locs z (evaluate (p,withLimit t))) :
    ∃ q r, evaluate (.MustTerminate p,t) = (q,r) ∧
      (q = some NotEnoughSpace → r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
        (c.gc_kind ≠ data_to_word.None → ¬s2.safe_for_space)) ∧
      (q ≠ some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var d z s2) r none locs ∧ q = none) := by
  rw [evaluate,if_neg (by omega)]
  change ∃ q r, (let (res,u) := evaluate (p,withLimit t)
                 if res = some .TimeOut then (some .Error,t)
                 else (res,{u with clock := t.clock,termdep := t.termdep})) = (q,r) ∧ _
  generalize evaluate (p,withLimit t) = pair at h ⊢
  obtain ⟨o,r⟩ := pair
  unfold valid at h
  dsimp only at h
  rcases h with ⟨rfl,hffi,hmax,hfail⟩|⟨rfl,hs⟩
  · exact ⟨some NotEnoughSpace,{r with clock := t.clock,termdep := t.termdep},by simp,fun _ => ⟨hffi,hmax,hfail⟩,by simp⟩
  · refine ⟨none,{r with clock := t.clock,termdep := t.termdep},by simp,by simp,fun _ => ⟨?_,rfl⟩⟩
    rw [← hclock]
    exact state_rel_with_clock _ _ _ _ _ _ _ s2.clock hs

def call (i q l d : Nat) (ns : spt Unit) (args : List Nat) : prog :=
  .Call (some ([adjust_var d],adjust_sets ns,.Skip,q,l)) (some i) args none

def callee (t : state α γ ffi) (y1 y2 : spt (word_loc α)) (i q l : Nat) (ws : List (word_loc α)) :=
  call_env (Loc q l::ws) (lookup i t.stack_size) (push_env (y1,y2) none (dec_clock t))

theorem callEval
    (hv : get_vars args t = some ws)
    (hc : lookup i t.code = some ((Loc q l::ws).length,p,md))
    (ht : t.clock ≠ 0)
    (hy : cut_envs (adjust_sets ns) t.locals = some (y1,y2)) :
    evaluate (call i q l d ns args,t) =
      match evaluate (p,callee t y1 y2 i q l ws) with
      | (some (.Result v ys),s2) =>
        if v ≠ Loc q l ∨ ys.length ≠ 1 then (some Error,s2) else
        match pop_env s2 with
        | none => (some Error,s2)
        | some s1 =>
          if sptree.domain s1.locals = UNION (sptree.domain y1) (sptree.domain y2) then
            evaluate (.Skip,set_vars [adjust_var d] ys s1)
          else (some Error,s1)
      | (some (.Exception v w),s2) => (some (.Exception v w),s2)
      | (none,s1) | (some (.Break _),s1) | (some (.Continue _),s1) => (some Error,s1)
      | r => r := by
  rw [call,evaluate]
  have hd := domain_adjust_sets ns
  simp only [hv,bad_dest_args,reduceCtorEq,false_and,if_false,add_ret_loc,find_code,hc,if_true,
    hd,ALL_DISTINCT, List.not_mem_nil,true_and,not_false_eq_true,not_true_eq_false,or_self,hy,ht,fix_clock_evaluate,callee]
  split
  all_goals try (rename_i hb; rw [fix_clock_evaluate] at hb; simp only [hb,List.length_cons,List.length_nil])
  · split <;> try rfl
    split <;> rename_i hp <;> simp [hp]
  all_goals
    simp_all only [fix_clock_evaluate]
    split <;> grind

theorem callDone {sc sx : dataSem.state γ ffi} {failure : Prop}
    (hv : get_vars args t = some ws)
    (hc : lookup i t.code = some ((Loc q l::ws).length,p,md))
    (ht : t.clock ≠ 0) (hy : cut_envs (adjust_sets ns) t.locals = some (y1,y2))
    (hs : state_rel c q l sc (callee t y1 y2 i q l ws) none ((l1,l2)::locs))
    (hout : outcome c q l q l sc sx (callee t y1 y2 i q l ws) ((l1,l2)::locs) z failure
      (evaluate (p,callee t y1 y2 i q l ws)))
    (hmax : option_le sx.stack_max s2.stack_max)
    (hfail : failure → c.gc_kind ≠ data_to_word.None → ¬s2.safe_for_space)
    (hpop : ∀ k, ∃ safe pk, dataSem.pop_env (back sc sx k) =
      some {s2 with clock := k,safe_for_space := safe,peak_heap_length := pk}) :
    valid c l1 l2 d s2 t locs z (evaluate (call i q l d ns args,t)) := by
  rw [callEval hv hc ht hy]
  generalize he : evaluate (p,callee t y1 y2 i q l ws) = pair at hout ⊢
  obtain ⟨o,r⟩ := pair
  unfold outcome at hout
  dsimp only at hout
  rcases hout with ⟨rfl,hffi,hm,hf⟩|⟨w,k,rfl,hrel⟩
  · exact Or.inl ⟨rfl,hffi,option_le_trans _ _ _ ⟨hm,hmax⟩,hfail hf⟩
  obtain ⟨safe,pk,hp⟩ := hpop k
  obtain ⟨t2,l8,l9,ll,hpo,hll,hr⟩ := state_rel_pop_env_set_var_IMP _ _ _ _ _ _ _ _ _ d ⟨hrel,hp⟩
  cases hll
  have h0 := state_rel_push_env_loc _ _ _ _ _ _ _ _ _ _ _ _ _ hs
  have hdom := (evaluate_IMP_domain_union p (t.clock-1) t.termdep (Loc q l::ws)
    (lookup i t.stack_size) y1 y2 t _ _ r t2 _ _ ns ⟨he,hpo,h0,hy⟩).1
  simp only [List.length_cons,List.length_nil,ne_eq,not_true_eq_false,or_self,if_false,hpo,hdom,
    if_true,set_vars_sing,skipEval]
  refine Or.inr ⟨rfl,?_⟩
  have hr' := state_rel_with_clock _ _ _ _ _ _ _ t2.clock hr
  exact hr'

theorem getPair {v1 v2 : v}
    (h : dataSem.get_vars args s.locals = some [v1,v2]) :
    ∃ a b, args = [a,b] ∧ dataSem.get_var a s.locals = some v1 ∧ dataSem.get_var b s.locals = some v2 := by
  cases args with
  | nil => simp [dataSem.get_vars] at h
  | cons a xs =>
    obtain ⟨ha,hb⟩ := dataCons.mp h
    obtain ⟨b,rfl,hb'⟩ := getSing hb
    exact ⟨a,b,rfl,ha,hb'⟩

theorem envCut (hs : state_rel c l1 l2 s t none locs) (he : dataSem.cut_env ns s.locals = some env) :
    ∃ y1 y2, cut_envs (adjust_sets ns) t.locals = some (y1,y2) := by
  obtain ⟨y,h⟩ := cut_env_IMP_cut_env _ _ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨a,b,h,_⟩ := cut_env_IMP_cut_envs _ _ _ h
  exact ⟨a,b,h⟩

def source (s : dataSem.state γ ffi) (env : spt v) (args : List v) (i : Nat) :=
  dataSem.call_env args (lookup i s.stack_frame_sizes) (dataSem.push_env env False (dataSem.dec_clock s))

theorem enterCall
    (hs : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_vars args s.locals = some vals)
    (hv : get_vars (MAP adjust_var args) t = some ws)
    (he : dataSem.cut_env ns s.locals = some env)
    (hy : cut_envs (adjust_sets ns) t.locals = some (y1,y2)) :
    state_rel c q l (source s env vals i) (callee t y1 y2 i q l ws) none ((l1,l2)::locs) := by
  unfold source callee
  rw [(sizes hs).2.2.1]
  exact state_rel_call_env_push_env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ none ⟨hs,hg,hv,he,hy⟩

def poppedSource (s : dataSem.state γ ffi) (env : spt v) (sc : dataSem.state γ ffi) :=
  {s with locals := env,clock := sc.clock,stack_max := sc.stack_max,safe_for_space := sc.safe_for_space}

theorem sourceStack (s : dataSem.state γ ffi) (env : spt v) (args : List v) (i : Nat) :
    (source s env args i).stack = dataSem.stack.Env s.locals_size env :: s.stack := by
  simp [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]

theorem popSource (s : dataSem.state γ ffi) (env : spt v) (args : List v) (i : Nat) :
    dataSem.pop_env (source s env args i) = some (poppedSource s env (source s env args i)) := by
  rw [dataSem.pop_env, sourceStack]
  simp [poppedSource,source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]

theorem sourceMax (s : dataSem.state γ ffi) (env : spt v) (args : List v) (i : Nat) :
    (source s env args i).stack_max = OPTION_MAP2 MAX
      (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd s.locals_size (size_of_stack s.stack)))
      (OPTION_MAP2 HAdd.hAdd (OPTION_MAP2 HAdd.hAdd s.locals_size (size_of_stack s.stack))
        (lookup i s.stack_frame_sizes)) :=
  data_to_word_assign_commonProof.call_env_push_env_dec_clock_stack_max _ _ _ _

theorem getArgs3 (s : dataSem.state γ ffi) (env : spt v) (x y z : v) (i : Nat) :
    dataSem.get_vars [0,1,2] (source s env [x,y,z] i).locals = some [x,y,z] := by
  simp [dataCons,source,dataSem.call_env,dataSem.get_var,fromList,Aux.lookup_insert,dataSem.get_vars.eq_1]

theorem smallCost (s : dataSem.state γ ffi) (env : spt v) (x y : v) (i : Nat)
    (h : small_num s.limits.arch_64_bit (int_of_num n)) :
    let sc := source s env [x,y,num n] i
    size_of_heap (cut_locals names3 sc) ≤ size_of_heap_args [x,y] (poppedSource s env sc) := by
  let sc := source s env [x,y,num n] i
  have hv : dataSem.get_vars [0,1,2] sc.locals = some [x,y,num n] := getArgs3 s env _ _ _ i
  obtain ⟨r,hr,_⟩ := cutThree hv
  have he : r = sptree.mk_wf (inter (fromList [x,y,num n]) names3) := by
    rw [dataSem.cut_env] at hr
    split at hr <;> try contradiction
    exact (Option.some.inj hr).symm
  have hv' : sptree.toList r = [num n,x,y] := by
    rw [he]
    simp [sptree.toList,sptree.toListA,fromList,names3,sptree.insert,inter,
      sptree.mk_wf,sptree.mk_BN,sptree.mk_BS,EVEN]
  have hvs : dataSem.stack_to_vs (cut_locals names3 sc) =
      num n :: APPEND [x,y] (dataSem.stack_to_vs (poppedSource s env sc)) := by
    rw [cut_locals,hr]
    simp [dataSem.stack_to_vs,hv',sc,sourceStack,poppedSource,APPEND,MAP,FLAT,
      dataSem.extract_stack,source,dataSem.push_env,dataSem.dec_clock,dataSem.call_env]
  have hlim : (cut_locals names3 sc).limits = s.limits := by
    rw [cut_locals,hr]
    simp [sc, source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  have href : (cut_locals names3 sc).refs = s.refs := by
    rw [cut_locals,hr]
    simp [sc, source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  change size_of_heap (cut_locals names3 sc) ≤ _
  rw [size_of_heap,hvs,hlim,href,num,data_to_word_assign_commonProof.size_of_Number_head _ _ _ _ _ () h]
  exact Nat.le_refl _

theorem fromMax (h : do_app (BlockOp (FromList tag)) vals s = Rval (z,s2)) :
    s2.stack_max = OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd
      (OPTION_MAP2 MAX (lookup FromList_location s.stack_frame_sizes)
        (lookup FromList1_location s.stack_frame_sizes))
      (OPTION_MAP2 HAdd.hAdd (size_of_stack s.stack) s.locals_size)) := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := fromResult h
  rfl

theorem fromSafe (h : do_app (BlockOp (FromList tag)) [num xs.length,lv] s = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs) (hs : s2.safe_for_space) :
    (small_num s.limits.arch_64_bit (int_of_num xs.length) ∧
    xs.length < 2^s.limits.length_limit ∧ xs.length < dataSem.arch_size s.limits / 16 ∧
    4*tag < 2^(dataSem.arch_size s.limits - s.limits.length_limit - 2) ∧
    4*tag < 2^dataSem.arch_size s.limits / 16) ∧
    no_thunks_in_refs s.refs ∧ size_of_heap_args [num xs.length,lv] s + (xs.length+1) ≤ s.limits.heap_limit := by
  obtain ⟨v',ys,_,hv,hy,_,rfl⟩ := fromResult h
  have he := (List.cons.inj (List.cons.inj hv).2).1
  subst v'
  rw [hl] at hy
  cases hy
  have hsp : dataSem.space_consumed s (BlockOp (FromList tag)) [num xs.length,lv] = xs.length + 1 := by
    change Num (int_of_num xs.length) + 1 = _
    rw [numNat]
  unfold num at hsp
  have hb := hs.2.1
  simp only [prepare,dataSem.do_lim_safe,dataSem.lim_safe,hl,num,hsp,if_true,LENGTH] at hb
  exact ⟨hb.1,hb.2.2⟩

def zeroLaw (c : config) (γ ffi α : Type) [Nonempty γ] [Nonempty ffi] [Nonempty α] :=
  ∀ (s : dataSem.state γ ffi) (t : state α γ ffi) (q l : Nat) locs n,
    state_rel c q l s t none locs ∧ dataSem.get_var 0 s.locals = some (num n) →
    ∃ w, get_var 2 t = some (Word w) ∧ (w = n2w 0) = (int_of_num n = int_of_num 0)

def testLaw (tag : Nat) (γ ffi α : Type) [Nonempty γ] [Nonempty ffi] [Nonempty α] :=
  ∀ t : state α γ ffi,
    good_dimindex α ∧ 16*tag < dimword α ∧ get_var 6 t = some (Word (n2w (16*tag))) →
       evaluate (.If .Lower 6 (.Imm 160) immBody (.If .Test 6 (.Imm 16) .Skip immBody),t) =
         if is_exn_tag tag then (none,t) else evaluate (immBody,t)

theorem fromReject (hs : state_rel c l1 l2 s t none locs)
    (h : do_app (BlockOp (FromList tag)) [num xs.length,lv] {s with locals := env} = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs)
    (safe : s2.safe_for_space) :
    encode_header c (4*tag) 0 ≠ none := by
  obtain ⟨⟨_,_,_,h1,h2⟩,_⟩ := fromSafe h hl safe
  have ha := (arch hs).2.2
  have hw := (widths (memRoot hs)).2
  change 4*tag < 2^(dataSem.arch_size s.limits - s.limits.length_limit - 2) at h1
  change 4*tag < 2^dataSem.arch_size s.limits / 16 at h2
  rw [ha,(arch hs).1] at h1
  rw [ha] at h2
  rw [encode_header,hw,if_pos ⟨h1,h2,Nat.two_pow_pos _,Nat.two_pow_pos _⟩]
  simp

theorem costFailure (hs : state_rel c l1 l2 s t none locs)
    (h : do_app (BlockOp (FromList tag)) [num xs.length,lv] {s with locals := env} = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs)
    (hf : fromFail c (source s env [num xs.length,lv,num (8*tag)] FromList_location)
      (poppedSource s env (source s env [num xs.length,lv,num (8*tag)] FromList_location))
      lv xs.length (dimword α))
    (hgc : c.gc_kind ≠ data_to_word.None) (safe : s2.safe_for_space) : False := by
  obtain ⟨⟨hsm,h1,h2,_⟩,hnt,hh⟩ := fromSafe h hl safe
  change xs.length < 2^s.limits.length_limit at h1
  change xs.length < dataSem.arch_size s.limits / 16 at h2
  rw [(arch hs).1] at h1
  rw [(arch hs).2.2] at h2
  have hh' : xs.length < dimword α / 16 := by
    unfold dimword
    rcases good hs with he|he <;> rw [he] at h2 ⊢ <;> omega
  have hrel : (source s env [num xs.length,lv,num (8*tag)] FromList_location).refs = s.refs := by
    simp [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  have hlim : (source s env [num xs.length,lv,num (8*tag)] FromList_location).limits = s.limits := by
    simp [source,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
  rcases hf ⟨hgc,hrel.symm ▸ hnt⟩ with h0|h0|h0|h0
  · rw [hlim] at h0
    exact h0 hsm
  · exact h0 hh'
  · exact h0 h1
  · rw [Nat.add_assoc] at h0
    exact Nat.not_lt_of_le hh h0

theorem sourceRelFrom {a b : Nat} {x y : word_loc α}
    (hs : state_rel c l1 l2 s t none locs)
    (he : dataSem.cut_env ns s.locals = some env)
    (hy : cut_envs (adjust_sets ns) t.locals = some (y1,y2))
    (ha : dataSem.get_var a s.locals = some z) (hb : dataSem.get_var b s.locals = some lv)
    (hwa : get_var (adjust_var a) t = some x) (hwb : get_var (adjust_var b) t = some y)
    (hen : encode_header c (4*tag) 0 ≠ none) :
    state_rel c q l (source s env [z,lv,num (8*tag)] FromList_location)
      (callee t y1 y2 FromList_location q l [x,y,Word (n2w (16*tag))]) none ((l1,l2)::locs) := by
  have hd : dataSem.get_vars [a,b] s.locals = some [z,lv] := by simp [dataCons,ha,hb,dataSem.get_vars.eq_1]
  have hw : get_vars (MAP adjust_var [a,b]) t = some [x,y] := by simp [MAP,get_vars,hwa,hwb]
  have hr := enterCall (q := q) (l := l) (i := FromList_location) hs hd hw he hy
  have hbnd : 8*tag < dimword α/8 := by
    unfold encode_header at hen
    split at hen <;> try contradiction
    rename_i hh
    rw [(widths (memRoot hs)).2] at hh
    unfold dimword
    omega
  unfold source callee at hr ⊢
  rw [(sizes hs).2.2.1] at hr ⊢
  rw [show 16*tag = 2*(8*tag) by omega]
  exact state_rel_IMP_Number_arg _ _ _ _ _ _ _ _ _ _ ⟨hr,hbnd,rfl⟩

theorem fromCall {a b : Nat} {x y : word_loc α}
    (hs : state_rel c l1 l2 s t none locs)
    (ht : t.clock = MustTerminate_limit α)
    (he : dataSem.cut_env ns s.locals = some env)
    (hy : cut_envs (adjust_sets ns) t.locals = some (y1,y2))
    (ha : dataSem.get_var a s.locals = some (num xs.length)) (hb : dataSem.get_var b s.locals = some lv)
    (hwa : get_var (adjust_var a) t = some x) (hwb : get_var (adjust_var b) t = some y)
    (h1 : get_var 1 t = some (Word (n2w (16*tag))))
    (hen : encode_header c (4*tag) 0 ≠ none)
    (h : do_app (BlockOp (FromList tag)) [num xs.length,lv] {s with locals := env} = Rval (z,s2))
    (hl : dataSem.v_to_list lv = some xs)
    (hz : zeroLaw c γ ffi α) (hcheck : testLaw tag γ ffi α) :
    valid c l1 l2 d s2 t locs z (evaluate (call FromList_location q l d ns [adjust_var a,adjust_var b,1],t)) := by
  let sc := source s env [num xs.length,lv,num (8*tag)] FromList_location
  let tc := callee t y1 y2 FromList_location q l [x,y,Word (n2w (16*tag))]
  let sp := poppedSource s env sc
  have hr : state_rel c q l sc tc none ((l1,l2)::locs) := sourceRelFrom hs he hy ha hb hwa hwb hen
  have hv : dataSem.get_vars [0,1,2] sc.locals = some [num xs.length,lv,num (8*tag)] :=
    getArgs3 s env _ _ _ _
  have hp : dataSem.pop_env sc = some sp := popSource s env _ _
  have henv : is_env (HD sc.stack) := by
    unfold sc
    rw [sourceStack]
    exact ⟨_,_,rfl⟩
  have hclock : tc.clock = MustTerminate_limit α - 1 := by
    change t.clock-1 = _
    rw [ht]
  have hsm : small_num s.limits.arch_64_bit (int_of_num (8*tag)) :=
    (smallArch hs).mpr (fromBounds hs hen).2.1
  have hcost : size_of_heap (cut_locals names3 sc) ≤ size_of_heap_args [num xs.length,lv] sp :=
    smallCost s env _ _ _ hsm
  obtain ⟨safe,pk,sm,hswap⟩ := dataProps.do_app_sm_safe_peak_swap _ _ _ _ _ sc.stack_max
    sc.safe_for_space s.peak_heap_length h
  let sx := {s2 with safe_for_space := safe,peak_heap_length := pk,stack_max := sm,clock := sc.clock}
  have h' : do_app (BlockOp (FromList tag)) [num xs.length,lv] sp = Rval (z,sx) :=
    dataProps.do_app_change_clock _ _ _ _ _ sc.clock hswap
  have hmax : option_le sx.stack_max s2.stack_max := by
    rw [fromMax h',fromMax h]
    change option_le (OPTION_MAP2 MAX sc.stack_max _) _
    rw [show sc.stack_max = _ from sourceMax s env [num xs.length,lv,num (8*tag)] FromList_location]
    exact data_to_word_assign_commonProof.option_le_stackmax_bridge _ _ _ _ _
  obtain ⟨ww,hww,hzero⟩ := hz sc tc q l _ xs.length ⟨hr,(dataCons.mp hv).1⟩
  have hzero' : (ww = n2w 0) = (xs = []) := by rw [hzero]; simp [int_of_num]
  have hout := fromRun (r1 := q) (r2 := l) hr hp henv h' hl hen hclock hv
    (dataProps.do_app_stack_max _ _ sp _ _ h') hcost hww hzero' (hcheck tc)
  have hw : get_vars [adjust_var a,adjust_var b,1] t = some [x,y,Word (n2w (16*tag))] := by
    simp [get_vars,hwa,hwb,h1]
  obtain ⟨md,hc⟩ := (stubsFrom hs).1
  have hpos := data_to_word_assign_commonProof.TWO_LESS_MustTerminate_limit (α := α)
  apply callDone hw hc (by omega) hy hr hout hmax (costFailure hs h hl)
  intro k
  have hsmEq : sm = s2.stack_max := by
    have hm : option_le s2.stack_max sm := by
      change option_le _ sx.stack_max
      rw [fromMax h,fromMax h']
      apply (backendProps.option_le_max _ _ _).mpr
      have hm := option_le_refl (OPTION_MAP2 MAX sp.stack_max (OPTION_MAP2 HAdd.hAdd
        (OPTION_MAP2 MAX (lookup FromList_location sp.stack_frame_sizes)
          (lookup FromList1_location sp.stack_frame_sizes))
        (OPTION_MAP2 HAdd.hAdd (size_of_stack sp.stack) sp.locals_size)))
      obtain ⟨h0,h1⟩ := (backendProps.option_le_max _ _ _).mp hm
      refine ⟨option_le_trans _ _ _ ⟨?_,h0⟩,h1⟩
      change option_le s.stack_max sc.stack_max
      rw [show sc.stack_max = _ from sourceMax s env [num xs.length,lv,num (8*tag)] FromList_location]
      exact option_le_trans _ _ _ ⟨lowerMax _ _,lowerMax _ _⟩
    change option_le sm s2.stack_max at hmax
    generalize s2.stack_max = o at hm hmax ⊢
    clear_value sx
    cases o <;> cases sm <;> simp [option_le] at hm hmax ⊢ <;> omega
  refine ⟨safe,pk,?_⟩
  have hstack : sc.stack = dataSem.stack.Env s.locals_size env :: s.stack := sourceStack _ _ _ _
  rw [back,dataSem.pop_env]
  simp only [hstack]
  simp only [sx,hsmEq]
  obtain ⟨_,_,_,_,_,_,rfl⟩ := fromResult h
  rfl

def assigned (c : config) (l1 l2 d : Nat) (s2 : dataSem.state γ ffi) (t : state α γ ffi)
    (locs : List (Nat × Nat)) (z : v) (p : prog) :=
    ∃ q r, evaluate (p,t) = (q,r) ∧
      (q = some NotEnoughSpace → r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
        (c.gc_kind ≠ data_to_word.None → ¬s2.safe_for_space)) ∧
      (q ≠ some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var d z s2) r none locs ∧ q = none)

theorem giveUp (hs : state_rel c l1 l2 s t none locs)
    (hb : option_le s.stack_max s2.stack_max) (hfail : ¬s2.safe_for_space) :
    assigned c l1 l2 d s2 t locs z data_to_word.GiveUp := by
  obtain ⟨r,he,hf,hf',hm⟩ := data_to_word_assign_commonProof.evaluate_GiveUp2 _ _ _ _ _ _ hs
  exact ⟨_,_,he,fun _ => ⟨hf.trans hf'.symm,option_le_trans _ _ _
    ⟨hm,option_le_trans _ _ _ ⟨(sizes hs).2.1,hb⟩⟩,fun _ => hfail⟩,by simp⟩

theorem named {op : closLang.op} {names : Option (spt Unit)}
    (ho : dataLang.op_space_reset op)
    (hn : ¬dataLang.op_requires_names op = (names = none))
    (hc : dataSem.cut_state_opt names s = some s1) :
    ∃ ns env, names = some ns ∧ dataSem.cut_env ns s.locals = some env ∧ s1 = {s with locals := env} := by
  cases names with
  | none => exact False.elim (hn (propext ⟨fun _ => rfl,fun _ => Or.inl ho⟩))
  | some ns =>
    rw [dataSem.cut_state_opt,dataSem.cut_state] at hc
    split at hc <;> try contradiction
    exact ⟨ns,_,rfl,by assumption,(Option.some.inj hc).symm⟩

theorem assignFrom
    (hs : state_rel c l1 l2 s t none locs)
    (he : dataSem.cut_env ns s.locals = some env)
    (hg : dataSem.get_vars args s.locals = some vals) (ht : 1 < t.termdep)
    (ha : do_app (BlockOp (FromList tag)) vals {s with locals := env} = Rval (z,s2))
    (hz : zeroLaw c γ ffi α) (hcheck : testLaw tag γ ffi α) (q l d : Nat) :
    assigned c l1 l2 d s2 t locs z
      (data_to_word.assign c q l d (BlockOp (FromList tag)) args (some ns)).1 := by
  obtain ⟨lv,xs,_,rfl,hl,_⟩ := fromResult ha
  obtain ⟨a,b,rfl,ha',hb'⟩ := getPair hg
  change assigned _ _ _ _ _ _ _ _ (data_to_word.assign_FromList c q l d (some ns) tag a b).1
  by_cases hen : encode_header c (4*tag) 0 = none
  · rw [data_to_word.assign_FromList,hen]
    exact giveUp hs (dataProps.do_app_stack_max _ _ {s with locals := env} _ _ ha)
      (fun h => fromReject hs ha hl h hen)
  have hclk : s2.clock = t.clock := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := fromResult ha
    exact hs.2.1.symm
  rw [data_to_word.assign_FromList,if_neg (by simp [hen])]
  apply finalLimit ht hclk
  let u := set_var 1 (Word (n2w (16*tag))) (withLimit t)
  let s0 := {s with clock := MustTerminate_limit α}
  have hu : state_rel c l1 l2 s0 u none locs := scratchRel (startLimit hs) _
  have he' : dataSem.cut_env ns s0.locals = some env := he
  obtain ⟨y1,y2,hy⟩ := envCut hu he'
  obtain ⟨x,hx⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ a _ hu ha'
  obtain ⟨y,hy'⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ b _ hu hb'
  have h1 : get_var 1 u = some (Word (n2w (16*tag))) := by simp [u,getSet]
  have ha0 := dataProps.do_app_change_clock _ _ _ _ _ (MustTerminate_limit α) ha
  have hv := fromCall (q := q) (l := l) (d := d) hu rfl he' hy ha' hb' hx hy' h1 hen ha0 hl hz hcheck
  simp only [list_Seq]
  rw [assignNext (constNat _ (16*tag))]
  exact hv

end
end Aux.M19PartE
