import CakeML.Aux.M19PartG.Block

open Classical HOL
noncomputable section
namespace Aux.M19PartG
open sptree (lookup domain)
open data_to_word (config adjust_var adjust_sets Equal_location Equal_code Equal1_location Equal1_code
  Compare_location Compare_code Compare1_location Compare1_code MemCopy_location MemCopy_code)
open data_to_word_gcProof (state_rel)
open wordSem (word_loc Word Loc evaluate MustTerminate_limit stack_size push_env call_env cut_envs)
open backendProps (option_le option_le_trans)
open dataSem (v)
open closLang (BlockOp PolyCompare ConsExtend)
open semanticPrimitives (Rval Cmp_val)
open data_to_word_memoryProof (memory_rel)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]

theorem stub {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (loc arity : Nat) (p : wordLang.prog)
    (hm : (loc,arity,p) ∈ data_to_word.stubs c) :
    ∃ md, lookup loc t.code = some (arity,p,md) := by
  have he := h.2.2.2.2.2.1.2.1
  have aux {β : Type} (P : β → Prop) (xs : List β) (he : EVERY P xs) :
      ∀ x ∈ xs, P x := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact he.1
      · exact ih he.2 x hh
  unfold data_to_word.stubs_md at he
  have H := aux _ _ he _ (List.mem_map_of_mem hm)
  exact ⟨_, H⟩

def callIn (t : wordSem.state α γ ffi) (n l loc : Nat)
    (env : spt (word_loc α) × spt (word_loc α)) (vs : List (word_loc α)) :=
  call_env (Loc n l :: vs) (lookup loc t.stack_size)
    (push_env env none (wordSem.dec_clock {t with clock := MustTerminate_limit α, termdep := t.termdep - 1}))

def returned (t : wordSem.state α γ ffi) (ll : spt (word_loc α))
    (sm : Option Nat) (pm : Nat → Nat → Nat) :=
  {t with locals := ll, stack_max := sm, permute := pm}

theorem restored {t : wordSem.state α γ ffi} {names : spt Unit}
    {a b : spt (word_loc α)} (hc : cut_envs (adjust_sets names) t.locals = some (a,b)) :
    sptree.fromAList (sptree.toAList a) = a ∧
    sptree.fromAList (wordSem.env_to_list b t.permute).1 = b := by
  obtain ⟨ha,hb⟩ := data_to_word_assign_commonProof.cut_envs_wf _ _ _ _ hc
  constructor
  · apply data_to_word_assign_commonProof.IMP_spt_eq
    refine ⟨Aux.M12PartC.wf_fromAList _,ha,?_⟩
    intro k
    rw [Aux.lookup_fromAList, Aux.M12PartC.alookup_toAList]
  · apply data_to_word_assign_commonProof.IMP_spt_eq
    refine ⟨Aux.M12PartC.wf_fromAList _,hb,?_⟩
    intro k
    rw [Aux.lookup_fromAList]
    exact (wordProps.env_to_list_lookup_equiv b t.permute _ _ rfl).1 k

def invoke (names : spt Unit) (n l loc dest : Nat) (args : List Nat) :=
  wordLang.MustTerminate (.Call (some ([dest],adjust_sets names,.Skip,n,l)) (some loc) args none)

set_option maxHeartbeats 800000 in
theorem runCall (t : wordSem.state α γ ffi) (names : spt Unit) (n l loc dest : Nat)
    (args : List Nat) (vs : List (word_loc α)) (p : wordLang.prog) (a b : spt (word_loc α))
    (sm : Option Nat) (pm : Nat → Nat → Nat) (ck : Nat) (ret : word_loc α) (mem : word α → word_loc α)
    (ht : t.termdep > 1) (hv : wordSem.get_vars args t = some vs)
    (hc : cut_envs (adjust_sets names) t.locals = some (a,b))
    (hcode : ∃ md, lookup loc t.code = some (vs.length+1,p,md))
    (he : evaluate (p,callIn t n l loc (a,b) vs) =
      (some (wordSem.Result (Loc n l) [ret]),
       {callIn t n l loc (a,b) vs with
         locals := LN, locals_size := some 0, stack_max := sm,
         permute := pm, clock := ck, memory := mem})) :
    evaluate (invoke names n l loc dest args,t) =
      (none, wordSem.set_var dest ret (returned {t with memory := mem} (sptree.union b a) sm pm)) := by
  obtain ⟨md,hd⟩ := hcode
  have hn := data_to_word_assign_commonProof.domain_adjust_sets names
  have hlim := data_to_word_gcProof.MustTerminate_limit_NOT_0 (α := α)
  have hg := Aux.M12PartC.get_vars_congr args {t with clock := MustTerminate_limit α, termdep := t.termdep - 1} t rfl
  obtain ⟨ha,hb⟩ := restored (t := t) hc
  have hdom : domain (sptree.union b a) = UNION (domain a) (domain b) := by
    funext k
    exact propext ((Aux.M12PartC.domain_union b a k).trans or_comm)
  unfold invoke
  rw [evaluate, if_neg (by omega),evaluate]
  unfold callIn at he
  simp only [hg,hv,wordSem.bad_dest_args, reduceCtorEq, false_and, if_false, wordSem.find_code,
    wordSem.add_ret_loc, hd, List.length_cons, if_true, hn, ALL_DISTINCT, List.not_mem_nil,
    and_true, not_true_eq_false, or_self, hc, hlim, he]
  simp only [not_not,or_self,if_false,he]
  rw [he]
  clear he hg
  simp [wordSem.fix_clock,wordSem.call_env,wordSem.push_env,wordSem.dec_clock,wordSem.pop_env,
    ha,hb,hdom,evaluate,wordSem.set_vars,sptree.alist_insert,wordSem.set_var,returned]

theorem maxEq : (max : Nat → Nat → Nat) = MAX := by
  funext a b
  unfold MAX
  split <;> omega

theorem callStack (t : wordSem.state α γ ffi) (n l loc : Nat)
    (env : spt (word_loc α) × spt (word_loc α)) (vs : List (word_loc α)) :
    stack_size (callIn t n l loc env vs).stack =
      OPTION_MAP2 HAdd.hAdd t.locals_size (stack_size t.stack) := by
  exact Aux.M12PartC.stack_cons (.StackFrame t.locals_size (sptree.toAList env.1)
    (wordSem.env_to_list env.2 t.permute).1 none) t.stack

theorem maxCall (m s ls k bound : Option Nat) (h : option_le ls k) :
    option_le (OPTION_MAP2 MAX
        (OPTION_MAP2 max (OPTION_MAP2 max m s) (OPTION_MAP2 HAdd.hAdd s ls))
        (OPTION_MAP2 HAdd.hAdd s k)) bound ↔
      option_le (OPTION_MAP2 MAX m (OPTION_MAP2 HAdd.hAdd k s)) bound := by
  rw [maxEq]
  cases bound <;> cases m <;> cases s <;> cases ls <;> cases k <;>
    simp [option_le, OPTION_MAP2, ← maxEq] at * <;> omega

theorem callBound {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (n l loc : Nat) (env : spt (word_loc α) × spt (word_loc α)) (vs : List (word_loc α))
    (sm k : Option Nat) (hk : option_le (lookup loc t.stack_size) k)
    (hm : option_le sm (OPTION_MAP2 MAX (callIn t n l loc env vs).stack_max
      (OPTION_MAP2 HAdd.hAdd (stack_size (callIn t n l loc env vs).stack) k))) :
    option_le sm (OPTION_MAP2 MAX s.stack_max
      (OPTION_MAP2 HAdd.hAdd k (OPTION_MAP2 HAdd.hAdd (dataSem.size_of_stack s.stack) s.locals_size))) := by
  have hs := data_to_word_gcProof.stack_rel_IMP_size_of_stack _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm' := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply option_le_trans _ _ _ ⟨hm,?_⟩
  let sz := stack_size (callIn t n l loc env vs).stack
  apply (maxCall t.stack_max sz (lookup loc t.stack_size) k _ hk).mpr
  have hsz : sz = OPTION_MAP2 HAdd.hAdd (dataSem.size_of_stack s.stack) s.locals_size := by
    unfold sz
    rw [callStack,hs,hl]
    cases s.locals_size <;> cases dataSem.size_of_stack s.stack <;> simp [OPTION_MAP2,Nat.add_comm]
  rw [hsz,backendProps.option_le_max]
  exact ⟨(backendProps.option_le_max_right _ _ _).mpr (.inl hm'),
    (backendProps.option_le_max_right _ _ _).mpr (.inr (backendProps.option_le_refl _))⟩

theorem eqStack (k : Nat) (sizes : spt Nat) : option_le (lookup Equal_location sizes)
    (dataSem.eq_code_stack_max (k+1) sizes) := by
  unfold dataSem.eq_code_stack_max
  generalize OPTION_MAP2 MAX (lookup Equal1_location sizes) _ = b
  cases lookup Equal_location sizes <;> cases b <;> simp [OPTION_MAP2,OPTION_MAP,option_le,MAX]
  split <;> rw [Nat.add_mul, Nat.one_mul] <;> omega

def reset (s : dataSem.state γ ffi) (op : closLang.op) (vs : List v) :=
  let space := dataSem.size_of_heap_args vs s + dataSem.space_consumed s op vs
  dataSem.do_stack op vs (dataSem.do_lim_safe {s with
    space := 0, safe_for_space := s.safe_for_space ∧ dataSem.no_thunks_in_refs s.refs ∧ space ≤ s.limits.heap_limit,
    peak_heap_length := MAX s.peak_heap_length space} op vs)

theorem resetApp {s s2 : dataSem.state γ ffi} {op : closLang.op} {vs : List v} {y : v}
    (ha : dataSem.do_app op vs s = Rval (y,s2)) (hr : dataLang.op_space_reset op)
    (hi : op ≠ closLang.Install) :
    dataSem.do_app_aux op vs (reset s op vs) = Rval (y,s2) := by
  rw [dataSem.do_app,if_neg hi] at ha
  split at ha
  · contradiction
  rw [dataSem.do_space,if_pos hr,if_pos hr,if_pos hr] at ha
  exact ha

theorem polyApp {s s2 : dataSem.state γ ffi} {vs : List v} {y : v}
    (ha : dataSem.do_app (BlockOp PolyCompare) vs s = Rval (y,s2)) :
    ∃ x z i, vs = [x,z] ∧ y = v.Number i ∧
      dataSem.do_cmp s.refs x z = Cmp_val i ∧ s2 = reset s (BlockOp PolyCompare) vs := by
  have hb := resetApp ha (by trivial) (by simp)
  rcases vs with _ | ⟨x, _ | ⟨z, _ | ⟨_,_⟩⟩⟩ <;> try contradiction
  generalize he : reset s (BlockOp PolyCompare) [x,z] = s' at hb
  simp only [dataSem.do_app_aux] at hb
  split at hb
  next hi =>
    cases hb
    subst s2
    exact ⟨_,_,_,rfl,rfl,hi,rfl⟩
  · contradiction

theorem resetRel {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (op : closLang.op) (vs : List v) (sm : Option Nat) (pm : Nat → Nat → Nat)
    (hlo : option_le t.stack_max sm) (hhi : option_le sm (reset s op vs).stack_max) :
    state_rel c l1 l2 (reset s op vs) (returned t t.locals sm pm) none locs := by
  have hm := rootMem h
  obtain ⟨hffi,hck,har,hh,hgc,hcode,hor,hg,hsh,ht,hgl,h0,hd,hstack,hl,hmx,_,hs,hls,hlim,_⟩ := h
  refine ⟨hffi,hck,har,hh,hgc,hcode,hor,hg,hsh,ht,hgl,h0,hd,hstack,hl,
    option_le_trans _ _ _ ⟨hmx,hlo⟩, hhi,hs,hls,hlim,?_⟩
  have hm' := data_to_word_memoryProof.memory_rel_less_space _ _ _ _ _ _ _ _ _ 0 ⟨hm,Nat.zero_le _⟩
  change memory_rel c t.be (THE s.tstamps) s.refs 0 t.store t.memory t.mdomain
    ((([] ++ data_to_word_gcProof.join_env_locals s.locals t.locals) ++
      [(data_to_word_gcProof.the_global s.global, FAPPLY t.store stackLang.Globals)]) ++
        data_to_word_gcProof.flat s.stack t.stack)
  simpa [roots,tailVars] using hm'

theorem codes {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) :
    (∃ md, lookup Compare1_location t.code = some (4,Compare1_code c,md)) ∧
    (∃ md, lookup Compare_location t.code = some (3,Compare_code c,md)) ∧
    (∃ md, lookup Equal1_location t.code = some (4,Equal1_code c,md)) ∧
    (∃ md, lookup Equal_location t.code = some (3,Equal_code c,md)) ∧
    (∃ md, lookup MemCopy_location t.code = some (5,MemCopy_code c,md)) := by
  have he := h.2.2.2.2.2.1.2.1
  exact ⟨⟨_, he.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, he.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, he.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

theorem twoLength {β : Type} {xs : List β}
    (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
  rcases xs with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp_all

theorem polyStack {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs)
    (n l : Nat) (env : spt (word_loc α) × spt (word_loc α)) (vs : List (word_loc α))
    (sm : Option Nat) (x y : v)
    (hm : option_le sm (OPTION_MAP2 MAX (callIn t n l Equal_location env vs).stack_max
      (OPTION_MAP2 HAdd.hAdd (stack_size (callIn t n l Equal_location env vs).stack)
        (dataSem.eq_code_stack_max (MIN (dataSem.vs_depth x) (dataSem.vs_depth y)+1) t.stack_size)))) :
    option_le sm (reset s (BlockOp PolyCompare) [x,y]).stack_max := by
  have he := callBound h n l Equal_location env vs sm _ (eqStack _ _) hm
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmin (x y : Nat) : MIN x y + 1 = MIN (x+1) (y+1) := by
    simp [MIN]; split <;> rfl
  rw [hsize,hmin] at he
  exact he

theorem polyLast {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
    {locs} (h : state_rel c l1 l2 s t none locs) (i : Int) (dest : Nat) (res : word α)
    (hr : word_lsl (word_sub res (n2w 1)) 1 = data_to_word_memoryProof.Smallnum i)
    (hi : i = -int_of_num 1 ∨ i = int_of_num 0 ∨ i = int_of_num 1) :
    correct c l1 l2 dest locs (v.Number i) s
      (.Assign (adjust_var dest) (wordLang.ShiftN .Lsl (.Op .Sub [.Var 1,.Const 1]) 1))
      (wordSem.set_var 1 (Word res) t) := by
  have hg := h.2.2.2.2.2.2.2.1
  have hone : 1 < dimindex α := by rcases hg with hh|hh <;> omega
  have he : (i2w 1 : word α) = n2w 1 := iNat 1
  have hw : w2n (n2w 1 : word α) = 1 := he ▸ (show w2n (i2w 1 : word α) = 1 from shiftCount 1 hone)
  have hrun : evaluate (.Assign (adjust_var dest) (wordLang.ShiftN .Lsl (.Op .Sub [.Var 1,.Const 1]) 1),
      wordSem.set_var 1 (Word res) t) = (none,wordSem.set_var (adjust_var dest)
      (Word (data_to_word_memoryProof.Smallnum i)) (wordSem.set_var 1 (Word res) t)) := by
    rw [← hr]
    simp [evaluate,wordLang.ShiftN,wordSem.word_exp,wordSem.get_var,wordSem.set_var,Aux.lookup_insert,
      wordSem.word_sh,wordSem.the_words,wordSem.word_op,he,hw,Nat.not_le.mpr hone,word_sub]
  have h' : state_rel c l1 l2 s (wordSem.set_var 1 (Word res) t) none locs :=
    (data_to_word_gcProof.state_rel_insert_1 _ _ _ _ _ _ _ _).mpr h
  apply success hrun
  have hsmall : data_to_word.small_int (dimindex α) i := by
    rcases hg with hd|hd <;> rw [hd] <;> rcases hi with rfl|rfl|rfl <;> unfold data_to_word.small_int <;> decide
  have hm := data_to_word_memoryProof.IMP_memory_rel_Number i _ _ _ _ _ _ _ _ _ ⟨hg,hsmall,rootMem h'⟩
  exact finish h' dest _ _ s.refs s.tstamps s.space s.stack_max s.safe_for_space _ _ _
    h.2.2.2.2.2.2.2.2.2.1 (backendProps.option_le_refl _) (.inl rfl)
    (by simp [Aux.lookup_insert,adjust_var]) (fun _ => rfl) hm

end Aux.M19PartG
