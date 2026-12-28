import CakeML.Aux.M19PartF.Call

open HOL Classical wordSem data_to_word_memoryProof data_to_word_gcProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq Equal_code Equal1_code Compare_code Compare1_code
    Equal_location Equal1_location Compare_location Compare1_location)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
open backendProps (option_le)
open sptree (lookup domain)
open dataSem (eq_code_stack_max)
open data_to_word_assign_blockProof (sane_locals_size)

namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
    {t : wordSem.state α C F} {c : config} {l1 l2 ck wck : Nat}
    {x y z : word α} {B : Option Nat} {p q : wordLang.prog}


open dataSem (v Boolv do_app do_app_aux vs_depth)
open data_to_word (adjust_sets)
open semanticPrimitives (Rval Cmp_val)
variable {s : dataSem.state C F} {locs : List (Nat × Nat)}
  {ns : spt Unit} {u v' : v} {m : Int} {i j : Nat}

noncomputable def eqPrep (s : dataSem.state C F) (xs : List v) :=
  prep (.BlockOp .Equal) xs {s with
    space := 0,
    safe_for_space := s.safe_for_space ∧ dataSem.no_thunks_in_refs s.refs ∧
      dataSem.size_of_heap_args xs s + dataSem.space_consumed s (.BlockOp .Equal) xs ≤ s.limits.heap_limit,
    peak_heap_length := MAX s.peak_heap_length (dataSem.size_of_heap_args xs s +
      dataSem.space_consumed s (.BlockOp .Equal) xs)}

theorem eqApp {xs : List v} {a : v} {s' : dataSem.state C F}
    (h : do_app (.BlockOp .Equal) xs s = Rval (a,s')) :
    ∃ u v m, xs = [u,v] ∧ dataSem.do_cmp s.refs u v = Cmp_val m ∧ a = Boolv (m = int_of_num 0) ∧
      s' = eqPrep s xs := by
  have he : do_app (.BlockOp .Equal) xs s =
      do_app_aux (.BlockOp .Equal) xs (eqPrep s xs) := by
    simp [do_app,IN,LIST_TO_SET,dataSem.do_space,dataLang.op_space_reset,eqPrep,prep]
  rw [he] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  rename_i m' hm
  exact ⟨_,_,m',rfl,hm,rfl,rfl⟩

theorem prepStack (s : dataSem.state C F) (u v : dataSem.v) :
    (eqPrep s [u,v]).stack_max = cap s.stack_max
      (plus (eq_code_stack_max (MIN (vs_depth u) (vs_depth v) + 1) s.stack_frame_sizes)
        (plus (dataSem.size_of_stack s.stack) s.locals_size)) := by
  rw [show MIN (vs_depth u) (vs_depth v) + 1 = MIN (vs_depth u + 1) (vs_depth v + 1) by
        unfold MIN; split <;> split <;> omega]
  rfl

theorem eqPrepRel (h : state_rel c l1 l2 s t none locs)
    (perm : Nat → Nat → Nat) (sm : Option Nat)
    (hlo : option_le (plus (stack_size t.stack) t.locals_size) sm)
    (hhi : option_le sm (eqPrep s [u,v']).stack_max) :
    state_rel c l1 l2 (eqPrep s [u,v']) {t with stack_max := sm,permute := perm} none locs := by
  rw [state_rel_thm] at h ⊢
  obtain ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,q,r,w,y,w',z,hm⟩ := h
  exact ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,q,hlo,hhi,y,w',z,memory_rel_zero_space _ _ _ _ _ _ _ _ _ hm⟩

theorem eqPrepPlain (u v : dataSem.v) (h : state_rel c l1 l2 s t none locs) :
    state_rel c l1 l2 (eqPrep s [u,v]) t none locs := by
  have h' := h
  rw [state_rel_thm] at h'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,hhi,_⟩ := h'
  apply eqPrepRel h t.permute t.stack_max hlo
  rw [prepStack]
  exact transLe hhi (leftLe _ _)

theorem eqBudget (h : state_rel c l1 l2 s t none locs) (u v : dataSem.v) :
    option_le t.stack_max (eqPrep s [u,v]).stack_max ∧
    option_le (plus (plus (stack_size t.stack) t.locals_size)
      (eq_code_stack_max (MIN (vs_depth u) (vs_depth v)+1) t.stack_size)) (eqPrep s [u,v]).stack_max := by
  rw [state_rel_thm] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,hhi,hs,hl,_⟩ := h
  rw [prepStack,stack_rel_IMP_size_of_stack _ _ hp,hs,hl, addCom (plus _ _) _]
  exact ⟨transLe hhi (leftLe _ _),rightLe _ _⟩

theorem eqCodeSetup (h : state_rel c l1 l2 s t none locs) : Setup c t := by
  obtain ⟨hd,hs,hw,_,hm⟩ := envFacts h
  have hb := memory_rel_be _ _ _ _ _ _ _ _ _ hm
  obtain ⟨hz,hsize⟩ := memory_rel_len_size _ _ _ _ _ _ _ _ _ hm
  rw [state_rel_thm] at h
  have hcode := h.2.2.2.2.2.1.2.1
  simp only [data_to_word.stubs_md,data_to_word.stubs,List.map_cons,EVERY] at hcode
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc1,hc,he1,he,_⟩ := hcode
  change c.len_size + 9 < dimindex α at hsize
  exact ⟨hb,hsize,hw,hs,⟨_,he⟩,⟨_,he1⟩,⟨_,hc⟩,⟨_,hc1⟩,hz,by omega,hd⟩

theorem eqInputs (h : state_rel c l1 l2 s t none locs)
    (hi : dataSem.get_var i s.locals = some u) (hj : dataSem.get_var j s.locals = some v')
    (hc : dataSem.do_cmp s.refs u v' = Cmp_val m) :
    ∃ x y, get_var (adjust_var i) t = some (Word x) ∧ get_var (adjust_var j) t = some (Word y) ∧
      ((¬word_bit 0 x ∨ ¬word_bit 0 y) → (x = y) = (m = int_of_num 0)) ∧
      (x = y → m = int_of_num 0) ∧
      ∃ k k', word_eq c t.store t.mdomain t.memory (MustTerminate_limit α - 1)
        (MIN (vs_depth u) (vs_depth v')) x y = some (word_cmp_res m (int_of_num 0),k,k') := by
  obtain ⟨x,y,hx,hy,_⟩ := ptrWords h hi hj hc
  obtain ⟨hd,_,_,vs,hm⟩ := envFacts h
  have hv : dataSem.get_vars [i,j] s.locals = some [u,v'] := by simp [dataSem.get_vars, hi,hj]
  have hw : get_vars (MAP adjust_var [i,j]) t = some [Word x, Word y] := by simp [get_vars,MAP,hx,hy]
  have hm' := memory_rel_get_vars_IMP _ _ _ s _ _ _ _ t vs _ _ _ ⟨hm,hv,hw⟩
  simp only [ZIP,List.zip_cons_cons,List.zip_nil_left,APPEND,List.cons_append,List.nil_append] at hm'
  obtain ⟨_,_,h1,h2,hs⟩ := memory_rel_simple_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm',hc,hd⟩
  cases h1; cases h2
  obtain ⟨_,k,k',he,rfl⟩ := word_eq_thm _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm',hc,hd⟩
  refine ⟨x,y,hx,hy,hs,?_,k,k',he⟩
  intro he
  subst y
  exact memory_rel_ptr_eq _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm',hc,hd⟩

def Solver (α C F : Type) [Nonempty α] [Nonempty C] [Nonempty F] :=
  ∀ (c : config) (t : state α C F) (l1 l2 l wck : Nat) (x y z : word α) (k k' : Nat),
    EqSpec c t l1 l2 l wck x y z k k'

noncomputable def invoke (ns : spt Unit) (n l : Nat) : wordLang.prog :=
  .MustTerminate (.Call (some ([1],adjust_sets ns,.Skip,n,l)) (some Equal_location) [1,3] none)

theorem invokeEval {n l k k' : Nat} {env : spt (word_loc α) × spt (word_loc α)}
    (spec : Solver α C F) (h : Setup c t)
    (hg : get_vars [1,3] t = some [Word x,Word y])
    (hc : cut_envs (adjust_sets ns) t.locals = some env)
    (ht : t.termdep > 1)
    (he : word_eq c t.store t.mdomain t.memory (MustTerminate_limit α - 1) wck x y = some (z,k,k'))
    (hm : option_le t.stack_max B)
    (hb : option_le (plus (plus (stack_size t.stack) t.locals_size) (eq_code_stack_max (wck+1) t.stack_size)) B) :
    ∃ perm sm, evaluate (invoke ns n l,t) =
      (none,set_var 1 (Word z) {t with locals := sptree.union env.2 env.1,permute := perm,stack_max := sm}) ∧
      option_le t.stack_max sm ∧ option_le sm B := by
  let a := {t with clock := MustTerminate_limit α,termdep := t.termdep - 1}
  obtain ⟨md,hcode⟩ := h.2.2.2.2.1
  have hclk : a.clock ≠ 0 := by
    change MustTerminate_limit α ≠ 0
    have := (TWO_LESS_MustTerminate_limit (α := α)).1; omega
  have done := enterDone (t := a) (env := env) (spec c _ n l _ _ _ _ _ _ _) he h (Nat.le_refl _) hm hb
  obtain ⟨ck,perm,sm,hev,hhi,_⟩ := evalCall (t := a) (d := 1) hcode hg (domain_adjust_sets _) hc hclk done
  refine ⟨perm,sm,?_,wordProps.evaluate_stack_max_le _ _ _ _ hev,hhi⟩
  rw [invoke,evaluate,if_neg (by omega : t.termdep ≠ 0)]
  dsimp only [a] at hev
  rw [hev]
  simp only [reduceCtorEq,if_false]
  <;> rfl

noncomputable def temps (t : state α C F) (x y : word α) :=
  set_var 5 (Word (word_and x y)) (set_var 3 (Word y) (set_var 1 (Word x) t))

theorem tempsRel (h : state_rel c l1 l2 s t none locs) :
    state_rel c l1 l2 s (temps t x y) none locs := by
  apply temp5
  unfold set_var
  rw [state_rel_insert_3,state_rel_insert_1]
  exact h

theorem tempsCut {env : spt (word_loc α) × spt (word_loc α)}
    (h : cut_envs (adjust_sets ns) t.locals = some env) :
    cut_envs (adjust_sets ns) (temps t x y).locals = some env := by
  simp only [temps,set_var,cut_envs_adjust_sets_insert_ODD 5 _ _ _ (by simp [ODD]),
    cut_envs_adjust_sets_insert_ODD 3 _ _ _ (by simp [ODD]),
    cut_envs_adjust_sets_insert_ODD 1 _ _ _ (by simp [ODD]),h]

noncomputable def gate (ns : spt Unit) (n l : Nat) : wordLang.prog :=
  .If .Test 5 (.Imm 1) .Skip
    (.If .Equal 1 (.Reg 3) .Skip (.Seq (invoke ns n l) (.Assign 3 (.Const 1))))

theorem gateEval {n l k k' : Nat} {env : spt (word_loc α) × spt (word_loc α)}
    (spec : Solver α C F) (h : state_rel c l1 l2 s t none locs)
    (hc : cut_envs (adjust_sets ns) t.locals = some env)
    (hr : state_rel c l1 l2 s {t with locals := sptree.union env.2 env.1} none locs)
    (ht : t.termdep > 1)
    (hs : ¬word_bit 0 x ∨ ¬word_bit 0 y → (x = y) = (m = int_of_num 0))
    (hp : x = y → m = int_of_num 0)
    (he : word_eq c t.store t.mdomain t.memory (MustTerminate_limit α - 1)
        (MIN (vs_depth u) (vs_depth v')) x y = some (word_cmp_res m (int_of_num 0),k,k')) :
    ∃ r a b, evaluate (gate ns n l,temps t x y) = (none,r) ∧
      r.clock = t.clock ∧ r.termdep = t.termdep ∧
      state_rel c l1 l2 (eqPrep s [u,v']) r none locs ∧
      get_var 1 r = some (Word a) ∧ get_var 3 r = some (Word b) ∧ (a = b) = (m = int_of_num 0) := by
  have h1 : get_var 1 (temps t x y) = some (Word x) := by simp [temps,wordProps.get_var_set_var]
  have h3 : get_var 3 (temps t x y) = some (Word y) := by simp [temps,wordProps.get_var_set_var]
  have h5 : get_var 5 (temps t x y) = some (Word (word_and x y)) := by simp [temps,wordProps.get_var_set_var]
  have hor := tempsRel (x := x) (y := y) (eqPrepPlain u v' h)
  rw [gate,ifBit h5,ifRegs h1 h3]
  split
  · next hneg =>
      rw [bitAnd] at hneg
      have ha : ¬word_bit 0 x ∨ ¬word_bit 0 y := by
        by_cases h1 : word_bit 0 x
        · exact Or.inr (fun h2 => hneg ⟨h1,h2⟩)
        · exact Or.inl h1
      rw [evaluate]
      exact ⟨_,_,_,rfl,rfl,rfl,hor,h1,h3,hs ha⟩
  split
  · next hxy =>
      rw [evaluate]
      exact ⟨_,_,_,rfl,rfl,rfl,hor,h1,h3,propext ⟨hp,fun _ => hxy⟩⟩
  obtain ⟨hm,hb⟩ := eqBudget h u v'
  have hg : get_vars [1,3] (temps t x y) = some [Word x,Word y] := by simp [get_vars,h1,h3]
  obtain ⟨perm,sm,hi,hlo,hhi⟩ := invokeEval (n := n) (l := l) (t := temps t x y)
    spec (eqCodeSetup (tempsRel h)) hg (tempsCut hc) ht he hm hb
  rw [seqStep hi]
  let r := {t with locals := sptree.union env.2 env.1, permute := perm, stack_max := sm}
  let z : word α := word_cmp_res m (int_of_num 0)
  refine ⟨_,z,n2w 1,constStep 3 1 (set_var 1 (Word z) r),rfl,rfl,?_,
    by simp [wordProps.get_var_set_var],by simp [wordProps.get_var_set_var],
    word_cmp_res_eq_one _ _ (envFacts h).1⟩
  unfold set_var
  rw [state_rel_insert_3,state_rel_insert_1]
  have low : option_le (plus (stack_size t.stack) t.locals_size) t.stack_max := by
    rw [state_rel_thm] at h
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact eqPrepRel hr perm sm (transLe low hlo) hhi

theorem eqGoal {args : List Nat} {xs : List v} {a : v} {s' s2 : dataSem.state C F}
    (spec : Solver α C F) (h : state_rel c l1 l2 s t none locs)
    (hc : dataSem.cut_state_opt (some ns) s = some s')
    (hg : dataSem.get_vars args s.locals = some xs)
    (ht : t.termdep > 1) (ha : do_app (.BlockOp .Equal) xs s' = Rval (a,s2))
    (n l d : Nat) :
    ∃ r, evaluate ((data_to_word.assign c n l d (.BlockOp .Equal) args (some ns)).1,t) = (none,r) ∧
      state_rel c l1 l2 (dataSem.set_var d a s2) r none locs := by
  obtain ⟨env,_,he,_,_,_,hr,hr'⟩ := state_rel_cut_state_opt_SOME _ _ _ _ _ _ _ _ _ _ ⟨h,hg,hc⟩
  obtain ⟨y1,y2,hcut,rfl⟩ := cut_env_IMP_cut_envs _ _ _ he
  obtain ⟨u,v,m,rfl,hcmp,rfl,rfl⟩ := eqApp ha
  obtain ⟨i,is,rfl,hi,ht'⟩ := getCons hg
  obtain ⟨j,js,rfl,hj,hjs⟩ := getCons ht'
  have := getNil hjs
  subst js
  rw [cut_state_opt_SOME_eq _ _ _ hc] at hcmp
  obtain ⟨x,y,hx,hy,hs,hp,k,k',hm⟩ := eqInputs h hi hj hcmp
  obtain ⟨r,w1,w2,hgate,hclock,hdep,hsr,h1,h3,hans⟩ := gateEval (n := n) (l := l)
    spec hr hcut hr' ht hs hp hm
  let t1 := set_var 1 (Word x) t
  let t3 := set_var 3 (Word y) t1
  have h1' : evaluate (.Assign 1 (.Var (adjust_var i)),t) = (none,t1) :=
    assignStep (by rw [word_exp,hx])
  have h3' : evaluate (.Assign 3 (.Var (adjust_var j)),t1) = (none,t3) := by
    apply assignStep
    unfold t1
    rw [word_exp,wordProps.get_var_set_var, if_neg (by unfold adjust_var;omega),hy]
  have h5 : evaluate (.Assign 5 (.Op .And [.Var 1,.Var 3]),t3) = (none,temps t x y) :=
    evalAnd (by simp [t3,t1,wordProps.get_var_set_var]) (by simp [t3,wordProps.get_var_set_var])
  refine ⟨_,?_,storeBool d _ hsr⟩
  change evaluate (.Seq (.Assign 1 (.Var (adjust_var i))) (.Seq (.Assign 3 (.Var (adjust_var j)))
    (.Seq (.Assign 5 (.Op .And [.Var 1,.Var 3])) (.Seq (gate ns n l)
    (.If .Equal 1 (.Reg 3) (.Assign (adjust_var d) (.Const 2)) (.Assign (adjust_var d) (.Const 0)))))),t) = _
  rw [seqStep h1',seqStep h3',seqStep h5,seqStep hgate hclock hdep,evalEq h1 h3,hans]

end Aux.M19PartF
