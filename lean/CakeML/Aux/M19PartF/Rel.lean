import CakeML.Aux.M19PartF.Eval
open HOL Classical wordSem data_to_word_memoryProof data_to_word_gcProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
open dataSem (v Boolv do_stack do_lim_safe do_app do_app_aux)
open semanticPrimitives (Rval Cmp_val)
open closLang (BlockOp)
namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
  {t : wordSem.state α C F} {s : dataSem.state C F} {c : config} {l1 l2 : Nat}
  {locs : List (Nat × Nat)} {op : closLang.op} {vs : List v}

noncomputable def prep (op : closLang.op) (vs : List v) (s : dataSem.state C F) :=
  do_stack op vs (do_lim_safe s op vs)

theorem prepRel (op : closLang.op) (vs : List v) (h : state_rel c l1 l2 s t none locs) :
    state_rel c l1 l2 (prep op vs s) t none locs := by
  rw [state_rel_thm] at h ⊢
  obtain ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u,v,w,x,y⟩ := h
  refine ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,q,r,?_,v,w,x,y⟩
  change backendProps.option_le t.stack_max (OPTION_MAP2 MAX s.stack_max _)
  generalize OPTION_MAP2 (HAdd.hAdd : Nat → Nat → Nat) _ _ = z
  cases z <;> cases hs : s.stack_max <;> cases ht : t.stack_max <;>
    simp [hs,ht,backendProps.option_le, OPTION_MAP2, MAX] at u ⊢ <;> split <;> omega

theorem noCut {names : Option (spt Unit)} {x : dataSem.state C F} {b : closLang.block_op}
    (hr : ¬dataLang.op_space_reset (BlockOp b))
    (hn : ¬dataLang.op_requires_names (BlockOp b) = (names = none))
    (hc : dataSem.cut_state_opt names s = some x) : names = none ∧ s = x := by
  simp [dataLang.op_requires_names, hr] at hn
  subst names
  exact ⟨rfl, Option.some.inj hc⟩

theorem noSpace {b : closLang.block_op} (hr : ¬dataLang.op_space_reset (BlockOp b))
    (hz : data_space.op_space_req (BlockOp b) (LENGTH vs) = 0) :
    do_app (BlockOp b) vs s = do_app_aux (BlockOp b) vs (prep (BlockOp b) vs s) := by
  simp [do_app, IN, LIST_TO_SET, dataSem.do_space, hr, hz, prep]

theorem envFacts (h : state_rel c l1 l2 s t none locs) :
    good_dimindex α ∧ shift_length c < dimindex α ∧ arch_width_bits c.arch_width = dimindex α ∧
    ∃ envs, memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      (join_env s.locals (sptree.toAList (sptree.inter t.locals (adjust_set s.locals))) ++ envs) := by
  have hw := state_rel_arch_width _ _ _ _ _ _ _ h
  rw [state_rel_thm] at h
  obtain ⟨_,_,_,_,_,_,_,hd,hs,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := h
  simp only [APPEND, List.nil_append, List.append_assoc] at hm
  exact ⟨hd, hs, hw, _, hm⟩

theorem storeRel {w : word_loc α} {y : v} (d : Nat)
    (h : state_rel c l1 l2 s t none locs)
    (add : ∀ vars, memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain vars →
       memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain ((y,w)::vars)) :
    state_rel c l1 l2 (dataSem.set_var d y s) (wordSem.set_var (adjust_var d) w t) none locs := by
  rw [state_rel_thm] at h ⊢
  obtain ⟨a,b,d',e,f,g,i,j,k,l,m,n,o,p,q,r,u,v,w',x,z⟩ := h
  refine ⟨a,b,d',e,f,g,i,j,k,l,m,?_,?_,p,q,r,u,v,w',x,?_⟩
  · intro _
    rw [wordSem.set_var]
    simp only [Aux.lookup_insert_ne _ _ _ _ (show 0 ≠ adjust_var d by unfold adjust_var; omega)]
    exact n rfl
  · intro i hi
    simp only [dataSem.set_var, wordSem.set_var, Aux.lookup_insert] at hi ⊢
    by_cases he : i = d
    · subst i; simp [IS_SOME]
    · have hne : adjust_var i ≠ adjust_var d := by unfold adjust_var; omega
      simp [he,hne,Ne.symm he,Ne.symm hne] at hi ⊢
      exact o i hi
  · simp only [dataSem.set_var, wordSem.set_var, APPEND, List.nil_append, List.append_assoc] at z ⊢
    apply memory_rel_insert
    exact add _ z

noncomputable def boolW (b : Prop) : word α := if b then n2w 2 else n2w 0

theorem storeBool (d : Nat) (b : Prop) (h : state_rel c l1 l2 s t none locs) :
    state_rel c l1 l2 (dataSem.set_var d (Boolv b) s)
      (wordSem.set_var (adjust_var d) (.Word (boolW b)) t) none locs := by
  apply storeRel d h
  intro vars hm
  apply memory_rel_Boolv
  exact ⟨hm,(envFacts h).1,fun hb => by simp [boolW,hb],fun hb => by simp [boolW,hb]⟩

theorem getCons {ns : List Nat} {x : v} {xs : List v}
    (hg : dataSem.get_vars ns s.locals = some (x::xs)) :
    ∃ n ns', ns = n::ns' ∧ dataSem.get_var n s.locals = some x ∧
      dataSem.get_vars ns' s.locals = some xs := by
  cases ns with
  | nil => simp [dataSem.get_vars] at hg
  | cons n ns =>
    rw [dataSem.get_vars] at hg
    split at hg <;> try contradiction
    split at hg <;> try contradiction
    simp at hg
    obtain ⟨rfl,rfl⟩ := hg
    exact ⟨_,_,rfl,by assumption,by assumption⟩

theorem getNil {ns : List Nat} (hg : dataSem.get_vars ns s.locals = some []) : ns = [] := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    rw [dataSem.get_vars] at hg
    split at hg <;> try contradiction
    split at hg <;> simp at hg

theorem readVal {i : Nat} {x : v} (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_var i s.locals = some x) :
    ∃ w vars, get_var (adjust_var i) t = some w ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain ((x,w)::vars) := by
  obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h hg
  obtain ⟨_,_,_,vs,hm⟩ := envFacts h
  exact ⟨w,_,hw,memory_rel_get_var_IMP i _ t _ _ s _ vs _ _ _ _ _ ⟨hm,hg,hw⟩⟩

theorem readBool {i : Nat} {x : v} {b : Prop} (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_var i s.locals = some x) (hb : dataSem.dest_Boolv x = some b) :
    get_var (adjust_var i) t = some (Word (boolW b)) := by
  cases x <;> simp only [dataSem.dest_Boolv] at hb <;> try contradiction
  rename_i stamp tag xs
  split at hb <;> try contradiction
  next hh =>
    obtain ⟨rfl,ht⟩ := hh
    cases hb
    obtain ⟨w,_,hw,hm⟩ := readVal h hg
    obtain ⟨z,rfl,hz⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,(envFacts h).1⟩
    rw [if_pos ⟨rfl,by unfold backend_common.is_exn_tag; omega⟩] at hz
    rw [hw, hz.1]
    rcases (show tag = 0 ∨ tag = 1 by omega) with rfl | rfl <;> simp [boolW]

theorem evalNot {i d : Nat} {b : Prop} (hg : get_var i t = some (Word (boolW b))) :
    evaluate (.Assign d (.Op .Xor [.Var i,.Const 2]),t) = (none,wordSem.set_var d (.Word (boolW (¬b))) t) := by
  apply assignStep
  have ht : (i2w 2 : word α) = n2w 2 := natWord 2
  by_cases hb : b <;> simp [word_exp, hg, word_op, the_words, ht, boolW, hb, word_xor, n2w]

theorem evalEq {i j d : Nat} {x y : word α} (hi : get_var i t = some (Word x))
    (hj : get_var j t = some (Word y)) :
    evaluate (.If .Equal i (.Reg j) (.Assign d (.Const 2)) (.Assign d (.Const 0)),t) =
      (none,wordSem.set_var d (.Word (boolW (x = y))) t) := by
  rw [evaluate, hi, get_var_imm, hj]
  simp only [word_cmp]
  by_cases he : x = y
  · rw [if_pos he, boolW, if_pos he]
    exact constStep d 2 t
  · rw [if_neg he, boolW, if_neg he]
    exact constStep d 0 t

theorem boolInj (hd : good_dimindex α) (a b : Prop) :
    ((boolW a : word α) = boolW b) = (a = b) := by
  have hne : (n2w 2 : word α) ≠ n2w 0 := by
    intro h
    have ht := congrArg BitVec.toNat h
    rcases hd with he | he <;> simp [n2w,he] at ht
  by_cases ha : a <;> by_cases hb : b <;> simp [boolW, ha, hb, hne, Ne.symm hne]

theorem boolNotApp {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp .BoolNot) vs s = Rval (y,s')) :
    ∃ x b, vs = [x] ∧ dataSem.dest_Boolv x = some b ∧ y = Boolv (¬b) ∧ s' = prep (BlockOp .BoolNot) vs s := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨_,_,rfl,by assumption,rfl,rfl⟩

theorem boolTestApp {test : ast.test} {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp (.BoolTest test)) vs s = Rval (y,s')) :
    ∃ x z b d, vs = [x,z] ∧ dataSem.dest_Boolv x = some b ∧ dataSem.dest_Boolv z = some d ∧ y = Boolv (b = d) ∧ s' = prep (BlockOp (.BoolTest test)) vs s := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨_,_,_,_,rfl,by assumption,by assumption,rfl,rfl⟩

theorem lengthApp {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp .LengthBlock) vs s = Rval (y,s')) :
    ∃ stamp tag xs, vs = [.Block stamp tag xs] ∧ y = .Number (int_of_num (LENGTH xs)) ∧ s' = prep (BlockOp .LengthBlock) vs s := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨_,_,_,rfl,rfl,rfl⟩

theorem lenEqApp {len : Nat} {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp (.LenEq len)) vs s = Rval (y,s')) :
    ∃ stamp tag xs, vs = [.Block stamp tag xs] ∧ y = Boolv (LENGTH xs = len) ∧ s' = prep (BlockOp (.LenEq len)) vs s := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨_,_,_,rfl,rfl,rfl⟩

theorem boundsApp {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp .BoundsCheckBlock) vs s = Rval (y,s')) :
    ∃ stamp tag xs i, vs = [.Block stamp tag xs,.Number i] ∧ y = Boolv (int_of_num 0 ≤ i ∧ i < int_of_num (LENGTH xs)) ∧ s' = prep (BlockOp .BoundsCheckBlock) vs s := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨_,_,_,_,rfl,rfl,rfl⟩

theorem smallLen {n : Nat} (hd : good_dimindex α) (hl : n < 2 ^ (dimindex α - 4)) :
    data_to_word.small_int (dimindex α) (int_of_num n) := by
  unfold data_to_word.small_int int_of_num
  change -((2 ^ dimindex α / 4 : Nat) : Int) ≤ (n : Int) ∧ (n : Int) < ((2 ^ dimindex α / 4 : Nat) : Int)
  rcases hd with he | he <;> rw [he] at hl ⊢ <;> omega

theorem smallWord (n : Nat) : (Smallnum (int_of_num n) : word α) = word_lsl (n2w n) 1 := by
  rw [Smallnum_i2w, show int_of_num 2 * int_of_num n = int_of_num (n*2) by
    simp [int_of_num, Nat.mul_comm, Int.mul_comm], natWord]
  unfold word_lsl n2w
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  have hp : BitVec.twoPow (dimindex α) 1 = 2#(dimindex α) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  rw [hp]

theorem lenData {i stamp tag : Nat} {xs : List v} (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_var i s.locals = some (.Block stamp tag xs)) :
    data_to_word.small_int (dimindex α) (int_of_num (LENGTH xs)) ∧
    ∃ w, get_var (adjust_var i) t = some (Word w) ∧
      ((¬word_bit 0 w ∧ xs = []) ∨
        (word_bit 0 w ∧ word_exp t (lenExpr c i) = some (Word (n2w (LENGTH xs))))) := by
  obtain ⟨_,_,hw,hm⟩ := readVal h hg
  obtain ⟨hd,hs,ha,_⟩ := envFacts h
  obtain ⟨hl,w,rfl,hb⟩ := blockLen hm hw hd hs ha
  exact ⟨smallLen hd hl,w,hw,hb⟩

theorem evalLength {i stamp tag : Nat} {xs : List v} (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_var i s.locals = some (.Block stamp tag xs)) (d : Nat) :
    evaluate (.If .Test (adjust_var i) (.Imm 1) (.Assign d (.Const 0))
      (.Assign d (.Shift .Lsl (lenExpr c i) (.Const 1))), t) =
      (none,wordSem.set_var d (Word (Smallnum (int_of_num (LENGTH xs)))) t) := by
  obtain ⟨_,w,hw,hb⟩ := lenData h hg
  rw [ifBit hw, smallWord]
  rcases hb with ⟨hb,rfl⟩ | ⟨hb,he⟩
  · rw [if_pos hb]
    have h0 : word_lsl (n2w (LENGTH ([] : List v))) 1 = (n2w 0 : word α) := by
      simp [LENGTH, word_lsl, n2w]
    rw [h0]
    exact constStep d 0 t
  · rw [if_neg (not_not.mpr hb)]
    have hk : 1 < dimindex α := by rcases (envFacts h).1 with hd|hd <;> omega
    exact assignStep (shiftNat .Lsl he hk)

theorem storeLength (d n : Nat) (h : state_rel c l1 l2 s t none locs)
    (hn : data_to_word.small_int (dimindex α) (int_of_num n)) :
    state_rel c l1 l2 (dataSem.set_var d (.Number (int_of_num n)) s)
      (wordSem.set_var (adjust_var d) (.Word (Smallnum (int_of_num n))) t) none locs := by
  apply storeRel d h
  intro vars hm
  exact IMP_memory_rel_Number _ _ _ _ _ _ _ _ _ _ ⟨(envFacts h).1,hn,hm⟩

theorem evalBound {i j stamp tag : Nat} {xs : List v} {z : Int}
    (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_var i s.locals = some (.Block stamp tag xs))
    (hj : dataSem.get_var j s.locals = some (.Number z)) (n l d : Nat) :
    ∃ w, evaluate ((data_to_word.assign_BoundsCheckBlock c n l d none i j).1,t) =
      (none, wordSem.set_var (adjust_var d) (Word (boolW (int_of_num 0 ≤ z ∧ z < int_of_num (LENGTH xs))))
        (wordSem.set_var 3 (Word w) (wordSem.set_var 1 (Word (n2w (LENGTH xs))) t))) := by
  obtain ⟨hl,w,hw,hb⟩ := lenData h hg
  obtain ⟨_,_,hv,hm⟩ := readVal h hj
  obtain ⟨u,rfl⟩ := memory_rel_Number_IMP_Word _ _ _ _ _ _ _ _ _ _ _ hm
  obtain ⟨hd,_,ha,_⟩ := envFacts h
  have hcmp := (memory_rel_bounds_check _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hl,hd⟩).1
  let t1 := wordSem.set_var 1 (Word (n2w (LENGTH xs))) t
  have h1 : evaluate (.If .Test (adjust_var i) (.Imm 1) (.Assign 1 (.Const 0))
      (.Assign 1 (lenExpr c i)), t) = (none,t1) := by
    rw [ifBit hw]
    rcases hb with ⟨hb,rfl⟩ | ⟨hb,he⟩
    · rw [if_pos hb]; exact constStep 1 0 t
    · rw [if_neg (not_not.mpr hb)]; exact assignStep he
  have hj' : get_var (adjust_var j) t1 = some (Word u) := by
    unfold t1
    rw [wordProps.get_var_set_var, if_neg (by unfold adjust_var; omega), hv]
  have h3 : word_exp t1 (data_to_word.ShiftVar (arch_width_bits c.arch_width) .Ror (adjust_var j) 1) =
      some (Word (word_ror u 1)) := by
    have hk : 1 < dimindex α := by rcases hd with he|he <;> omega
    simp only [data_to_word.ShiftVar, ha, if_pos hk, if_true, Nat.one_ne_zero, if_false]
    exact shiftNat .Ror (by rw [word_exp,hj']) hk
  refine ⟨word_ror u 1,?_⟩
  change evaluate (.Seq (.If .Test (adjust_var i) (.Imm 1) (.Assign 1 (.Const 0))
    (.Assign 1 (lenExpr c i))) (.Seq (.Assign 3 (data_to_word.ShiftVar (arch_width_bits c.arch_width)
      .Ror (adjust_var j) 1)) (.If .Lower 3 (.Reg 1) (.Assign (adjust_var d) (.Const 2))
        (.Assign (adjust_var d) (.Const 0)))),t) = _
  rw [seqStep h1, seqStep (assignStep h3), evaluate]
  simp only [get_var_imm,t1,wordProps.get_var_set_var, if_true, show (3 : Nat) ≠ 1 by decide,
    show (1 : Nat) ≠ 3 by decide, if_false, word_cmp, hcmp]
  unfold boolW
  split
  · exact constStep _ 2 _
  · exact constStep _ 0 _

noncomputable def advance (f : Nat → Nat → Prop) := UPDATE 0 (misc.shift_seq 1 (f 0)) f

theorem ptrApp {y : v} {s' : dataSem.state C F}
    (h : do_app (BlockOp .PtrEqual) vs s = Rval (y,s')) :
    ∃ x z n, vs = [x,z] ∧ dataSem.do_cmp s.refs x z = Cmp_val n ∧
       y = Boolv (n = int_of_num 0 ∧ s.ptr_eq_oracle 0 0) ∧
       s' = {prep (BlockOp .PtrEqual) vs s with ptr_eq_oracle := advance s.ptr_eq_oracle} := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at h
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  cases h
  rename_i x xs hx z zs hz _ _ n hn
  exact ⟨_,_,n,rfl,hn,rfl,rfl⟩

theorem ptrWords {i j : Nat} {x y : v} {n : Int}
    (h : state_rel c l1 l2 s t none locs)
    (hi : dataSem.get_var i s.locals = some x) (hj : dataSem.get_var j s.locals = some y)
    (hc : dataSem.do_cmp s.refs x y = Cmp_val n) :
    ∃ a b, get_var (adjust_var i) t = some (Word a) ∧ get_var (adjust_var j) t = some (Word b) ∧
      word_ptr_eq c t.memory t.mdomain t.store a b = (n = int_of_num 0) := by
  obtain ⟨_,_,ha,hma⟩ := readVal h hi
  obtain ⟨_,_,hb,hmb⟩ := readVal h hj
  obtain ⟨a,rfl⟩ := memory_rel_do_cmp_Word _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hma,Or.inl hc⟩
  obtain ⟨b,rfl⟩ := memory_rel_do_cmp_Word _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hmb,Or.inr hc⟩
  obtain ⟨hd,_,_,vs,hm⟩ := envFacts h
  have hv : dataSem.get_vars [i,j] s.locals = some [x,y] := by simp [dataSem.get_vars, hi,hj]
  have hw : get_vars (MAP adjust_var [i,j]) t = some [Word a, Word b] := by simp [get_vars,MAP,ha,hb]
  have hm' := memory_rel_get_vars_IMP _ _ _ s _ _ _ _ t vs _ _ _ ⟨hm,hv,hw⟩
  simp only [ZIP, List.zip_cons_cons, List.zip_nil_left, APPEND, List.cons_append,List.nil_append] at hm'
  exact ⟨a,b,ha,hb,word_ptr_eq_thm _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm',hc,hd⟩⟩

theorem ptrEval {i j : Nat} {x y : v} {n : Int}
    (h : state_rel c l1 l2 s t none locs) (hp : ptr_eq_link c s t)
    (hi : dataSem.get_var i s.locals = some x) (hj : dataSem.get_var j s.locals = some y)
    (hc : dataSem.do_cmp s.refs x y = Cmp_val n) (d : Nat) :
    evaluate (.PtrEq (adjust_var d) (adjust_var i) (adjust_var j) 2 0,t) =
      (none, wordSem.set_var (adjust_var d) (Word (boolW (n = int_of_num 0 ∧ s.ptr_eq_oracle 0 0)))
        {t with ptr_eq_oracle := some (advance s.ptr_eq_oracle)}) := by
  obtain ⟨a,b,ha,hb,he⟩ := ptrWords h hi hj hc
  rw [evaluate, ha, hb, hp.2]
  simp only [hp.1, he, boolW]
  split
  · rw [show (i2w 2 : word α) = n2w 2 from natWord 2]; rfl
  · rw [show (i2w 0 : word α) = n2w 0 from natWord 0]; rfl

theorem oracleRel (h : state_rel c l1 l2 s t none locs) (f : Nat → Nat → Prop) :
    state_rel c l1 l2 {s with ptr_eq_oracle := f} {t with ptr_eq_oracle := some f} none locs := by
  rw [state_rel_thm] at h ⊢
  exact h

theorem ptrShape {ts sp stamp tag : Nat} {xs : List v} {w : word α}
    {vs : List (v × word_loc α)} {refs : spt (bvlSem.ref v)}
    (h : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((v.Block stamp tag xs,Word w)::vs)) (hi : ¬(xs = [] ∧ ¬backend_common.is_exn_tag tag)) :
    ∃ ptr, w = get_addr c ptr (Word (ptr_bits c tag (LENGTH xs))) := by
  obtain ⟨heap,lim,a,sp,sp1,gs,_,hw,_⟩ := h
  rw [word_ml_inv] at hw
  obtain ⟨roots,ha,hr⟩ := hw
  rw [abs_ml_inv] at ha
  have hb := ha.2.2.2.2
  rw [bc_stack_ref_inv] at hb
  obtain ⟨f,tf,_,_,_,_,_,_,_,hv,_⟩ := hb
  cases roots with
  | nil => simp [MAP,LIST_REL] at hr
  | cons p ps =>
    simp only [MAP, List.map_cons, LIST_REL] at hr hv
    have hp := hv.1
    rw [(v_inv_def c 0 refs p f tf heap (n2w 0) tag False stamp xs).2.2.2.2] at hp
    by_cases he : xs = []
    · have ht : backend_common.is_exn_tag tag := Classical.byContradiction (fun hn => hi ⟨he,hn⟩)
      rw [if_pos he, if_pos ht] at hp
      obtain ⟨ptr,rfl,_⟩ := hp
      subst xs
      exact ⟨ptr, (word_loc.Word.inj hr.1).symm⟩
    · rw [if_neg he] at hp
      obtain ⟨ptr,ys,hy,_,rfl,_⟩ := hp
      have hl : LENGTH xs = LENGTH ys := Aux.LIST_REL_length _ _ _ hy
      rw [hl]
      exact ⟨ptr,(word_loc.Word.inj hr.1).symm⟩

theorem maskShrink {n m : Nat} (h : n ≤ m) (w : word α) :
    word_and (all_ones n 0) (word_and (all_ones m 0) w) = word_and (all_ones n 0) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hn := all_ones_bit i n 0 hi
  have hm := all_ones_bit i m 0 hi
  simp only [fcp_index, if_pos hi] at hn hm
  apply Bool.eq_iff_iff.mpr
  simp only [word_and, BitVec.getLsbD_and, Bool.and_eq_true, hn, hm]
  exact ⟨fun e => ⟨e.1,e.2.2⟩, fun e => ⟨e.1,⟨e.1.1,Nat.lt_of_lt_of_le e.1.2 h⟩,e.2⟩⟩

theorem evalMask {i d : Nat} {x : word α} (a b : Int)
    (hg : get_var i t = some (Word x)) :
    evaluate (.Seq (.Assign 1 (.Op .And [.Var i,.Const a]))
      (.If .Equal 1 (.Imm b) (.Assign d (.Const 2)) (.Assign d (.Const 0))), t) =
    (none,wordSem.set_var d (Word (boolW (word_and (i2w a) x = i2w b)))
      (wordSem.set_var 1 (Word (word_and (i2w a) x)) t)) := by
  have he : word_exp t (.Op .And [.Var i,.Const a]) = some (Word (word_and (i2w a) x)) := by
    simp [word_exp,the_words,hg,word_op,word_and,n2w,BitVec.and_comm]
    rw [show -1#(dimindex α) = ~~~0#(dimindex α) by simp [BitVec.not_eq_neg_add], BitVec.not_zero, BitVec.and_allOnes]
  rw [seqStep (assignStep he), ifEq (r := 1) (t := wordSem.set_var 1 (Word (word_and (i2w a) x)) t)
    (x := word_and (i2w a) x) (by simp [wordProps.get_var_set_var])]
  unfold boolW
  split
  · exact constStep _ 2 _
  · exact constStep _ 0 _

theorem maskPtr (k m : Nat) (h : k ≤ m) (w p q : word α)
    (hw : word_and (all_ones m 0) w = word_or p (n2w 1))
    (hp : word_and (all_ones k 0) p = q)
    (ho : word_and (all_ones k 0) (n2w 1) = (n2w 1 : word α)) :
    word_and (all_ones k 0) w = word_or q (n2w 1) := by
  rw [← maskShrink h w,hw]
  unfold word_and word_or at *
  rw [BitVec.and_or_distrib_left,hp,ho]

theorem maskEven {w : word α} (hw : ¬word_bit 0 w) (a p : word α) :
    word_and a w ≠ word_or p (n2w 1) := by
  have he := (Iff.of_eq (word_bit_test_0 w)).mpr hw
  have h0 : (n2w 1 : word α) ≠ n2w 0 := by
    intro h
    have hv := congrArg BitVec.toNat h
    have hd : 1 < 2 ^ dimindex α := by simp [dimindex]; split <;> omega
    simp [n2w, Nat.mod_eq_of_lt hd] at hv
  intro h
  have hh := congrArg (fun x => word_and x (n2w 1)) h
  unfold word_and word_or at *
  simp only [BitVec.and_assoc, BitVec.and_comm w, he, BitVec.and_zero,
    BitVec.and_comm (p ||| _), BitVec.and_or_distrib_left, BitVec.and_self] at hh
  apply h0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh' := congrArg (fun z => BitVec.getLsbD z i) hh
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_zero] at hh' ⊢
  cases h1 : (n2w 1 : word α).getLsbD i <;> simp [h1] at hh' ⊢

theorem maskEval {i : Nat} {x : word α} (d n : Nat) (h : get_var i t = some (Word x))
    (k : Nat) (b : Prop)
    (he : (word_and (all_ones k 0) x = word_or (ptr_bits c 0 n) (n2w 1)) = b) :
    ∃ w, evaluate (.Seq (.Assign 1 (.Op .And [.Var i,.Const (data_to_word.all_ones k 0)]))
      (.If .Equal 1 (.Imm (int_bitwise.int_or (data_to_word.ptr_bits c 0 n) 1))
        (.Assign d (.Const 2)) (.Assign d (.Const 0))), t) =
      (none,wordSem.set_var d (Word (boolW b)) (wordSem.set_var 1 (Word w) t)) := by
  rw [evalMask _ _ h,compiler_all_ones_i2w, data_to_word_memoryProof.i2w_int_or, data_to_word_memoryProof.compiler_ptr_bits_i2w,
    show (i2w 1 : word α) = n2w 1 from natWord 1, he]
  exact ⟨_,rfl⟩

end Aux.M19PartF
