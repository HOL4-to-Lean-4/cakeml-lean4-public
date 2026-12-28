import CakeML.Aux.M19PartE.Append
open Classical HOL wordSem wordLang
open sptree (lookup inter toAList)
open dataSem (Boolv v do_app get_var)
open closLang (BlockOp TagEq TagLenEq block_op)
open semanticPrimitives (Rval)
open data_to_word (config adjust_var encode_header list_Seq)
open data_to_word_gcProof
open data_to_word_memoryProof
open data_to_word_assign_commonProof (get_real_addr_lemma memory_rel_len_size compiler_tag_mask_i2w)
open backendProps (option_le)
open backend_common (is_exn_tag)
open asm (arch_width_bits)
open misc (good_dimindex)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {s s' : dataSem.state γ ffi} {l1 l2 d i j stamp tag n len : Nat}
  {locs : List (Nat × Nat)} {args : List Nat} {vals xs : List v} {z : v} {w : word α}
  {sp ts : Nat} {refs : spt (bvlSem.ref v)} {vars : List (v × word_loc α)}

def roots (s : dataSem.state γ ffi) (t : state α γ ffi) :=
  APPEND (join_env s.locals (toAList (inter t.locals (adjust_set s.locals))))
    (APPEND [(the_global s.global,FAPPLY t.store stackLang.Globals)] (flat s.stack t.stack))

theorem memRoot (h : state_rel c l1 l2 s t none locs) :
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain (roots s t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := h
  change memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain _ at hm
  simpa only [roots,APPEND,List.nil_append,List.append_assoc] using hm

theorem good (h : state_rel c l1 l2 s t none locs) : good_dimindex α := h.2.2.2.2.2.2.2.1

theorem setBoth (h : state_rel c l1 l2 s t none locs) {u : word_loc α}
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain ((z,u)::roots s t)) :
    state_rel c l1 l2 (dataSem.set_var d z s) (set_var (adjust_var d) u t) none locs := by
  obtain ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ := h
  refine ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,?_,?_,h8,h9,h10,h11,h12,h13,h14,?_⟩
  · intro _
    simp only [set_var, Aux.lookup_insert, if_neg (show 0 ≠ adjust_var d by unfold adjust_var; omega)]
    exact h6 rfl
  · intro k
    simp only [dataSem.set_var, set_var, Aux.lookup_insert]
    by_cases hk : k = d
    · subst k; simp [IS_SOME]
    · rw [if_neg hk, if_neg (show adjust_var k ≠ adjust_var d by unfold adjust_var; omega)]
      exact h7 k
  · have hi := memory_rel_insert c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      z u s.locals t.locals (APPEND [(the_global s.global,FAPPLY t.store stackLang.Globals)] (flat s.stack t.stack))
      d (by simpa only [roots,APPEND,List.append_assoc,List.cons_append,List.nil_append] using hm)
    change memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain _
    simpa only [dataSem.set_var,set_var,APPEND,List.append_assoc,List.nil_append] using hi

def boolWord (b : Prop) : word_loc α := Word (if b then n2w 2 else n2w 0)

theorem setBool (h : state_rel c l1 l2 s t none locs) (b : Prop) :
    state_rel c l1 l2 (dataSem.set_var d (Boolv b) s) (set_var (adjust_var d) (boolWord b) t) none locs :=
  setBoth h (memory_rel_Boolv _ _ _ _ _ _ _ _ _ _ _ ⟨memRoot h,good h,
    fun hb => by simp [boolWord,hb],fun hb => by simp [boolWord,hb]⟩)

theorem getBlock (h : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var i s.locals = some (v.Block stamp tag xs)) :
    ∃ w, wordSem.get_var (adjust_var i) t = some (Word w) ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((v.Block stamp tag xs,Word w)::roots s t) := by
  obtain ⟨w,hw⟩ := state_rel_get_var_Block _ _ _ _ _ _ _ _ _ _ _ ⟨h,hv⟩
  exact ⟨w,hw,memory_rel_get_var_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨memRoot h,hv,hw⟩⟩

theorem stackUpdate (h : state_rel c l1 l2 s t none locs)
    (op : closLang.op) (vals : List v) :
    state_rel c l1 l2 (dataSem.do_stack op vals (dataSem.do_lim_safe s op vals)) t none locs := by
  obtain ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,hm⟩ := h
  exact ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
    backendProps.option_le_trans _ _ _ ⟨h11,lowerMax _ _⟩,h12,h13,h14,hm⟩

theorem getSing (h : dataSem.get_vars args s.locals = some [z]) :
    ∃ i, args = [i] ∧ dataSem.get_var i s.locals = some z := by
  obtain ⟨i,rfl⟩ := data_to_word_assign_commonProof.get_vars_SING _ _ _ h
  refine ⟨i,rfl,?_⟩
  cases he : dataSem.get_var i s.locals <;> simp [dataSem.get_vars,he] at h
  subst_vars
  rfl

def tagOp (n : Nat) : Option Nat → closLang.op
  | none => BlockOp (TagEq n)
  | some len => BlockOp (TagLenEq n len)
def matchesTag (n : Nat) (l : Option Nat) (tag : Nat) (xs : List v) : Prop :=
  match l with
  | none => tag = n
  | some len => tag = n ∧ LENGTH xs = len

theorem tagStart (n : Nat) (l : Option Nat) (s : dataSem.state γ ffi) (vs : List v) :
    do_app (tagOp n l) vs s =
      dataSem.do_app_aux (tagOp n l) vs (dataSem.do_stack (tagOp n l) vs
        (dataSem.do_lim_safe s (tagOp n l) vs)) := by
  cases l <;> simp only [tagOp,do_app,IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, if_false, dataSem.do_space, dataLang.op_space_reset,
    data_space.op_space_req, if_true]

theorem tagInputs {l : Option Nat} {ns : Option (spt Unit)} {s2 : dataSem.state γ ffi}
    (h : state_rel c l1 l2 s t none locs)
    (hn : ¬dataLang.op_requires_names (tagOp n l) = (ns = none))
    (hc : dataSem.cut_state_opt ns s = some s')
    (hv : dataSem.get_vars args s.locals = some vals)
    (ha : do_app (tagOp n l) vals s' = Rval (z,s2)) :
    ∃ i stamp tag xs w, args = [i] ∧ z = Boolv (matchesTag n l tag xs) ∧
      state_rel c l1 l2 s2 t none locs ∧ wordSem.get_var (adjust_var i) t = some (Word w) ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((v.Block stamp tag xs, Word w)::roots s t) := by
  have hn' : ns = none := by
    cases l <;> simp [tagOp,dataLang.op_requires_names,dataLang.op_space_reset] at hn <;> exact hn
  subst ns
  simp [dataSem.cut_state_opt] at hc
  subst s'
  rw [tagStart] at ha
  generalize he : dataSem.do_stack _ _ _ = u at ha
  have hs : state_rel c l1 l2 u t none locs := he ▸ stackUpdate h (tagOp n l) vals
  clear he
  have hx : ∃ stamp tag xs, vals = [v.Block stamp tag xs] ∧
      z = Boolv (matchesTag n l tag xs) ∧ s2 = u := by
    cases l <;> simp only [tagOp,dataSem.do_app_aux] at ha
    all_goals
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      cases ha
      exact ⟨_,_,_,rfl,rfl,rfl⟩
  obtain ⟨stamp,tag,xs,rfl,rfl,rfl⟩ := hx
  obtain ⟨i,rfl,hi⟩ := getSing hv
  obtain ⟨w,hw,hm⟩ := getBlock h hi
  exact ⟨i,stamp,tag,xs,w,rfl,rfl,hs,hw,hm⟩

theorem ptrShape (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
    ((v.Block stamp tag xs,Word w)::vars)) (h : ¬(xs = [] ∧ ¬is_exn_tag tag)) :
    ∃ p, w = get_addr c p (Word (ptr_bits c tag (LENGTH xs))) := by
  obtain ⟨heap,_,_,_,_,_,_,hi,_⟩ := hm
  rw [word_ml_inv] at hi
  obtain ⟨hs,ha,hr⟩ := hi
  rw [abs_ml_inv] at ha
  have hb := ha.2.2.2.2
  rw [bc_stack_ref_inv] at hb
  obtain ⟨f,tf,_,_,_,_,_,_,_,hv,_⟩ := hb
  cases hs with
  | nil => simp [MAP,LIST_REL] at hv
  | cons u us =>
    simp only [MAP,List.map_cons,LIST_REL] at hv hr
    have ht := hr.1
    have hh := hv.1
    rw [v_inv] at hh
    have hv1 := hh 1
    cases hv1 with
    | rule8 => rename_i he; exact False.elim (h ⟨he.1,he.2.1⟩)
    | rule9 he =>
      simp only [word_addr,word_loc.Word.injEq] at ht
      exact ⟨_,ht.symm⟩
    | rule10 =>
      rename_i _ he _ _ _
      simp only [word_addr,word_loc.Word.injEq] at ht
      rw [he (by decide)]
      exact ⟨_,ht.symm⟩

def testResult (c : config) (l1 l2 d : Nat) (s : dataSem.state γ ffi) (t : state α γ ffi)
    (locs : List (Nat × Nat)) (p : prog) (b : Prop) :=
  ∃ r, evaluate (p,t) = (none,r) ∧ state_rel c l1 l2 (dataSem.set_var d (Boolv b) s) r none locs

def boolBranch (i : Nat) (k : Int) (d : Nat) : prog :=
  .If .Equal i (.Imm k) (.Assign (adjust_var d) (.Const 2)) (.Assign (adjust_var d) (.Const 0))

theorem cmpBool {b : Prop} {k : Int} (hs : state_rel c l1 l2 s t none locs)
    (hw : wordSem.get_var i t = some (Word w)) (he : (w = i2w k) = b) :
    testResult c l1 l2 d s t locs (boolBranch i k d) b := by
  refine ⟨_,?_,setBool hs b⟩
  rw [boolBranch,evaluate]
  simp only [hw,get_var_imm,word_cmp,he]
  by_cases h : b
  · rw [if_pos h,evaluate]
    simp only [word_exp, boolWord, if_pos h, show (i2w 2 : word α) = n2w 2 from i2nat 2]
  · rw [if_neg h,evaluate]
    simp only [word_exp, boolWord, if_neg h, show (i2w 0 : word α) = n2w 0 from i2nat 0]

theorem failBool {b : Prop} (hs : state_rel c l1 l2 s t none locs) (h : ¬b) :
    testResult c l1 l2 d s t locs (.Assign (adjust_var d) (.Const 0)) b := by
  refine ⟨_,?_,setBool hs b⟩
  rw [evaluate]
  simp only [word_exp,boolWord,if_neg h, show (i2w 0 : word α) = n2w 0 from i2nat 0]

theorem andExp {a b : word α} {e f : exp}
    (ha : word_exp t e = some (Word a)) (hb : word_exp t f = some (Word b)) :
    word_exp t (.Op .And [e,f]) = some (Word (a &&& b)) := by
  rw [word_exp]
  simp only [List.map_cons,List.map_nil,ha,hb,the_words,word_op,List.foldr,word_and,Option.map_some]
  have h : (n2w 0 : word α) - 1 = BitVec.allOnes (dimindex α) := by
    change 0#(dimindex α) - 1#(dimindex α) = _
    simp [BitVec.neg_one_eq_allOnes]
  rw [h,BitVec.and_allOnes]

theorem shiftedTag {hd : Nat} {e : exp}
    (he : word_exp t e = some (Word (n2w hd)))
    (hh : encode_header c (4*tag) len = some hd)
    (hg : good_dimindex α) (ha : arch_width_bits c.arch_width = dimindex α)
    (hl : c.len_size + 9 < dimindex α) :
    word_exp t (ShiftN .Lsr (.Op .And [e,.Const (data_to_word.tag_mask c)]) 3) =
      some (Word (n2w (2*tag))) := by
  have hmask := compiler_tag_mask_i2w (α := α) c ⟨ha,hl⟩
  have htag := (encode_header_tag_mask_lsr (α := α) c tag len hd
    ⟨hh,hg,ha,by change c.len_size + 2 < dimindex α; omega⟩).2
  have hconst : word_exp t (.Const (data_to_word.tag_mask c)) = some (Word (tag_mask c)) := by
    rw [word_exp,hmask]
  have h3 : 3 < dimindex α := by omega
  have ht : w2n (n2w 3 : word α) = 3 := by
    simp only [w2n,n2w,BitVec.toNat_ofNat]
    rcases hg with hg|hg <;> rw [hg] <;> decide
  rw [ShiftN,word_exp,andExp he hconst,constNat]
  unfold word_and at htag
  simp only [ht,word_sh,if_neg (show ¬(3 ≠ 0 ∧ 3 ≥ dimindex α) by omega),htag,Option.map_some]

theorem scratch {b : Prop} {k : Int} {e : exp} {p : prog} {u : word α}
    (hs : state_rel c l1 l2 s t none locs)
    (he : word_exp t e = some (Word u))
    (hp : ∃ r, evaluate (p,set_var 1 (Word u) t) = (none,r) ∧
      state_rel c l1 l2 s r none locs ∧ wordSem.get_var 1 r = some (Word w))
    (hb : (w = i2w k) = b) :
    testResult c l1 l2 d s t locs
      (.Seq (.Assign 1 e) (.Seq p (boolBranch 1 k d))) b := by
  obtain ⟨r,hr,hrel,hw⟩ := hp
  obtain ⟨r',he',h'⟩ := cmpBool (d := d) hrel hw hb
  refine ⟨_,?_,h'⟩
  rw [assignNext he,seq,hr,if_pos rfl]
  exact he'

theorem scratchRel (hs : state_rel c l1 l2 s t none locs) (u : word α) :
    state_rel c l1 l2 s (set_var 1 (Word u) t) none locs :=
  (state_rel_insert_1 _ _ _ _ _ _ _ _).mpr hs

theorem scratchVar (hw : wordSem.get_var (adjust_var i) t = some (Word w)) (u : word α) :
    wordSem.get_var (adjust_var i) (set_var 1 (Word u) t) = some (Word w) := by
  rw [getSet,if_neg (show adjust_var i ≠ 1 by unfold adjust_var; omega),hw]

theorem branchRead {u y : word α} {e : exp}
    (hs : state_rel c l1 l2 s t none locs)
    (hw : wordSem.get_var (adjust_var i) t = some (Word w))
    (he : if w &&& n2w 1 = n2w 0 then y = u else
      word_exp (set_var 1 (Word u) t) e = some (Word y)) :
    ∃ r, evaluate (.If .Test (adjust_var i) (.Imm 1) .Skip (.Assign 1 e),set_var 1 (Word u) t) =
      (none,r) ∧ state_rel c l1 l2 s r none locs ∧ wordSem.get_var 1 r = some (Word y) := by
  rw [testOne (scratchVar hw u)]
  split at he
  · rename_i h
    rw [if_pos h,evaluate,he]
    exact ⟨_,rfl,scratchRel hs u,by simp [getSet]⟩
  · rename_i h
    rw [if_neg h,evaluate,he]
    exact ⟨_,rfl,scratchRel (scratchRel hs u) y,by simp [getSet]⟩

theorem readActual (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
    ((v.Block stamp tag xs,Word w)::vars)) (hg : good_dimindex α)
    (hw : wordSem.get_var (adjust_var i) t = some (Word w)) (u : word α) :
    if w &&& n2w 1 = n2w 0 then xs = [] ∧ ¬is_exn_tag tag ∧ w = n2w (2*tag)
    else ∃ hd, encode_header c (4*tag) (LENGTH xs) = some hd ∧
      word_exp (set_var 1 (Word u) t) (.Load (data_to_word.real_addr c (adjust_var i))) = some (Word (n2w hd)) := by
  obtain ⟨_,he,h⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
  cases he
  have ht : (w &&& n2w 1 = n2w 0) = ¬word_bit 0 w := by
    rw [BitVec.and_comm,data_to_word_assign_commonProof.word_bit_test_0]
  split at h
  · rename_i hnil
    rw [if_pos (by rw [ht]; simp [word_bit,h.2.1])]
    exact ⟨hnil.1,hnil.2,h.1⟩
  · obtain ⟨a,x,hd,hbit,_,_,hr,hx,hdm,_,_,hh,rfl,_⟩ := h
    rw [if_neg (by rw [ht]; simp [word_bit,hbit])]
    obtain ⟨h1,h2⟩ := widths hm
    have hx' := get_real_addr_lemma c (adjust_var i) (set_var 1 (Word u) t) w a
      ⟨h1,hg,h2,scratchVar hw u,hr⟩
    exact ⟨hd,hh,(load hx' hdm).trans (congrArg some hx)⟩

theorem tagCompare (hs : state_rel c l1 l2 s t none locs)
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((v.Block stamp tag xs,Word w)::vars))
    (hw : wordSem.get_var (adjust_var i) t = some (Word w))
    (secn l n d : Nat) (ns : Option (spt Unit)) :
    testResult c l1 l2 d s t locs (data_to_word.assign_TagEq c secn l d ns n i).1 (tag = n) := by
  have hg := good hs
  have ha := (widths hm).2
  have hl : c.len_size + 9 < dimindex α := (memory_rel_len_size _ _ _ _ _ _ _ _ _ hm).2
  have ht := memory_rel_tag_limit _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
  unfold data_to_word.assign_TagEq
  rw [ha]
  split
  · rename_i hn
    have he : ((n2w (2*tag) : word α) = i2w (Int.ofNat (2*n))) = (tag = n) := by
      rw [i2nat,← BitVec.toNat_inj]
      unfold dimword at ht
      simp only [n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 2*tag < 2^dimindex α by omega),
        Nat.mod_eq_of_lt (show 2*n < 2^dimindex α by omega)]
      apply propext
      omega
    apply scratch (w := n2w (2*tag)) (k := Int.ofNat (2*n)) hs (var hw) _ he
    apply branchRead hs hw
    have h := readActual hm hg hw w
    split at h
    · rw [if_pos (by assumption)]
      exact h.2.2.symm
    · rw [if_neg (by assumption)]
      obtain ⟨hd,hh,hr⟩ := h
      exact shiftedTag hr hh hg ha hl
  · rename_i hn
    apply failBool hs
    unfold dimword at ht
    omega

theorem headerCompare {hd : Nat}
    (hs : state_rel c l1 l2 s t none locs)
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((v.Block stamp tag xs,Word w)::vars))
    (hw : wordSem.get_var (adjust_var i) t = some (Word w))
    (hn : ¬(len = 0 ∧ ¬is_exn_tag n))
    (hh : encode_header c (4*n) len = some hd)
    (hne : (n2w hd : word α) ≠ n2w 0) :
    testResult c l1 l2 d s t locs
      (.Seq (.Assign 1 (.Const 0)) (.Seq (.If .Test (adjust_var i) (.Imm 1) .Skip
        (.Assign 1 (.Load (data_to_word.real_addr c (adjust_var i)))))
        (boolBranch 1 (Int.ofNat hd) d))) (tag = n ∧ LENGTH xs = len) := by
  have h := readActual hm (good hs) hw (n2w 0)
  have he : word_exp t (.Const 0) = some (Word (n2w 0)) := constNat t 0
  split at h
  · rename_i ht
    apply scratch (w := n2w 0) hs he
    · apply branchRead hs hw
      rw [if_pos ht]
    · rw [i2nat]
      apply propext
      exact ⟨fun eq => (hne eq.symm).elim,fun he => (hn ⟨by rw [← he.2,h.1];rfl,he.1 ▸ h.2.1⟩).elim⟩
  · rename_i ht
    obtain ⟨hd',hh',hr⟩ := h
    apply scratch (w := n2w hd') hs he
    · apply branchRead hs hw
      rw [if_neg ht]
      exact hr
    · have ha := (widths hm).2
      have hl : c.len_size + 9 < dimindex α := (memory_rel_len_size _ _ _ _ _ _ _ _ _ hm).2
      rw [i2nat,encode_header_word_eq c _ _ _ _ _ _ ⟨hh',hh,
        by change c.len_size + 2 < arch_width_bits c.arch_width; omega,ha⟩]
      apply propext
      omega

theorem compactCompare (hs : state_rel c l1 l2 s t none locs)
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((v.Block stamp tag xs,Word w)::vars))
    (hw : wordSem.get_var (adjust_var i) t = some (Word w))
    (hn : ¬(len = 0 ∧ ¬is_exn_tag n))
    (hmask : ∀ p, (word_and (all_ones (c.len_bits+(c.tag_bits+1)) 0)
      (get_addr c p (Word (ptr_bits c tag (LENGTH xs)))) : word α) =
      word_or (ptr_bits c tag (LENGTH xs)) (n2w 1))
    (heq : ((word_or (ptr_bits c tag (LENGTH xs)) (n2w 1) : word α) =
      word_or (ptr_bits c n len) (n2w 1)) = (tag = n ∧ LENGTH xs = len)) :
    testResult c l1 l2 d s t locs
      (.Seq (.Assign 1 (.Op .And [.Var (adjust_var i),.Const (data_to_word.all_ones
        (data_to_word.small_shift_length c) 0)]))
        (boolBranch 1 (int_bitwise.int_or (data_to_word.ptr_bits c n len) 1) d)) (tag = n ∧ LENGTH xs = len) := by
  let mask : word α := all_ones (data_to_word.small_shift_length c) 0
  have hmask' : word_exp t (.Const (data_to_word.all_ones (data_to_word.small_shift_length c) 0)) =
      some (Word mask) := by rw [word_exp,compiler_all_ones_i2w]
  have hc : ((w &&& mask) = i2w (int_bitwise.int_or (data_to_word.ptr_bits c n len) 1)) =
      (tag = n ∧ LENGTH xs = len) := by
    rw [i2w_int_or,compiler_ptr_bits_i2w,show (i2w 1 : word α) = n2w 1 from i2nat 1]
    by_cases h : xs = [] ∧ ¬is_exn_tag tag
    · obtain ⟨_,he,hv⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,good hs⟩
      cases he
      rw [if_pos h] at hv
      have h0 : 0 < dimindex α := by rcases good hs with g|g <;> omega
      have hbit := hv.2.1
      simp only [fcp_index,if_pos h0] at hbit
      apply propext
      constructor
      · intro he
        have hh := congrArg (fun b : word α => b.getLsbD 0) he
        simp only [word_or, BitVec.getLsbD_and, BitVec.getLsbD_or,n2w,
          BitVec.getLsbD_ofNat,h0,decide_true] at hh
        have : w.getLsbD 0 = false := by exact Bool.eq_false_iff.mpr hbit
        rw [this] at hh
        simp at hh
      · rintro ⟨rfl,rfl⟩
        exact (hn ⟨by rw [h.1];rfl,h.2⟩).elim
    · obtain ⟨p,rfl⟩ := ptrShape hm h
      rw [BitVec.and_comm]
      have hlen : data_to_word.small_shift_length c = c.len_bits+(c.tag_bits+1) := by
        unfold data_to_word.small_shift_length
        omega
      dsimp only [mask]
      unfold word_and at hmask
      rw [hlen, hmask p]
      exact heq
  have hy := andExp (var hw) hmask'
  have hreg : wordSem.get_var 1 (set_var 1 (Word (w &&& mask)) t) = some (Word (w &&& mask)) := by
    simp [getSet]
  obtain ⟨r,hr,hrel⟩ := cmpBool (d := d) (scratchRel hs _) hreg hc
  exact ⟨r,(assignNext hy).trans hr,hrel⟩

theorem tagLenCompare (hs : state_rel c l1 l2 s t none locs)
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((v.Block stamp tag xs,Word w)::vars))
    (hw : wordSem.get_var (adjust_var i) t = some (Word w))
    (secn l n len d : Nat) (ns : Option (spt Unit))
    (hmask : ∀ p, (word_and (all_ones (c.len_bits+(c.tag_bits+1)) 0)
      (get_addr c p (Word (ptr_bits c tag (LENGTH xs)))) : word α) =
      word_or (ptr_bits c tag (LENGTH xs)) (n2w 1))
    (heq : n < 2^c.tag_bits-1 ∧ len < 2^c.len_bits-1 ∧ c.len_bits+c.tag_bits < dimindex α →
      ((word_or (ptr_bits c tag (LENGTH xs)) (n2w 1) : word α) =
      word_or (ptr_bits c n len) (n2w 1)) = (tag = n ∧ LENGTH xs = len))
    (hne : ∀ hd, encode_header c (4*n) len = some hd ∧ c.len_size < arch_width_bits c.arch_width →
      (n2w hd : word α) ≠ n2w 0) :
    testResult c l1 l2 d s t locs (data_to_word.assign_TagLenEq c secn l d ns n len i).1
      (tag = n ∧ LENGTH xs = len) := by
  have hg := good hs
  obtain ⟨hshift,ha⟩ := widths hm
  have hl : c.len_size + 9 < dimindex α := (memory_rel_len_size _ _ _ _ _ _ _ _ _ hm).2
  unfold data_to_word.assign_TagLenEq
  split
  · rename_i hn
    rw [ha]
    split
    · rename_i hlt
      obtain ⟨_,he,hb⟩ := memory_rel_test_nil_eq _ _ _ _ _ _ _ _ _ _ _ _ _ n ⟨hm,hlt,hn.2,hg⟩
      cases he
      apply cmpBool (k := Int.ofNat (2*n)) hs hw
      rw [i2nat,hb,hn.1]
      simp [LENGTH]
    · have ht := memory_rel_tag_limit _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
      apply failBool hs
      unfold dimword at ht
      omega
  · rename_i hn
    split
    · rename_i hl'
      unfold data_to_word.shift_length at hshift
      exact compactCompare hs hm hw hn hmask (heq ⟨hl'.1,hl'.2,by omega⟩)
    · split
      · rename_i hnone
        apply failBool hs
        rintro ⟨rfl,rfl⟩
        obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := memory_rel_Block_header _ _ _ _ _ _ _ _ _ _ _ _ _
          ⟨hm,hg,fun he => hn ⟨by rw [he.1];rfl,he.2⟩⟩
        rw [hnone] at hh
        contradiction
      · rename_i hd hh
        exact headerCompare hs hm hw hn hh (hne hd ⟨hh,by omega⟩)

end
end Aux.M19PartE
