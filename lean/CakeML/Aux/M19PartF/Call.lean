import CakeML.Aux.M19PartF.Const
import CakeML.Aux.M19PartF.Byte
import CakeML.Compiler.Backend.Proofs.DataToWordAssignBlockProofDefs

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

abbrev plus := OPTION_MAP2 (HAdd.hAdd : Nat → Nat → Nat)
abbrev cap := OPTION_MAP2 MAX

theorem transLe {m n k : Option Nat} (h : option_le m n) (h' : option_le n k) :
    option_le m k := by
  cases m <;> cases n <;> cases k <;> simp_all [option_le] <;> omega

theorem capLe {m n k : Option Nat} (h : option_le m k) (h' : option_le n k) :
    option_le (cap m n) k := by
  cases m <;> cases n <;> cases k <;> simp_all [option_le,cap,OPTION_MAP2,MAX] <;> split <;> omega

theorem leftLe (m n : Option Nat) : option_le m (cap m n) := by
  cases m <;> cases n <;> simp [option_le,cap,OPTION_MAP2,MAX] <;> split <;> omega

theorem rightLe (m n : Option Nat) : option_le n (cap m n) := by
  cases m <;> cases n <;> simp [option_le,cap,OPTION_MAP2,MAX] <;> split <;> omega

theorem addLe {m n : Option Nat} (h : option_le m n) (k : Option Nat) :
    option_le (plus k m) (plus k n) := by
  cases m <;> cases n <;> cases k <;> simp_all [option_le,plus,OPTION_MAP2] <;> omega

theorem addCom (m n : Option Nat) : plus m n = plus n m := by
  cases m <;> cases n <;> simp [plus,OPTION_MAP2,Nat.add_comm]

theorem addAssoc (m n k : Option Nat) : plus (plus m n) k = plus m (plus n k) := by
  cases m <;> cases n <;> cases k <;> simp [plus,OPTION_MAP2,Nat.add_assoc]

theorem addLeftLe (m n : Option Nat) : option_le m (plus m n) := by
  cases m <;> cases n <;> simp [plus,OPTION_MAP2,option_le]

theorem capMax : OPTION_MAP2 (max : Nat → Nat → Nat) = cap := by
  funext a b
  cases a <;> cases b <;> simp [OPTION_MAP2,cap,MAX] <;> split <;> omega

noncomputable abbrev budget (t : state α C F) (d : Nat) :=
  plus (stack_size t.stack) (eq_code_stack_max (d+1) t.stack_size)

noncomputable def largest (sz : spt Nat) :=
  cap (lookup Equal_location sz) (cap (lookup Equal1_location sz)
    (cap (lookup Compare_location sz) (lookup Compare1_location sz)))

theorem oneLe (sz : spt Nat) (d : Nat) : option_le (largest sz) (eq_code_stack_max (d+1) sz) := by
  change option_le (largest sz) (OPTION_MAP ((d+1) * ·) (largest sz))
  cases largest sz <;> simp [OPTION_MAP,option_le,Nat.succ_mul]

theorem eqFrameLe (sz : spt Nat) (d : Nat) :
    option_le (lookup Equal_location sz) (eq_code_stack_max (d+1) sz) :=
  transLe (leftLe _ _) (oneLe sz d)

def Done (t : state α C F) (l1 l2 : Nat) (z : word α) (ck : Nat) (B : Option Nat) (p : wordLang.prog) :=
  ∃ k perm sm, evaluate (p,t) =
    (some (Result (Loc l1 l2) [Word z]),{t with locals := LN,locals_size := some 0,clock := k, permute := perm,stack_max := sm}) ∧ option_le sm B ∧ ck ≤ k

noncomputable def enter (t : state α C F) (env : spt (word_loc α) × spt (word_loc α))
    (l1 l2 : Nat) (x y : word α) :=
  call_env [Loc l1 l2,Word x,Word y] (lookup Equal_location t.stack_size)
    (push_env env none (dec_clock t))

theorem enterStack (env : spt (word_loc α) × spt (word_loc α)) :
    stack_size (enter t env l1 l2 x y).stack = plus (stack_size t.stack) t.locals_size := by
  rw [addCom]
  change stack_size (.StackFrame t.locals_size _ _ none :: t.stack) = _
  change (match t.locals_size,stack_size t.stack with
    | some a,some b => some (a+b)
    | _,_ => none) = _
  cases t.locals_size <;> cases stack_size t.stack <;> rfl

theorem enterMax (env : spt (word_loc α) × spt (word_loc α)) :
    (enter t env l1 l2 x y).stack_max =
      cap (cap t.stack_max (plus (stack_size t.stack) t.locals_size))
        (plus (plus (stack_size t.stack) t.locals_size) (lookup Equal_location t.stack_size)) := by
  have hs := enterStack (t := t) (x := x) (y := y) (l1 := l1) (l2 := l2) env
  change stack_size (push_env env none (dec_clock t)).stack = _ at hs
  unfold enter call_env
  simp only [hs,capMax]
  change cap (OPTION_MAP2 max t.stack_max (stack_size (push_env env none (dec_clock t)).stack)) _ = _
  rw [hs,capMax]

theorem envRestore (env : spt (word_loc α) × spt (word_loc α)) (ns : wordLang.cutsets)
    (h : cut_envs ns t.locals = some env) :
    sptree.fromAList (env_to_list env.2 t.permute).1 = env.2 ∧
    sptree.fromAList (sptree.toAList env.1) = env.1 := by
  obtain ⟨a,b⟩ := cut_envs_wf ns t.locals env.1 env.2 h
  constructor
  · apply IMP_spt_eq
    refine ⟨Aux.M12PartC.wf_fromAList _,b,fun i => ?_⟩
    rw [Aux.lookup_fromAList]
    exact (wordProps.env_to_list_lookup_equiv env.2 t.permute _ _ rfl).1 i
  · apply IMP_spt_eq
    refine ⟨Aux.M12PartC.wf_fromAList _,a,fun i => ?_⟩
    rw [Aux.lookup_fromAList,Aux.M12PartC.alookup_toAList]

theorem fixEval (p : wordLang.prog) (t : state α C F) :
    wordSem.fix_clock t (evaluate (p,t)) = evaluate (p,t) := by
  cases h : evaluate (p,t) with
  | mk r u =>
    obtain ⟨hc,hd⟩ := evaluate_clock p t r u h
    simp only [wordSem.fix_clock,Nat.min_eq_right hc,← hd]

theorem evalCall {ns : wordLang.cutsets} {env : spt (word_loc α) × spt (word_loc α)}
    {md : backend_common.metadata} {d : Nat}
    (hcode : lookup Equal_location t.code = some (3,Equal_code c,md))
    (hg : get_vars [1,3] t = some [Word x,Word y])
    (hne : domain ns.1 ≠ EMPTY) (hc : cut_envs ns t.locals = some env)
    (hclk : t.clock ≠ 0)
    (he : Done (enter t env l1 l2 x y) l1 l2 z ck B (Equal_code c)) :
    ∃ k perm sm, evaluate (.Call (some ([d],ns,.Skip,l1,l2)) (some Equal_location) [1,3] none,t) =
      (none,set_var d (Word z) {t with locals := sptree.union env.2 env.1,clock := k,permute := perm,stack_max := sm}) ∧
      option_le sm B ∧ ck ≤ k ∧ k ≤ t.clock := by
  obtain ⟨k,perm,sm,hev,hl,hk⟩ := he
  have ht : k ≤ t.clock - 1 := (evaluate_clock _ _ _ _ hev).1
  refine ⟨k,perm,sm,?_,hl,hk,by omega⟩
  have hu : domain (sptree.union env.2 env.1) = UNION (domain env.1) (domain env.2) := by
    funext i
    exact propext ((Aux.M12PartC.domain_union ..).trans or_comm)
  have hall : ALL_DISTINCT [d] := by simp [ALL_DISTINCT,MEM]
  have ha : ¬bad_dest_args (some Equal_location) [1,3] := by simp [bad_dest_args]
  have hr := envRestore env ns hc
  have hefix := (fixEval _ _).trans hev
  unfold enter at hefix
  rw [evaluate,hg]
  simp only [ha,if_false,add_ret_loc,find_code,hcode,List.length_cons,List.length_nil,if_true,
    hne,hall,not_true_eq_false,or_self,hc,hclk,hefix, Nat.reduceAdd]
  rw [hefix]
  simp only [call_env,push_env,dec_clock,pop_env,hr.1,hr.2,hu,if_true,if_false,
    List.length_cons,List.length_nil,ne_eq,not_true_eq_false,or_self]
  simp only [Option.map_none,hr.1,hr.2,hu,if_true]
  rw [evaluate]
  <;> rfl
def Setup (c : config) (t : state α C F) : Prop :=
  c.be = t.be ∧ c.len_size + 9 < dimindex α ∧ arch_width_bits c.arch_width = dimindex α ∧
  shift_length c < dimindex α ∧
  (∃ md,lookup Equal_location t.code = some (3,Equal_code c,md)) ∧
  (∃ md,lookup Equal1_location t.code = some (4,Equal1_code c,md)) ∧
  (∃ md,lookup Compare_location t.code = some (3,Compare_code c,md)) ∧
  (∃ md,lookup Compare1_location t.code = some (4,Compare1_code c,md)) ∧
  c.len_size ≠ 0 ∧ c.len_size < dimindex α ∧ good_dimindex α

theorem enterSetup {env : spt (word_loc α) × spt (word_loc α)} (h : Setup c t) :
    Setup c (enter t env l1 l2 x y) := h

theorem enterRegs (env : spt (word_loc α) × spt (word_loc α)) :
    let u := enter t env l1 l2 x y
    get_var 0 u = some (Loc l1 l2) ∧ get_var 2 u = some (Word x) ∧ get_var 4 u = some (Word y) := by
  simp [get_var,enter,call_env,misc.fromList2,FOLDL,Aux.lookup_insert]

def EqSpec (c : config) (t : state α C F) (l1 l2 l wck : Nat) (x y z : word α) (k k' : Nat) :=
  word_eq c t.store t.mdomain t.memory l wck x y = some (z,k,k') →
  Setup c t → l ≤ t.clock → t.locals_size = lookup Equal_location t.stack_size →
  get_var 0 t = some (Loc l1 l2) → get_var 2 t = some (Word x) → get_var 4 t = some (Word y) →
  Done t l1 l2 z k (cap t.stack_max (budget t wck)) (Equal_code c)

theorem enterDone {env : spt (word_loc α) × spt (word_loc α)} {l k k' : Nat}
    (spec : EqSpec c (enter t env l1 l2 x y) l1 l2 l wck x y z k k')
    (he : word_eq c t.store t.mdomain t.memory l wck x y = some (z,k,k'))
    (h : Setup c t) (hl : l ≤ t.clock - 1) (ht : option_le t.stack_max B)
    (hb : option_le (plus (plus (stack_size t.stack) t.locals_size)
      (eq_code_stack_max (wck+1) t.stack_size)) B) :
    Done (enter t env l1 l2 x y) l1 l2 z k B (Equal_code c) := by
  obtain ⟨h0,h2,h4⟩ := enterRegs (t := t) (l1 := l1) (l2 := l2) (x := x) (y := y) env
  obtain ⟨ck,perm,sm,hev,hsm,hck⟩ := spec he (enterSetup h) hl rfl h0 h2 h4
  refine ⟨_,_,_,hev,transLe hsm (capLe ?_ ?_),hck⟩
  · rw [enterMax]
    exact capLe (capLe ht (transLe (addLeftLe _ _) hb))
      (transLe (addLe (eqFrameLe _ _) _) hb)
  · unfold budget
    rw [enterStack]
    exact hb

theorem evalAnd {i j d : Nat} (hi : get_var i t = some (Word x)) (hj : get_var j t = some (Word y)) :
    evaluate (.Assign d (.Op .And [.Var i,.Var j]),t) = (none,set_var d (Word (word_and x y)) t) := by
  apply assignStep
  simp [word_exp,the_words,hi,hj,word_op,word_and,n2w,BitVec.neg_one_eq_allOnes]

theorem bitAnd (x y : word α) : word_bit 0 (word_and x y) ↔ word_bit 0 x ∧ word_bit 0 y := by
  have hd : 0 < dimindex α := by unfold dimindex;split <;> omega
  simp [word_bit,fcp_index,hd,word_and]

end Aux.M19PartF
