import CakeML.Aux.M19PartF.Eval
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Semantics.WordProps

open HOL Classical wordSem wordLang data_to_word_memoryProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
  {t : state α C F} {x y : word α} {p q : prog} {r s : Nat}

open sptree (list_insert domain lookup inter union)
variable {l1 l2 : Nat} {a1 a2 r1 r2 len : word α} {c : config}

def byteRegs := [0,6,8,10,20,40]
noncomputable def names := list_insert byteRegs LN
def cmpCode (i j : Nat) : prog :=
  .If .Equal i (.Reg j) (answer (int_of_num 1))
    (.If .Lower i (.Reg j) (answer (int_of_num 0)) (answer (int_of_num 2)))

def increments : prog :=
  list_Seq [.Assign 20 (.Op .Add [.Var 20, .Const (int_of_num 1)]),
    .Assign 40 (.Op .Add [.Var 40, .Const (int_of_num 1)]),
    .Assign 10 (.Op .Sub [.Var 10, .Const (int_of_num 1)])]

def readBytes : prog :=
  .Seq (.Inst (.Mem .Load8 1 (.Addr 20 (int_of_num 0))))
    (.Seq (.Inst (.Mem .Load8 3 (.Addr 40 (int_of_num 0))))
      (.Seq (.If .Equal 1 (.Reg 3) .Skip (cmpCode 1 3)) increments))

def byteBody (c : config) : prog :=
  .If .Equal 10 (.Imm (int_of_num (arch_bytes c.arch_width))) (cmpCode 6 8) readBytes

noncomputable def byteLoop (c : config) : prog := .Loop names (byteBody c) names

def ByteInv (l1 l2 : Nat) (r1 r2 len a1 a2 : word α) (t : state α C F) : Prop :=
  get_var 0 t = some (Loc l1 l2) ∧ get_var 6 t = some (Word r1) ∧ get_var 8 t = some (Word r2) ∧
  get_var 10 t = some (Word len) ∧ get_var 20 t = some (Word a1) ∧ get_var 40 t = some (Word a2)

def returned (t : state α C F) (l1 l2 : Nat) (z : word α) (ck : Nat) :=
    (some (Result (Loc l1 l2) [Word z]),{t with locals := LN,locals_size := some 0,clock := ck})

noncomputable def cmpW (x y : word α) : word α :=
  word_cmp_res (int_of_num (w2n x)) (int_of_num (w2n y))

theorem cutBytes (h : ByteInv l1 l2 r1 r2 len a1 a2 t) :
    ∃ env, cut_env (names,LN) t.locals = some env ∧
      ByteInv l1 l2 r1 r2 len a1 a2 {t with locals := env} := by
  obtain ⟨h0,h6,h8,h10,h20,h40⟩ := h
  unfold get_var at *
  have hn : ∀ i, domain names i ↔ i ∈ byteRegs := by
    intro i; rw [names,domain_list_insert_thm]
    simp [UNION,LIST_TO_SET,Aux.domain_iff, Aux.lookup_LN]
  have hs : SUBSET (domain names) (domain t.locals) := by
    intro i hi
    rw [hn,byteRegs] at hi
    rw [Aux.domain_iff]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,by assumption⟩
  have he : SUBSET (domain (LN : spt Unit)) (domain t.locals) := by
    simp [SUBSET,Aux.domain_iff,Aux.lookup_LN]
  refine ⟨union (inter t.locals (LN : spt Unit)) (inter t.locals names),?_,?_⟩
  · simp [cut_env,cut_envs,cut_names,hs,he]
  · have keep : ∀ i, i ∈ byteRegs → lookup i (union (inter t.locals (LN : spt Unit))
        (inter t.locals names)) = lookup i t.locals := by
      intro i hi
      obtain ⟨_,hu⟩ := (Aux.domain_iff names i).mp ((hn i).mpr hi)
      simp [Aux.lookup_union,Aux.lookup_inter,Aux.lookup_LN,hu]
    simp only [ByteInv,get_var,keep 0 (by decide),keep 6 (by decide),keep 8 (by decide),
      keep 10 (by decide),keep 20 (by decide),keep 40 (by decide),h0,h6,h8,h10,h20,h40,true_and]

theorem ifRegs (hr : get_var r t = some (Word x)) (hs : get_var s t = some (Word y)) :
    evaluate (.If .Equal r (.Reg s) p q,t) =
      if x = y then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate,hr,get_var_imm,hs]
  simp only [word_cmp]
  split <;> rfl

theorem ifLo (hr : get_var r t = some (Word x)) (hs : get_var s t = some (Word y)) :
    evaluate (.If .Lower r (.Reg s) p q,t) =
      if word_lo x y then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate,hr,get_var_imm,hs]
  simp only [word_cmp]

theorem runCmp (h0 : get_var 0 t = some (Loc l1 l2))
    (hr : get_var r t = some (Word x)) (hs : get_var s t = some (Word y)) :
    evaluate (cmpCode r s,t) = returned t l1 l2 (cmpW x y) t.clock := by
  unfold cmpCode answer
  rw [ifRegs hr hs, ifLo hr hs, evAnswer h0,evAnswer h0,evAnswer h0]
  have he : int_of_num (w2n x) = int_of_num (w2n y) ↔ x = y :=
    Int.ofNat_inj.trans BitVec.toNat_inj
  simp only [cmpW,word_cmp_res,he,int_of_num,Int.ofNat_lt,word_lo]
  split <;> first | rfl | split <;> rfl

theorem evalLoad8 {b : word8} (r : Nat) (hg : get_var s t = some (Word x))
    (hb : mem_load_byte_aux t.memory t.mdomain t.be x = some b) :
    evaluate (.Inst (.Mem .Load8 r (.Addr s (int_of_num 0))),t) =
    (none,set_var r (Word (w2w b)) t) := by
  rw [evaluate,inst]
  have he : word_exp t (.Op .Add [.Var s,.Const (int_of_num 0)]) = some (Word x) := by
    simp only [word_exp,List.map_cons,List.map_nil,natWord,hg,the_words,word_op]
    simp [word_add,n2w]
  rw [he]
  simp only [hb,Option.map_some]

theorem byteInject {u v : word8} (hd : good_dimindex α) (h : u ≠ v) :
    (w2w u : word α) ≠ w2w v := by
  have he : dimindex (Fin 8) ≤ dimindex α := by
    rw [Aux.dimindex_8]; rcases hd with h|h <;> omega
  intro heq
  have h1 : w2n u < 2 ^ dimindex α := Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) he)
  have h2 : w2n v < 2 ^ dimindex α := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) he)
  apply h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat heq
  simp only [w2w,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at this
  exact this

theorem seqResult {r : word α} (h : evaluate (p,t) = returned t l1 l2 r t.clock) :
    evaluate (.Seq p q,t) = returned t l1 l2 r t.clock := by
  rw [evaluate,h]
  simp [returned,wordSem.fix_clock]

theorem runDiff {b1 b2 : word8} (h : ByteInv l1 l2 r1 r2 len a1 a2 t)
    (hb1 : mem_load_byte_aux t.memory t.mdomain t.be a1 = some b1)
    (hb2 : mem_load_byte_aux t.memory t.mdomain t.be a2 = some b2)
    (hd : good_dimindex α) (hne : b1 ≠ b2) :
    evaluate (readBytes,t) = returned t l1 l2 (cmpW (w2w b1) (w2w b2)) t.clock := by
  obtain ⟨h0,_,_,_,h20,h40⟩ := h
  let t1 := set_var 1 (Word (w2w b1)) t
  let t3 := set_var 3 (Word (w2w b2)) t1
  have hg : get_var 40 t1 = some (Word a2) := by simp [t1,wordProps.get_var_set_var,h40]
  have he : evaluate (.If .Equal 1 (.Reg 3) .Skip (cmpCode 1 3),t3) =
      returned t3 l1 l2 (cmpW (w2w b1) (w2w b2)) t3.clock := by
    have h1 : get_var 1 t3 = some (Word (w2w b1)) := by simp [t3,t1,wordProps.get_var_set_var]
    have h3 : get_var 3 t3 = some (Word (w2w b2)) := by simp [t3,wordProps.get_var_set_var]
    rw [ifRegs h1 h3, if_neg (byteInject hd hne)]
    exact runCmp (by simp [t3,t1,wordProps.get_var_set_var,h0]) h1 h3
  unfold readBytes
  rw [seqStep (evalLoad8 1 h20 hb1), seqStep (evalLoad8 3 hg hb2)]
  exact seqResult he

theorem incStep (hx : get_var r t = some (Word x)) :
    evaluate (.Assign r (.Op .Add [.Var r,.Const (int_of_num 1)]),t) =
      (none,set_var r (Word (word_add x (n2w 1))) t) := by
  apply assignStep
  simp only [word_exp,List.map_cons,List.map_nil,hx,natWord,the_words,word_op]
  simp [word_add,n2w]

theorem subStep (hx : get_var r t = some (Word x)) :
    evaluate (.Assign r (.Op .Sub [.Var r,.Const (int_of_num 1)]),t) =
      (none,set_var r (Word (word_sub x (n2w 1))) t) := by
  apply assignStep
  simp only [word_exp,List.map_cons,List.map_nil,hx,natWord,the_words,word_op]
  rfl

theorem runSame {b : word8} (h : ByteInv l1 l2 r1 r2 len a1 a2 t)
    (hb1 : mem_load_byte_aux t.memory t.mdomain t.be a1 = some b)
    (hb2 : mem_load_byte_aux t.memory t.mdomain t.be a2 = some b) :
    ∃ env, evaluate (readBytes,t) = (none,{t with locals := env}) ∧
      ByteInv l1 l2 r1 r2 (word_sub len (n2w 1)) (word_add a1 (n2w 1)) (word_add a2 (n2w 1))
         {t with locals := env} := by
  obtain ⟨h0,h6,h8,h10,h20,h40⟩ := h
  let t1 := set_var 1 (Word (w2w b)) t
  let t3 := set_var 3 (Word (w2w b)) t1
  let t20 := set_var 20 (Word (word_add a1 (n2w 1))) t3
  let t40 := set_var 40 (Word (word_add a2 (n2w 1))) t20
  let t10 := set_var 10 (Word (word_sub len (n2w 1))) t40
  have hg : get_var 40 t1 = some (Word a2) := by simp [t1,wordProps.get_var_set_var,h40]
  have he : evaluate (.If .Equal 1 (.Reg 3) .Skip (cmpCode 1 3),t3) = (none,t3) := by
    have h1 : get_var 1 t3 = some (Word (w2w b)) := by simp [t3,t1,wordProps.get_var_set_var]
    have h3 : get_var 3 t3 = some (Word (w2w b)) := by simp [t3,wordProps.get_var_set_var]
    rw [ifRegs h1 h3, if_pos rfl,evaluate]
  have h20' : get_var 20 t3 = some (Word a1) := by simp [t3,t1,wordProps.get_var_set_var,h20]
  have h40' : get_var 40 t20 = some (Word a2) := by simp [t20,t3,wordProps.get_var_set_var,hg]
  have h10' : get_var 10 t40 = some (Word len) := by
    simp [t40,t20,t3,t1,wordProps.get_var_set_var,h10]
  refine ⟨t10.locals,?_,?_⟩
  · simp only [readBytes,increments,list_Seq]
    rw [seqStep (evalLoad8 1 h20 hb1),seqStep (evalLoad8 3 hg hb2),seqStep he,
        seqStep (incStep h20'),seqStep (incStep h40'),subStep h10']
    rfl
  · change ByteInv _ _ _ _ _ _ _ t10
    simp [ByteInv,t10,t40,t20,t3,t1,wordProps.get_var_set_var,h0,h6,h8]

theorem loopReturn {z : word α} {env : spt (word_loc α)}
    (hc : cut_env (names,LN) t.locals = some env)
    (he : evaluate (byteBody c,{t with locals := env}) =
      returned {t with locals := env} l1 l2 z t.clock) :
    evaluate (byteLoop c,t) = returned t l1 l2 z t.clock := by
  rw [byteLoop,evaluate,hc]
  simp only [he,returned,wordSem.fix_clock,Nat.min_self,cont_loop,if_false,reduceCtorEq,
    Option.some.injEq,exit_loop]

theorem loopNext {env env' : spt (word_loc α)} (hp : 0 < t.clock)
    (hc : cut_env (names,LN) t.locals = some env)
    (he : evaluate (byteBody c,{t with locals := env}) = (none,{t with locals := env'})) :
    evaluate (byteLoop c,t) = evaluate (byteLoop c,dec_clock {t with locals := env'}) := by
  rw [byteLoop,evaluate,hc]
  simp only [he,wordSem.fix_clock,Nat.min_self,cont_loop,if_true,Nat.ne_of_gt hp,if_false]
  <;> rfl

theorem byteCorrect (fuel : Nat)
    (hm : word_str_cmp_loop a1 a2 r1 r2 len t.mdomain t.memory t.be fuel = some (x,y))
    (hf : fuel ≤ t.clock) (hd : good_dimindex α) (hw : arch_width_bits c.arch_width = dimindex α)
    (hin : ByteInv l1 l2 r1 r2 len a1 a2 t) :
    ∃ ck, evaluate (byteLoop c,t) = returned t l1 l2 (cmpW x y) ck ∧ t.clock < fuel + ck := by
  induction fuel generalizing t a1 a2 len with
  | zero => rw [word_str_cmp_loop,if_pos rfl] at hm; contradiction
  | succ fuel ih =>
    obtain ⟨env,hc,hi⟩ := cutBytes hin
    let u := {t with locals := env}
    have he : evaluate (byteBody c,u) =
        if len = bytes_in_word then evaluate (cmpCode 6 8,u) else evaluate (readBytes,u) := by
      rw [byteBody,ifEq hi.2.2.2.1,natWord,arch_bytes_word c hw]
    rw [word_str_cmp_loop,if_neg (Nat.succ_ne_zero _)] at hm
    by_cases hl : len = bytes_in_word
    · rw [if_pos hl] at hm he
      cases hm
      exact ⟨t.clock,loopReturn hc (he.trans (runCmp hi.1 hi.2.1 hi.2.2.1)),by omega⟩
    rw [if_neg hl] at hm he
    cases h1 : mem_load_byte_aux t.memory t.mdomain t.be a1 with
    | none => simp [h1] at hm
    | some b1 =>
      cases h2 : mem_load_byte_aux t.memory t.mdomain t.be a2 with
      | none => simp [h1,h2] at hm
      | some b2 =>
        simp only [h1,h2,Nat.add_sub_cancel] at hm
        by_cases hb : b1 = b2
        · rw [if_pos hb] at hm
          subst b2
          obtain ⟨env',hev,hinv⟩ := runSame hi h1 h2
          rw [loopNext (by omega) hc (env' := env') (he.trans hev)]
          let t' := dec_clock {t with locals := env'}
          have ht : t'.clock = t.clock - 1 := rfl
          obtain ⟨ck,hres,hbound⟩ := ih (t := t') hm (by omega) hinv
          exact ⟨ck,hres,by omega⟩
        · rw [if_neg hb] at hm
          cases hm
          exact ⟨t.clock,loopReturn hc (he.trans (runDiff hi h1 h2 hd hb)),by omega⟩

end Aux.M19PartF
