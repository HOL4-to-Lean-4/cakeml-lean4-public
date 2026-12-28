import CakeML.Aux.M19PartE.Block

open Classical HOL wordSem wordLang sptree
open data_to_word (config FromList1_location FromList1_code list_Seq shift_length)
open data_to_word_assign_commonProof (arch_bytes_word arch_bytes_scaled_word get_real_addr_lemma)
open data_to_word_memoryProof (copy_list get_real_addr)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex fromList2)
open stackLang (NextFree)
namespace Aux.M19PartE
noncomputable section

variable {α γ ffi : Type} {s : state α γ ffi} {e : exp} {p : prog} {i : Nat} {a b : word α}

def checked (r : Option (result α) × state α γ ffi) :=
  match r with
  | (res,t) => if bad_fun_return res then (some Error,t) else (res,t)

theorem checked_twice (r : Option (result α) × state α γ ffi) :
    checked (checked r) = checked r := by
  obtain ⟨r,s⟩ := r
  simp only [checked]
  split <;> simp_all [bad_fun_return]

theorem seq (p q : prog) (s : state α γ ffi) :
    evaluate (.Seq p q,s) =
      if (evaluate (p,s)).1 = none then evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate, fix_clock_evaluate]

theorem assignNext {w : word_loc α} (h : word_exp s e = some w) :
    evaluate (.Seq (.Assign i e) p,s) = evaluate (p,set_var i w s) := by
  rw [seq, evaluate, h]
  simp

theorem setNext {w : word_loc α} (h : word_exp s e = some w) :
    evaluate (.Seq (.Set NextFree e) p,s) = evaluate (p,set_store NextFree w s) := by
  rw [seq, evaluate]
  simp [h]

theorem storeNext {w : word_loc α} (h : word_exp s e = some (Word a))
    (hw : get_var i s = some w) (hd : s.mdomain a) :
    evaluate (.Seq (.Store e i) p,s) =
      evaluate (p,{s with memory := UPDATE a w s.memory}) := by
  rw [seq, evaluate]
  simp [h, hw, mem_store, hd]

theorem tailCall {args : List Nat} {xs : List (word_loc α)} {md : backend_common.metadata}
    (hg : get_vars args s = some xs) (hc : lookup i s.code = some (xs.length,p,md))
    (ht : s.clock ≠ 0) :
    evaluate (.Call none (some i) args none,s) =
      checked (evaluate (p,call_env xs (lookup i s.stack_size) (dec_clock s))) := by
  rw [evaluate]
  simp only [hg, bad_dest_args, reduceCtorEq, false_and, if_false, find_code, add_ret_loc,
    hc, if_true, ht, checked]

theorem i2nat (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  rw [i2w, if_neg (show ¬ Int.ofNat n < 0 from Int.not_lt.mpr (Int.ofNat_nonneg n))]
  exact congrArg n2w (numNat n)

theorem constNat (s : state α γ ffi) (n : Nat) :
    word_exp s (.Const (Int.ofNat n)) = some (Word (n2w n)) := by
  rw [word_exp, i2nat]

theorem plus {f : exp} (ha : word_exp s e = some (Word a)) (hb : word_exp s f = some (Word b)) :
    word_exp s (.Op .Add [e,f]) = some (Word (a+b)) := by
  rw [word_exp]
  simp only [List.map_cons, List.map_nil, ha, hb, the_words, word_op, List.foldr, word_add,
    Option.map_some]
  change some (Word (a + (b + 0#(dimindex α)))) = _
  rw [BitVec.add_zero]

theorem minus {f : exp} (ha : word_exp s e = some (Word a)) (hb : word_exp s f = some (Word b)) :
    word_exp s (.Op .Sub [e,f]) = some (Word (a-b)) := by
  rw [word_exp]
  simp only [List.map_cons, List.map_nil, ha, hb, the_words, word_op, Option.map_some]

theorem load (ha : word_exp s e = some (Word a)) (hd : s.mdomain a) :
    word_exp s (.Load e) = some (s.memory a) := by
  rw [word_exp]
  simp [ha, mem_load, hd]

theorem getSet (i j : Nat) (w : word_loc α) (s : state α γ ffi) :
    get_var i (set_var j w s) = if i = j then some w else get_var i s := by
  simp only [get_var, set_var, Aux.lookup_insert]

theorem var {x : word_loc α} (h : get_var i s = some x) :
    word_exp s (.Var i) = some x := by rw [word_exp, h]

theorem maxIdem (x y : Option Nat) : OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) y = OPTION_MAP2 MAX x y := by
  cases x <;> cases y <;> simp [OPTION_MAP2, MAX] <;> split <;> simp_all <;> omega

theorem maxEq : (max : Nat → Nat → Nat) = MAX := by
  funext x y
  unfold MAX
  split <;> omega

theorem get6 (s : state α γ ffi) (a b c d e f : word_loc α) (ss : Option Nat) :
    let r := call_env [a,b,c,d,e,f] ss s
    get_var 0 r = some a ∧ get_var 2 r = some b ∧ get_var 4 r = some c ∧
    get_var 6 r = some d ∧ get_var 8 r = some e ∧ get_var 10 r = some f := by
  simp [get_var, call_env, fromList2, FOLDL, Aux.lookup_insert]

theorem get3 (s : state α γ ffi) (a b c : word_loc α) (ss : Option Nat) :
    let r := call_env [a,b,c] ss s
    get_var 0 r = some a ∧ get_var 2 r = some b ∧ get_var 4 r = some c := by
  simp [get_var, call_env, fromList2, FOLDL, Aux.lookup_insert]

theorem equalZero {q : prog} (h : get_var i s = some (Word a)) :
    evaluate (.If .Equal i (.Imm 0) p q,s) =
      if a = n2w 0 then evaluate (p,s) else evaluate (q,s) := by
  rw [evaluate]
  simp only [h, get_var_imm, show (i2w 0 : word α) = n2w 0 from i2nat 0, word_cmp]
  split <;> simp_all

theorem ret1 {j l1 l2 : Nat} {w : word_loc α}
    (hi : get_var i s = some (Loc l1 l2)) (hj : get_var j s = some w) :
    evaluate (.Return i [j],s) =
      (some (Result (Loc l1 l2) [w]),{s with locals := LN, locals_size := some 0}) := by
  rw [evaluate]
  simp [get_vars, hi, hj, flush_state]

variable [Nonempty α] [Nonempty γ] [Nonempty ffi] {c : config}

theorem byteExp (s : state α γ ffi)
    (hw : arch_width_bits c.arch_width = dimindex α) :
    word_exp s (.Const (Int.ofNat (arch_bytes c.arch_width))) = some (Word bytes_in_word) := by
  rw [constNat, arch_bytes_word c hw]

theorem byteMul (s : state α γ ffi) (n : Nat)
    (hw : arch_width_bits c.arch_width = dimindex α) :
    word_exp s (.Const (Int.ofNat (n * arch_bytes c.arch_width))) =
      some (Word (word_mul (n2w n) bytes_in_word)) := by
  rw [constNat, arch_bytes_scaled_word c n hw]

theorem valNe {n : Nat} (h : n < dimword α) (hn : 0 < n) : (n2w n : word α) ≠ n2w 0 := by
  unfold dimword at h
  rw [Ne, ← BitVec.toNat_inj]
  simp [n2w, Nat.mod_eq_of_lt h, Nat.ne_of_gt hn]

theorem stepSub (k : Nat) : (n2w (2 * (k+1)) : word α) - n2w 2 = n2w (2*k) := by
  rw [Nat.mul_succ, n2w, BitVec.ofNat_add, BitVec.add_sub_cancel]
def copyArgs (l1 l2 k : Nat) (a : word_loc α) (b : word α) (v x : word_loc α) :=
  [Loc l1 l2, Word b, a, Word (n2w (2*k)), v, x]

def enter (i : Nat) (xs : List (word_loc α)) (s : state α γ ffi) :=
  call_env xs (lookup i s.stack_size) (dec_clock s)

def copyRun (c : config) (l1 l2 k : Nat) (a : word_loc α) (b : word α) (v x : word_loc α)
    (r : state α γ ffi) :=
  checked (evaluate (FromList1_code c, enter FromList1_location (copyArgs l1 l2 k a b v x) r))

def peak (s : state α γ ffi) (i : Nat) :=
  OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 HAdd.hAdd (stack_size s.stack) (lookup i s.stack_size))

variable {l1 l2 k : Nat} {v x : word_loc α}

theorem copyZero {a' : word_loc α} (hw : arch_width_bits c.arch_width = dimindex α)
    (hd : s.mdomain b) :
    copyRun c l1 l2 0 a' b v x s =
      (some (Result (Loc l1 l2) [v]),{s with
        locals := LN, locals_size := some 0,
        store := FUPDATE s.store (NextFree, Word (b + bytes_in_word)),
        stack_max := peak s FromList1_location, memory := UPDATE b x s.memory,
        clock := s.clock - 1}) := by
  let r := enter FromList1_location (copyArgs l1 l2 0 a' b v x) s
  obtain ⟨h0,h2,h4,h6,h8,h10⟩ := get6 (dec_clock s) (Loc l1 l2) (Word b) a'
    (Word (n2w (2*0))) v x (lookup FromList1_location s.stack_size)
  change checked (evaluate (FromList1_code c,r)) = _
  change get_var 2 r = _ at h2
  change get_var 10 r = _ at h10
  have h2' : get_var 2 {r with memory := UPDATE b x r.memory} = some (Word b) := h2
  let t := set_var 2 (Word (b + bytes_in_word)) {r with memory := UPDATE b x r.memory}
  have h6' : get_var 6 t = some (Word (n2w 0)) := by
    dsimp only [t]
    rw [getSet,if_neg (by decide)]
    exact h6
  have ht : get_var 2 t = some (Word (b + bytes_in_word)) := by simp [t, getSet]
  simp only [FromList1_code, list_Seq]
  rw [storeNext (var h2) h10 hd, assignNext (plus (var h2') (byteExp _ hw)),
    equalZero h6', if_pos rfl, setNext (var ht)]
  let u := set_store NextFree (Word (b + bytes_in_word)) t
  have hu0 : get_var 0 u = some (Loc l1 l2) := by
    change get_var 0 t = _
    dsimp only [t]
    rw [getSet,if_neg (by decide)]
    exact h0
  have hu8 : get_var 8 u = some v := by
    change get_var 8 t = _
    dsimp only [t]
    rw [getSet,if_neg (by decide)]
    exact h8
  rw [ret1 hu0 hu8]
  simp only [checked, bad_fun_return, if_false, peak, ← maxEq]
  rfl

theorem copySucc {d : word α} {md : backend_common.metadata}
    (hc : lookup FromList1_location s.code = some (6, FromList1_code c, md))
    (hw : arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α) (hg : good_dimindex α)
    (ht : k+1 < s.clock) (hk : 2*(k+1) < dimword α)
    (hr : get_real_addr c s.store a = some d)
    (hd : s.mdomain b) (hd2 : s.mdomain (d + n2w 2 * bytes_in_word))
    (hd1 : s.mdomain (d + bytes_in_word)) :
    let m := UPDATE b x s.memory
    copyRun c l1 l2 (k+1) (Word a) b v x s =
      copyRun c l1 l2 k (m (d + n2w 2 * bytes_in_word)) (b + bytes_in_word) v
        (m (d + bytes_in_word))
        {s with memory := m, clock := s.clock - 1, stack_max := peak s FromList1_location} := by
  let r := enter FromList1_location (copyArgs l1 l2 (k+1) (Word a) b v x) s
  obtain ⟨h0,h2,h4,h6,h8,h10⟩ := get6 (dec_clock s) (Loc l1 l2) (Word b) (Word a)
    (Word (n2w (2*(k+1)))) v x (lookup FromList1_location s.stack_size)
  dsimp only
  change checked (evaluate (FromList1_code c,r)) = _
  change get_var 2 r = _ at h2
  change get_var 10 r = _ at h10
  let m := UPDATE b x s.memory
  let u := {r with memory := m}
  have h2' : get_var 2 u = some (Word b) := h2
  let t := set_var 2 (Word (b + bytes_in_word)) u
  have h6' : get_var 6 t = some (Word (n2w (2*(k+1)))) := by
    dsimp only [t]
    rw [getSet, if_neg (by decide)]
    exact h6
  have h4' : get_var 4 t = some (Word a) := by
    dsimp only [t]
    rw [getSet, if_neg (by decide)]
    exact h4
  have he := get_real_addr_lemma c 4 t a d ⟨hs,hg,hw,h4',hr⟩
  let t1 := set_var 4 (Word d) t
  have g1 : get_var 4 t1 = some (Word d) := by simp [t1, getSet]
  let t2 := set_var 10 (m (d + bytes_in_word)) t1
  have g2 : get_var 4 t2 = some (Word d) := by simp [t2, getSet, g1]
  let t3 := set_var 4 (m (d + n2w 2 * bytes_in_word)) t2
  have g3 : get_var 6 t3 = some (Word (n2w (2*(k+1)))) := by
    simp [t3,t2,t1,getSet,h6']
  let t4 := set_var 6 (Word (n2w (2*k))) t3
  have g0 : get_var 0 u = some (Loc l1 l2) := h0
  have g8 : get_var 8 u = some v := h8
  have ga : get_vars [0,2,4,6,8,10] t4 = some (copyArgs l1 l2 k
      (m (d + n2w 2 * bytes_in_word)) (b + bytes_in_word) v (m (d + bytes_in_word))) := by
    simp [t4,t3,t2,t1,t,get_vars,getSet,g0,g8,copyArgs]
  have gt : t4.clock ≠ 0 := by change s.clock - 1 ≠ 0; omega
  simp only [FromList1_code, list_Seq]
  erw [storeNext (var h2) h10 hd, assignNext (plus (var h2') (byteExp _ hw)),
    equalZero h6', if_neg (valNe hk (by omega)), assignNext he,
    assignNext (load (plus (var g1) (byteExp _ hw)) hd1),
    assignNext (load (plus (var g2) (byteMul _ 2 hw)) hd2),
    assignNext (minus (var g3) (constNat _ 2)), stepSub, tailCall ga hc gt, checked_twice]
  unfold copyRun
  simp only [peak, ← maxEq]
  rfl

theorem copySpec {md : backend_common.metadata} {z : word_loc α} {b1 : word α} {m1 : word α → word_loc α}
    (hc : lookup FromList1_location s.code = some (6, FromList1_code c, md))
    (hw : arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α) (hg : good_dimindex α)
    (ht : k < s.clock) (hk : 2*k < dimword α)
    (h : copy_list c s.store k (z,x,b,s.memory,s.mdomain) = some (b1,m1)) :
    copyRun c l1 l2 k z b v x s =
      (some (Result (Loc l1 l2) [v]),{s with
        locals := LN, locals_size := some 0, store := FUPDATE s.store (NextFree,Word b1),
        stack_max := peak s FromList1_location, memory := m1, clock := s.clock - k - 1}) := by
  induction k generalizing s z x b with
  | zero =>
    rw [copy_list.eq_def] at h
    simp only [if_true] at h
    split at h <;> try contradiction
    cases h
    exact copyZero hw (by assumption)
  | succ k ih =>
    rw [copy_list.eq_def] at h
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i a d hr
    split at h <;> try contradiction
    rename_i hd
    rw [copySucc hc hw hs hg ht hk hr hd.1 hd.2.1 hd.2.2]
    let s' := {s with memory := UPDATE b x s.memory, clock := s.clock - 1,
                       stack_max := peak s FromList1_location}
    have he := ih (s := s') hc (by change k < s.clock - 1; omega) (by omega) h
    change copyRun _ _ _ _ _ _ _ _ s' = _
    rw [he]
    have hclk : s.clock - 1 - k - 1 = s.clock - (k+1) - 1 := by omega
    simp only [s', peak, maxIdem, hclk]

end
end Aux.M19PartE
