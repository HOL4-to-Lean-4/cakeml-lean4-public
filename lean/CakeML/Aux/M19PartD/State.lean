import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof

noncomputable section
open Classical HOL
open data_to_word (config adjust_var)
open data_to_word_gcProof data_to_word_memoryProof
open data_to_word_assign_commonProof
open dataSem (v)
open wordSem (word_loc Word)
open backendProps (option_le)
open sptree (lookup insert)
namespace Aux.M19PartD

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)}

def roots (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) :=
  join_env_locals s.locals t.locals ++
    ((the_global s.global, FAPPLY t.store stackLang.Globals) :: flat s.stack t.stack)

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem mem (h : state_rel c l1 l2 s t none locs) :
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain (roots s t) := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩
  simpa only [roots, join_env_locals, APPEND, List.nil_append, List.append_assoc,
    List.cons_append] using (show memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((([] ++ join_env_locals s.locals t.locals) ++ [(the_global s.global, FAPPLY t.store stackLang.Globals)]) ++
        flat s.stack t.stack) from hm)

theorem stack_le (x y : Option Nat) : option_le x (OPTION_MAP2 MAX x y) := by
  cases x <;> cases y <;> simp [option_le, OPTION_MAP2, MAX] <;> split <;> omega

def temps (ls ls' : spt (word_loc α)) : Prop :=
  lookup 0 ls' = lookup 0 ls ∧
  (∀ i, lookup (adjust_var i) ls' = lookup (adjust_var i) ls) ∧
  (∀ d : spt v, join_env_locals d ls' = join_env_locals d ls) ∧
  (∀ ns, wordSem.cut_envs (data_to_word.adjust_sets ns) ls' = wordSem.cut_envs (data_to_word.adjust_sets ns) ls)

omit [Nonempty α] in
theorem temps_refl (ls : spt (word_loc α)) : temps ls ls :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Nonempty α] in
theorem temps_add {ls ls' : spt (word_loc α)} (h : temps ls ls') (i : Nat) (w : word_loc α)
    (hi : ODD i) : temps ls (insert i w ls') := by
  have ho : i % 2 = 1 := (Aux.ODD_iff i).mp hi
  refine ⟨?_, fun j => ?_, fun d => (join_env_locals_insert_odd i d w ls' hi).trans (h.2.2.1 d),
    fun ns => (cut_envs_adjust_sets_insert_ODD i ns w ls' hi).trans (h.2.2.2 ns)⟩
  · rw [Aux.lookup_insert, if_neg (by omega), h.1]
  · rw [Aux.lookup_insert, if_neg (by unfold adjust_var; omega), h.2.1]

def stores (st st' : fmap stackLang.store_name (word_loc α)) : Prop :=
  ∀ k, k ≠ stackLang.EndOfHeap → k ≠ stackLang.TriggerGC → FLOOKUP st' k = FLOOKUP st k

omit [Nonempty γ] [Nonempty ffi] in
theorem result_rel (h : state_rel c l1 l2 s t none locs)
    (dest : Nat) (val : v) (w : word_loc α)
    (refs : spt (bvlSem.ref v)) (space : Nat) (stk : Option Nat) (safe : Prop)
    (ls : spt (word_loc α)) (st : fmap stackLang.store_name (word_loc α)) (m : word α → word_loc α)
    (hl : temps t.locals ls) (hst : stores t.store st) (hs : option_le s.stack_max stk)
    (hm : memory_rel c t.be (THE s.tstamps) refs space st m t.mdomain ((val,w) :: roots s t)) :
    state_rel c l1 l2 (dataSem.set_var dest val
      {s with refs := refs, space := space, stack_max := stk, safe_for_space := safe})
      (wordSem.set_var (adjust_var dest) w {t with locals := ls, store := st, memory := m}) none locs := by
  rcases h with ⟨a,b,d,e,f,g,o,i,j,k,gl,z,vars,p,q,r,u,sz,lsz,lim,_⟩
  have hg := hst stackLang.Globals (by simp) (by simp)
  have hf : FAPPLY st stackLang.Globals = FAPPLY t.store stackLang.Globals := by
    unfold FAPPLY
    unfold FLOOKUP at hg
    rw [hg]
  refine ⟨a,b,d,e,f,g,?_,i,j,k,?_,?_,?_,p,q,r,backendProps.option_le_trans _ _ _ ⟨u,hs⟩,sz,lsz,?_,?_⟩
  · simp only [dataSem.set_var, wordSem.set_var, code_oracle_rel]
    rw [hst _ (by simp) (by simp), hst _ (by simp) (by simp),
        hst _ (by simp) (by simp), hst _ (by simp) (by simp)]
    exact o
  · simp only [wordSem.set_var, EVERY, FDOM, IN] at gl ⊢
    unfold FLOOKUP at hg
    rwa [hg]
  · intro _
    change lookup 0 (insert (adjust_var dest) w ls) = _
    rw [Aux.lookup_insert, if_neg (by unfold adjust_var; omega), hl.1]
    exact z rfl
  · intro n
    change IS_SOME (lookup n (insert dest val s.locals)) →
      IS_SOME (lookup (adjust_var n) (insert (adjust_var dest) w ls))
    simp only [Aux.lookup_insert, adjust_var_11, hl.2.1]
    split
    · exact fun _ => by simp [IS_SOME]
    · exact vars n
  · simp only [wordSem.set_var, dataSem.set_var]
    rw [hst _ (by simp) (by simp)]
    exact lim
  · change memory_rel c t.be (THE s.tstamps) refs space st m t.mdomain
      ((([] ++ join_env_locals (insert dest val s.locals) (insert (adjust_var dest) w ls)) ++
        [(the_global s.global, FAPPLY st stackLang.Globals)]) ++ flat s.stack t.stack)
    simp only [List.nil_append, List.append_assoc, List.cons_append, hf]
    apply memory_rel_insert
    change memory_rel _ _ _ _ _ _ _ _ (((val,w) :: join_env_locals s.locals ls) ++ _)
    rw [hl.2.2.1]
    exact hm

theorem two {args : List Nat} {x y : v} (h : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_vars args s.locals = some [x,y]) :
    ∃ a b u w, args = [a,b] ∧ wordSem.get_var (adjust_var a) t = some u ∧
      wordSem.get_var (adjust_var b) t = some w ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((x,u) :: (y,w) :: roots s t) := by
  have pair {β : Type} (xs : List β) (e : xs.length = 2) : ∃ a b, xs = [a,b] := by
    match xs with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at e
  obtain ⟨a,b,rfl⟩ := pair args (get_vars_IMP_LENGTH _ _ _ hv)
  obtain ⟨ws, hw, len⟩ := state_rel_get_vars_IMP _ _ _ _ _ _ _ _ h hv
  obtain ⟨u,w,rfl⟩ := pair ws len.symm
  obtain ⟨hu,hw'⟩ := get_vars_2_IMP _ _ _ _ _ hw
  refine ⟨a,b,u,w,rfl,hu,hw',?_⟩
  have hm := memory_rel_get_vars_IMP_lemma c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain s.locals t
    ((the_global s.global, FAPPLY t.store stackLang.Globals) :: flat s.stack t.stack) _ _ _ ⟨mem h,hv,hw⟩
  simpa only [APPEND, ZIP, List.cons_append, List.nil_append, roots, join_env_locals] using hm

omit [Nonempty γ] [Nonempty ffi] in
theorem header (h : state_rel c l1 l2 s t none locs) (tag : Nat) (ht : tag ≤ 14) :
    ∃ hd, data_to_word.encode_header c tag 1 = some hd := by
  have hm := mem h
  have hw := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  obtain ⟨hn,hl⟩ := memory_rel_len_size _ _ _ _ _ _ _ _ _ hm
  have hg : misc.good_dimindex α := h.2.2.2.2.2.2.2.1
  change c.len_size ≠ 0 at hn
  change c.len_size + 9 < dimindex α at hl
  have hd : 32 ≤ dimindex α := by unfold misc.good_dimindex at hg; omega
  refine ⟨_, if_pos ?_⟩
  rw [hw]
  exact ⟨Nat.lt_of_lt_of_le (show tag < 2^4 by omega)
            (Nat.pow_le_pow_right (by omega) (by omega)),
    Nat.lt_of_lt_of_le (show tag < 2^32 / 16 by omega)
      (Nat.div_le_div_right (Nat.pow_le_pow_right (by omega) hd)),
    Nat.one_lt_two_pow (by omega), Nat.one_lt_two_pow (by omega)⟩

open wordSem (evaluate word_exp get_var set_var)
open wordLang (prog)
omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem seq {p : prog} {t' : wordSem.state α γ ffi} (q : prog)
    (h : evaluate (p,t) = (none,t')) (hc : t'.clock = t.clock) (hd : t'.termdep = t.termdep) :
    evaluate (.Seq p q,t) = evaluate (q,t') := by
  rw [evaluate, h]
  simp only [wordSem.fix_clock, ← hc, ← hd, Nat.min_self, if_true]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem asgn {e : wordLang.exp} {w : word_loc α} (d : Nat) (h : word_exp t e = some w) :
    evaluate (.Assign d e,t) = (none,set_var d w t) := by rw [evaluate,h]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem write {e : wordLang.exp} {a : word α} {d : Nat} {w : word_loc α}
    (h : word_exp t e = some (Word a)) (hv : get_var d t = some w) (hd : t.mdomain a) :
    evaluate (.Store e d,t) = (none,{t with memory := UPDATE a w t.memory}) := by
  rw [evaluate,h,hv]
  simp [wordSem.mem_store,hd]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem iconst (t : wordSem.state α γ ffi) (n : Nat) :
    word_exp t (.Const (Int.ofNat n)) = some (Word (n2w n)) := by
  have hn : Num (Int.ofNat n) = n := by
    have he : ∃ k : Nat, if 0 ≤ Int.ofNat n then Int.ofNat n = (k : Int) else Int.ofNat n = -(k : Int) :=
      ⟨n, by simp⟩
    have h := Classical.epsilon_spec he
    rw [if_pos (show 0 ≤ Int.ofNat n from Int.natCast_nonneg n)] at h
    exact Int.ofNat_inj.mp h.symm
  rw [word_exp, i2w, if_neg (Int.not_lt.mpr (show 0 ≤ Int.ofNat n from Int.natCast_nonneg n)), hn]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem plus {e f : wordLang.exp} {a b : word α}
    (ha : word_exp t e = some (Word a)) (hb : word_exp t f = some (Word b)) :
    word_exp t (.Op .Add [e,f]) = some (Word (word_add a b)) := by
  simp [word_exp, ha, hb, wordSem.the_words, wordSem.word_op, word_add, n2w]

end Aux.M19PartD
