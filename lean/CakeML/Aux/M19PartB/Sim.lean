import CakeML.Aux.M19PartB.Op

open Classical
noncomputable section
namespace Aux.M19PartB
open HOL data_to_word_memoryProof data_to_word_gcProof data_to_word_assign_commonProof
open data_to_word (adjust_var config shift_length small_int)
open wordSem (word_loc Word evaluate get_var set_var word_exp)
open dataSem (v)
open closLang (WordOp)
open stackLang (NextFree Globals HeapLength)
open sptree (lookup)
open misc (good_dimindex)
open asm (arch_width_bits)
open backendProps (option_le)
open semanticPrimitives (Rval)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
variable {c : config} {l1 l2 dest : Nat} {s s2 : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)} {op : closLang.word_op} {xs : List v} {val : v} {k : Nat}

def rest (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) : List (v × word_loc α) :=
  (the_global s.global, FAPPLY t.store Globals) :: flat s.stack t.stack

def mem (c : config) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (sp : Nat)
    (xs : List (v × word_loc α)) :=
  memory_rel c t.be (THE s.tstamps) s.refs sp t.store t.memory t.mdomain xs

def roots (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) :=
  join_env_locals s.locals t.locals ++ rest s t

def after (s s2 : dataSem.state γ ffi) (k : Nat) :=
  ∃ mx sf, s2 = {s with space := s.space - k, stack_max := mx, safe_for_space := sf} ∧
    option_le s.stack_max mx

def result (c : config) (l1 l2 : Nat) (s2 : dataSem.state γ ffi) (t : wordSem.state α γ ffi)
    (locs : List (Nat × Nat)) (dest : Nat) (val : v) (p : wordLang.prog) :=
  ∃ q r, evaluate (p,t) = (q,r) ∧
    (q = some wordSem.NotEnoughSpace → r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
      (¬c.gc_kind = data_to_word.None → ¬s2.safe_for_space)) ∧
    (¬q = some wordSem.NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest val s2) r none locs ∧ q = none)

theorem trans {a b c : Option Nat} (h : option_le a b) (g : option_le b c) : option_le a c := by
  cases a <;> cases b <;> cases c <;> simp_all [option_le] <;> omega

theorem max_bound (a b : Option Nat) : option_le a (OPTION_MAP2 MAX a b) := by
  cases a <;> cases b <;> simp [option_le, OPTION_MAP2, MAX] <;> split <;> omega

theorem prepare {names : Option (spt Unit)} {x : dataSem.state γ ffi}
    (hn : ¬dataLang.op_requires_names (WordOp op) = (names = none))
    (hc : dataSem.cut_state_opt names s = some x)
    (hd : dataSem.do_app (WordOp op) xs x = Rval (val,s2))
    (hk : data_space.op_space_req (WordOp op) (LENGTH xs) = k) :
    names = none ∧ dataSem.do_word_app op xs = some val ∧ k ≤ s.space ∧ after s s2 k ∧
    (s2.safe_for_space → dataSem.lim_safe s.limits (WordOp op) xs) := by
  have h : names = none := by
    apply Classical.byContradiction
    intro h
    exact hn (by simp [dataLang.op_requires_names, dataLang.op_space_reset, h])
  subst names
  simp [dataSem.cut_state_opt] at hc
  subst x
  have he : dataSem.do_space (WordOp op) xs s =
      if s.space < k then none else some {s with space := s.space - k} := by
    simp only [dataSem.do_space, dataLang.op_space_reset, if_false, hk, dataSem.consume_space]
    split
    · rename_i hz
      simp [hz]
    · rfl
  simp only [dataSem.do_app, show WordOp op ≠ closLang.Install by simp, ↓reduceIte,
    show ¬IN (WordOp op) (LIST_TO_SET [closLang.IntOp closLang.Greater, closLang.IntOp closLang.GreaterEq])
      by simp [IN, LIST_TO_SET], he] at hd
  by_cases hle : s.space < k
  · simp [hle] at hd
  simp only [if_neg hle, dataSem.do_app_aux] at hd
  cases hw : dataSem.do_word_app op xs with
  | none => simp [hw] at hd
  | some z =>
    simp only [hw, semanticPrimitives.result.Rval.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    refine ⟨rfl, rfl, Nat.le_of_not_lt hle, ⟨_, _, rfl, max_bound _ _⟩, ?_⟩
    exact fun h => h.1.1

theorem get_mem (hr : state_rel c l1 l2 s t none locs) :
    good_dimindex α ∧ shift_length c < dimindex α ∧ arch_width_bits c.arch_width = dimindex α ∧
    s.limits.length_limit = c.len_size ∧
    (∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) t.locals)) ∧
    mem c s t s.space (roots s t) := by
  have hw := state_rel_arch_width _ _ _ _ _ _ _ hr
  rw [state_rel_thm] at hr
  obtain ⟨_,_,_,_,_,_,_,hg,hs,_,_,_,hl,_,_,_,_,_,_,hi,hm⟩ := hr
  refine ⟨hg,hs,hw,hi.2.1,hl,?_⟩
  simpa only [mem, roots, rest, join_env_locals, APPEND, List.nil_append, List.append_assoc,
    List.cons_append] using hm

theorem mem_arg {a : Nat} {v : dataSem.v} (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var a s.locals = some v) :
    ∃ w, get_var (adjust_var a) t = some w ∧ mem c s t s.space ((v,w) :: roots s t) := by
  obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hr hv
  exact ⟨w, hw, memory_rel_lookup _ _ _ _ _ _ _ _ s.locals t.locals (rest s t) a v w
    ⟨(get_mem hr).2.2.2.2.2, hv, hw⟩⟩

theorem choice_spec {A : Type} {P : A → Prop} {x : A} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  · rename_i he
    cases h
    exact Classical.epsilon_spec he
  · contradiction

theorem cons_args {as : List Nat} {x : v} {ys : List v} (h : dataSem.get_vars as s.locals = some (x::ys)) :
    ∃ a bs, as = a :: bs ∧ dataSem.get_var a s.locals = some x ∧ dataSem.get_vars bs s.locals = some ys := by
  cases as with
  | nil => simp [dataSem.get_vars] at h
  | cons a as =>
    rw [dataSem.get_vars] at h
    cases ha : dataSem.get_var a s.locals <;> cases hb : dataSem.get_vars as s.locals <;>
      simp [ha, hb] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨a,as,rfl,ha,hb⟩

theorem one_arg {as : List Nat} {x : v} (h : dataSem.get_vars as s.locals = some [x]) :
    ∃ a, as = [a] ∧ dataSem.get_var a s.locals = some x := by
  obtain ⟨a,bs,rfl,ha,hb⟩ := cons_args (s := s) h
  cases bs with
  | nil => exact ⟨a,rfl,ha⟩
  | cons b bs =>
    rw [dataSem.get_vars] at hb
    split at hb <;> try contradiction
    split at hb <;> cases hb

theorem two_args {as : List Nat} {x y : v} (h : dataSem.get_vars as s.locals = some [x,y]) :
    ∃ a b, as = [a,b] ∧ dataSem.get_var a s.locals = some x ∧ dataSem.get_var b s.locals = some y := by
  obtain ⟨a,bs,rfl,ha,hb⟩ := cons_args (s := s) h
  obtain ⟨b,rfl,hb'⟩ := one_arg (s := s) hb
  exact ⟨a,b,rfl,ha,hb'⟩

theorem finish {p : wordLang.prog} {st : fmap stackLang.store_name (word_loc α)}
    {m : word α → word_loc α} {ls : spt (word_loc α)}
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (he : evaluate (p,t) = (none,{t with locals := ls, store := st, memory := m}))
    (hst : st = t.store ∨ ∃ w, st = FUPDATE t.store (NextFree,w))
    (hm : memory_rel c t.be (THE s.tstamps) s.refs (s.space - k) st m t.mdomain
      (join_env_locals (sptree.insert dest val s.locals) ls ++ rest s t))
    (hl : ∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) ls))
    (hd : IS_SOME (lookup (adjust_var dest) ls))
    (h0 : lookup 0 ls = lookup 0 t.locals) : result c l1 l2 s2 t locs dest val p := by
  obtain ⟨mx,sf,rfl,hmax⟩ := ha
  refine ⟨none,_,he,by simp,fun _ => ⟨?_,rfl⟩⟩
  rw [state_rel_thm] at hr ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,h14,h15,h16,h17,h18,h19,h20,_⟩ := hr
  have gl : st.look Globals = t.store.look Globals := by
    rcases hst with rfl|⟨w,rfl⟩ <;> simp [Aux.look_FUPDATE]
  have hp : FLOOKUP st HeapLength = FLOOKUP t.store HeapLength := by
    rcases hst with rfl|⟨w,rfl⟩ <;> simp [FLOOKUP, Aux.look_FUPDATE]
  refine ⟨h1,h2,h3,h4,h5,h6,?_,h8,h9,h10,?_,fun h => h0.trans (h12 h),?_,h14,h15,h16,
    trans h17 hmax,h18,h19,?_,?_⟩
  · rcases hst with rfl|⟨w,rfl⟩
    · exact h7
    · rw [code_oracle_rel_NextFree]
      exact h7
  · simpa only [EVERY, IN, FDOM, gl] using h11
  · intro n hn
    by_cases h : n = dest
    · subst n; exact hd
    · apply hl
      simpa only [dataSem.set_var, Aux.lookup_insert, if_neg h, if_neg (Ne.symm h)] using hn
  · rw [hp]
    exact h20
  · simpa only [dataSem.set_var, join_env_locals, rest, FAPPLY, gl, APPEND,
      List.nil_append, List.append_assoc, List.cons_append] using hm

theorem immediate {p : wordLang.prog} {w : word_loc α}
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (he : evaluate (p,t) = (none,set_var (adjust_var dest) w t))
    (hm : mem c s t s.space ((val,w) :: roots s t)) :
    result c l1 l2 s2 t locs dest val p := by
  have hl := (get_mem hr).2.2.2.2.1
  refine finish hr ha (ls := sptree.insert (adjust_var dest) w t.locals)
    (m := t.memory) (st := t.store) he (.inl rfl) ?_ ?_ ?_ ?_
  · apply memory_rel_less_space _ _ _ _ s.space _ _ _ _ _
    exact ⟨memory_rel_insert _ _ _ _ _ _ _ _ val w s.locals t.locals (rest s t) dest hm, Nat.sub_le _ _⟩
  · intro n hn
    rw [Aux.lookup_insert]
    split
    · trivial
    · exact hl n hn
  · rw [Aux.lookup_insert_same]
    trivial
  · simp [Aux.lookup_insert, adjust_var]

theorem abandon (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (hf : ¬s2.safe_for_space) : result c l1 l2 s2 t locs dest val data_to_word.GiveUp := by
  obtain ⟨r,he,hf1,hf2,hb⟩ := evaluate_GiveUp2 _ _ _ _ _ _ hr
  obtain ⟨mx,sf,rfl,hm⟩ := ha
  rw [state_rel_thm] at hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := hr
  exact ⟨_,r,he,fun _ => ⟨hf1.trans hf2.symm,trans (trans hb hl) hm,fun _ => hf⟩,by simp⟩

open closLang (WordFromWord WordToInt WordFromInt WordTest WordOpw WordShift)
open dataSem (do_word_app)
open semanticPrimitivesProps (shift_lookup)

theorem inv_from (h : do_word_app WordFromInt xs = some val) :
    ∃ i, xs = [v.Number i] ∧ val = v.Word64 (i2w i) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  case cons.cons => cases a <;> simp [do_word_app] at h
  cases a <;> simp [do_word_app] at h
  exact ⟨_, rfl, h.symm⟩

theorem inv_to (h : do_word_app WordToInt xs = some val) :
    ∃ w, xs = [v.Word64 w] ∧ val = v.Number (int_of_num (w2n w)) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  case cons.cons => cases a <;> simp [do_word_app] at h
  cases a <;> simp [do_word_app] at h
  exact ⟨_, rfl, h.symm⟩

theorem inv_word {b : Prop} (h : do_word_app (WordFromWord b) xs = some val) :
    (∃ w, b ∧ xs = [v.Word64 w] ∧ val = v.Number (int_of_num (w2n (w2w w : word (Fin 8))))) ∨
    (∃ w : word (Fin 8), ¬b ∧ xs = [v.Number (int_of_num (w2n w))] ∧ val = v.Word64 (w2w w)) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  case cons.cons => cases a <;> simp [do_word_app] at h
  cases a <;> simp only [do_word_app] at h <;> try contradiction
  case Word64 w =>
    split at h <;> try contradiction
    exact .inl ⟨w, by assumption, rfl, (Option.some.inj h).symm⟩
  case Number i =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i w hw
    have hi := choice_spec hw
    exact .inr ⟨w, by assumption, by rw [hi], (Option.some.inj h).symm⟩

theorem inv_shift {sh : ast.shift} {n : Nat} (h : do_word_app (WordShift .W8 sh n) xs = some val) :
    ∃ w : word (Fin 8), xs = [v.Number (int_of_num (w2n w))] ∧
      val = v.Number (int_of_num (w2n (shift_lookup sh w n))) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  case cons.cons => cases a <;> simp [do_word_app] at h
  cases a <;> simp only [do_word_app] at h <;> try contradiction
  split at h <;> try contradiction
  rename_i w he
  have hi := choice_spec he
  exact ⟨w, by rw [hi], (Option.some.inj h).symm⟩

theorem inv_op8 {o : backend_common.opw} (h : do_word_app (WordOpw .W8 o) xs = some val) :
    ∃ x y : word (Fin 8), xs = [v.Number (int_of_num (w2n x)),v.Number (int_of_num (w2n y))] ∧
      val = v.Number (int_of_num (w2n (closSem.opw_lookup o x y))) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  · simp [do_word_app] at h
  cases a <;> cases bs <;> cases b <;> simp only [do_word_app, reduceCtorEq] at h <;> try contradiction
  split at h <;> try contradiction
  rename_i w he
  obtain ⟨hi,hj⟩ := choice_spec he
  rcases w with ⟨x,y⟩
  exact ⟨x,y,by rw [hi,hj],(Option.some.inj h).symm⟩

theorem inv_op64 {o : backend_common.opw} (h : do_word_app (WordOpw .W64 o) xs = some val) :
    ∃ x y, xs = [v.Word64 x,v.Word64 y] ∧ val = v.Word64 (closSem.opw_lookup o x y) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  · simp [do_word_app] at h
  cases a <;> cases bs <;> cases b <;> simp only [do_word_app, reduceCtorEq] at h <;> try contradiction
  exact ⟨_,_,rfl,(Option.some.inj h).symm⟩

theorem inv_test {sz : ast.word_size} {test : ast.test} (h : do_word_app (WordTest sz test) xs = some val) :
    ∃ i j : Nat, i < 256 ∧ j < 256 ∧ xs = [v.Number (int_of_num i),v.Number (int_of_num j)] ∧
      ((test = .Equal ∧ val = dataSem.Boolv (i = j)) ∨
       (test = .Compare .Lt ∧ val = dataSem.Boolv (i < j)) ∨
       (test = .Compare .Leq ∧ val = dataSem.Boolv (i ≤ j))) := by
  rcases xs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [do_word_app] at h
  · simp [do_word_app] at h
  cases sz <;> cases a <;> cases bs <;> cases b <;> simp only [do_word_app, reduceCtorEq] at h <;> try contradiction
  rename_i i j
  split at h <;> try contradiction
  rename_i hb
  unfold int_of_num at hb
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
  refine ⟨m,n,by omega,by omega,rfl,?_⟩
  cases test with
  | Equal => exact .inl ⟨rfl, by rw [← Option.some.inj h]; congr 1; apply propext; omega⟩
  | AltCompare => contradiction
  | Compare cmp => cases cmp <;> simp_all [int_of_num]

end Aux.M19PartB
