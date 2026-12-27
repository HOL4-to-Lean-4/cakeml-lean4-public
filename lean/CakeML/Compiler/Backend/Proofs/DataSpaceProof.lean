import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_spaceProof
open HOL
open closLang (op)
open dataLang (prog)
open dataProps (get_code_labels locals_ok)
open dataSem (do_stack evaluate get_vars state v)
open data_space (compile space)
open semanticPrimitives (Rabort Rerr Rtype_error abort error_result result)
open sptree (inter lookup mk_wf wf)

/- HOL4: wf x ∧ wf y ∧ (∀a. lookup a x = lookup a y) ⇒ x = y -/
theorem IMP_sptree_eq {α : Type} (x : spt α) (y : spt α) :
    (wf x ∧ wf y ∧ ∀ (a : Nat), lookup a x = lookup a y) → x = y := by
  have empty (t : spt α) (ht : wf t) (h : ∀ k, lookup k t = none) : t = LN := by
    induction t with
    | LN => rfl
    | LS | BS => have := h 0; simp [lookup] at this
    | BN a b ha hb =>
      simp only [wf] at ht
      exact False.elim (ht.2.2 ⟨ha ht.1 (fun k => by simpa only [Aux.lookup_BN_even] using h (2*k+2)),
        hb ht.2.1 (fun k => by simpa only [Aux.lookup_BN_odd] using h (2*k+1))⟩)
  induction x generalizing y <;> cases y <;> rintro ⟨hx, hy, h⟩
  all_goals
    have hz := h 0
    have hl := fun k => h (2*k+2)
    have hr := fun k => h (2*k+1)
    simp only [wf, sptree.isEmpty] at hx hy
    simp only [Aux.lookup_LN, Aux.lookup_LS_zero, Aux.lookup_BN_zero, Aux.lookup_BS_zero,
      Aux.lookup_LS_even, Aux.lookup_LS_odd, Aux.lookup_BN_even, Aux.lookup_BN_odd,
      Aux.lookup_BS_even, Aux.lookup_BS_odd, Option.some.injEq] at hz hl hr
    first
    | contradiction
    | rfl
    | exact congrArg LS hz
    | exact False.elim (hy.2.2 ⟨empty _ hy.1 (fun k => (hl k).symm), empty _ hy.2.1 (fun k => (hr k).symm)⟩)
    | exact False.elim (hx.2.2 ⟨empty _ hx.1 hl, empty _ hx.2.1 hr⟩)
    | (congr 1 <;> first | exact hz | (apply_assumption <;> first | exact ⟨hx.1, hy.1, hl⟩ | exact ⟨hx.2.1, hy.2.1, hr⟩))

/- HOL4: ∀t1 t2. inter t1 t2 = mk_wf (inter t1 t2) -/
theorem mk_wf_inter {β α : Type} (t1 : spt α) (t2 : spt β) : inter t1 t2 = mk_wf (inter t1 t2) := by
  have bn (a b : spt α) : mk_wf (sptree.mk_BN a b) = sptree.mk_BN (mk_wf a) (mk_wf b) := by
    unfold sptree.mk_BN
    split <;> rfl
  have bs (a : spt α) (x : α) (b : spt α) :
      mk_wf (sptree.mk_BS a x b) = sptree.mk_BS (mk_wf a) x (mk_wf b) := by
    unfold sptree.mk_BS
    split <;> rfl
  symm
  induction t1 generalizing t2 <;> cases t2 <;>
    simp only [inter, mk_wf, *]

/- HOL4: ∀xs s l. get_vars xs s = SOME l ⇒ LENGTH l = LENGTH xs -/
theorem get_vars_IMP_LENGTH {α : Type} (xs : List Nat) (s : spt α) (l : List α) :
    get_vars xs s = some l → LENGTH l = LENGTH xs := by
  induction xs generalizing l with
  | nil => simp [get_vars]
  | cons x xs ih =>
    rw [get_vars]
    split
    · simp
    · split
      · simp
      · next ys h =>
        intro he
        cases he
        exact congrArg Nat.succ (ih ys h)

/- HOL4: ∀op vs s z. do_stack op vs (s with space := z) = do_stack op vs s with space := z -/
theorem do_stack_with_space {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (z : Nat) :
    do_stack op vs { s with space := z } = { do_stack op vs s with space := z } := by
  rfl

/- HOL4: ∀op vs s l. do_stack op vs (s with locals := l) = do_stack op vs s with locals := l -/
theorem do_stack_with_locals {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (l : spt v) :
    do_stack op vs { s with locals := l } = { do_stack op vs s with locals := l } := by
  rfl

end data_spaceProof

namespace Aux.M17PartV
open HOL dataLang dataSem data_space
open dataProps (locals_ok)
open semanticPrimitives (Rabort Rerr Rtype_error Rval result)
open sptree (lookup inter mk_wf wf)
open data_spaceProof (mk_wf_inter get_vars_IMP_LENGTH)

variable {α β : Type}

-- Locals may be extended only on fallthrough. The resource counters may
-- change on all paths, including exits from the program.
def Related (r : Option (result (List v) v)) (t u : state α β) : Prop :=
  ∃ w safe peak smx,
    u = (if r = none then
          { t with locals := w, stack_max := smx, safe_for_space := safe, peak_heap_length := peak }
        else { t with stack_max := smx, safe_for_space := safe, peak_heap_length := peak }) ∧
    locals_ok t.locals w

def Sim (α β : Type) (a b : prog) : Prop :=
  ∀ (s : state α β) r t, r ≠ some (Rerr (Rabort Rtype_error)) →
    evaluate (a, s) = (r, t) → ∃ u, evaluate (b, s) = (r, u) ∧ Related r t u

theorem rel_refl (r : Option (result (List v) v)) (s : state α β) : Related r s s := by
  refine ⟨s.locals, s.safe_for_space, s.peak_heap_length, s.stack_max, ?_, fun _ _ h => h⟩
  split <;> rfl

theorem rel_trans {r : Option (result (List v) v)} {s t u : state α β}
    (h : Related r s t) (g : Related r t u) : Related r s u := by
  obtain ⟨w, a, b, c, rfl, hw⟩ := h
  obtain ⟨l, a', b', c', rfl, hl⟩ := g
  by_cases hr : r = none
  · simp only [if_pos hr] at hl ⊢
    exact ⟨l, a', b', c', by rw [if_pos hr], fun i x hx => hl i x (hw i x hx)⟩
  · refine ⟨w, a', b', c', ?_, hw⟩
    simp only [if_neg hr]

theorem sim_refl (a : prog) : Sim α β a a :=
  fun _ _ _ _ he => ⟨_, he, rel_refl _ _⟩

theorem sim_trans {a b c : prog} (h : Sim α β a b) (g : Sim α β b c) : Sim α β a c := by
  intro s r t hn he
  obtain ⟨u, hu, htu⟩ := h s r t hn he
  obtain ⟨w, hw, huw⟩ := g s r u hn hu
  exact ⟨w, hw, rel_trans htu huw⟩

theorem sim_input {a b : prog} (h : Sim α β a b) {s s' : state α β} {r t}
    (hs : Related none s s') (hn : r ≠ some (Rerr (Rabort Rtype_error)))
    (he : evaluate (a, s) = (r, t)) :
    ∃ u, evaluate (b, s') = (r, u) ∧ Related r t u := by
  obtain ⟨l, safe, peak, smx, h', hl⟩ := hs
  rw [if_pos rfl] at h'
  subst s'
  obtain ⟨w, sf, pk, sm, hw, hw'⟩ := dataProps.evaluate_locals a s r t () l ⟨hn, he, hl⟩
  obtain ⟨sm', sf', pk', hswap⟩ :=
    dataProps.evaluate_smx_safe_peak_swap smx safe _ _ _ peak a hw
  obtain ⟨u, hu, hrel⟩ := h _ r _ hn hswap
  refine ⟨u, hu, rel_trans ?_ hrel⟩
  refine ⟨w, sf', pk', sm', ?_, hw'⟩
  split <;> rfl

theorem seq_eq (a b : prog) (s : state α β) :
    evaluate (dataLang.Seq a b, s) =
      (let (r, t) := evaluate (a, s)
       if r = none then evaluate (b, t) else (r, t)) :=
  (@dataSem.evaluateEqs α β).2.2.2.2.2.2.2.1 s b a

theorem sim_seq {a b c d : prog} (h : Sim α β a b) (g : Sim α β c d) :
    Sim α β (dataLang.Seq a c) (dataLang.Seq b d) := by
  intro s r t hn he
  rw [seq_eq] at he ⊢
  rcases ha : evaluate (a, s) with ⟨_ | x, u⟩ <;> simp only [ha, reduceCtorEq, if_false, if_true] at he
  · obtain ⟨u', hb, hu⟩ := h s none u (by simp) ha
    simp only [hb, if_true]
    exact sim_input g hu hn he
  · cases he
    obtain ⟨u', hb, hu⟩ := h s _ t hn ha
    simp only [hb, reduceCtorEq, if_false]
    exact ⟨u', rfl, hu⟩

theorem sim_if {a b c d : prog} (n : Nat) (h : Sim α β a b) (g : Sim α β c d) :
    Sim α β (If n a c) (If n b d) := by
  intro s r t hn he
  simp only [dataSem.evaluateEqs.2.2.2.2.2.2.2.2.1] at he ⊢
  cases hx : get_var n s.locals <;> simp only [hx] at he ⊢
  · exact ⟨_, he, rel_refl _ _⟩
  · split at he
    · rw [if_pos (by assumption)]
      exact h s r t hn he
    · rw [if_neg (by assumption)]
      split at he
      · rw [if_pos (by assumption)]
        exact g s r t hn he
      · rw [if_neg (by assumption)]
        exact ⟨_, he, rel_refl _ _⟩

-- A successful cut is characterized pointwise. This avoids requiring
-- the input trees to be in canonical form.
theorem cut_spec {ns : num_set} {l e : spt v} (h : cut_env ns l = some e) :
    (∀ i, lookup i ns = some () → ∃ x, lookup i l = some x) ∧
    ∀ i x, lookup i e = some x ↔ lookup i ns = some () ∧ lookup i l = some x := by
  unfold cut_env at h
  split at h
  · next sub =>
    cases h
    constructor
    · exact fun i hi => (Aux.domain_iff l i).mp (sub i ((Aux.domain_iff ns i).mpr ⟨(), hi⟩))
    · intro i x
      rw [← mk_wf_inter, Aux.lookup_inter]
      cases lookup i ns <;> simp
  · contradiction

theorem cut_exists (ns : num_set) (l : spt v)
    (h : ∀ i, lookup i ns = some () → ∃ x, lookup i l = some x) :
    ∃ e, cut_env ns l = some e := by
  have sub : SUBSET (sptree.domain ns) (sptree.domain l) := by
    intro i hi
    obtain ⟨⟨⟩, hi'⟩ := (Aux.domain_iff ns i).mp hi
    exact (Aux.domain_iff l i).mpr (h i hi')
  exact ⟨_, by unfold cut_env; rw [if_pos sub]⟩

theorem cut_merge {a b : num_set} {l u t : spt v}
    (ha : cut_env a l = some u) (hb : cut_env b u = some t) :
    ∃ e, cut_env (inter a b) l = some e ∧ locals_ok t e := by
  have mem (i : Nat) : lookup i (inter a b) = some () ↔
      lookup i a = some () ∧ lookup i b = some () := by
    rw [Aux.lookup_inter]
    cases lookup i b <;> simp
  obtain ⟨e, he⟩ := cut_exists (inter a b) l fun i hi => (cut_spec ha).1 i ((mem i).mp hi).1
  refine ⟨e, he, ?_⟩
  intro i x hx
  obtain ⟨ib, hu⟩ := (cut_spec hb).2 i x |>.mp hx
  obtain ⟨ia, hl⟩ := (cut_spec ha).2 i x |>.mp hu
  exact ((cut_spec he).2 i x).mpr ⟨(mem i).mpr ⟨ia, ib⟩, hl⟩

theorem list_insert_mem (args : List Nat) (ns : num_set) (i : Nat) :
    lookup i (sptree.list_insert args ns) = some () ↔ i ∈ args ∨ lookup i ns = some () := by
  induction args generalizing ns with
  | nil => simp [sptree.list_insert]
  | cons n args ih =>
    rw [sptree.list_insert, ih, Aux.lookup_insert]
    by_cases h : i = n <;> simp [h, or_comm]

theorem vars_in {args : List Nat} {l : spt v} {vs : List v} (h : get_vars args l = some vs) :
    ∀ i ∈ args, ∃ x, lookup i l = some x := by
  induction args generalizing vs with
  | nil => simp
  | cons a args ih =>
    rw [get_vars] at h
    split at h
    · contradiction
    · next x ha =>
      split at h
      · contradiction
      · next xs hx =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨x, ha⟩
        · exact ih hx i hi

theorem vars_agree {args : List Nat} {l e : spt v} {vs : List v} (h : get_vars args l = some vs)
    (g : ∀ i ∈ args, ∀ x, lookup i l = some x → lookup i e = some x) :
    get_vars args e = some vs := by
  induction args generalizing vs with
  | nil => exact h
  | cons a args ih =>
    rw [get_vars] at h ⊢
    split at h
    · contradiction
    · next x ha =>
      split at h
      · contradiction
      · next xs hx =>
        cases h
        have he : get_var a e = some x := g a (by simp) x ha
        rw [he, ih hx (fun i hi => g i (List.mem_cons_of_mem a hi))]

theorem cut_write {args : List Nat} {l t : spt v} {vs : List v} {d : Nat} {x : v} {ns : num_set}
    (hv : get_vars args l = some vs) (hc : cut_env ns (sptree.insert d x l) = some t) :
    ∃ e, cut_env (sptree.list_insert args (sptree.delete d ns)) l = some e ∧
      get_vars args e = some vs ∧ locals_ok t (sptree.insert d x e) := by
  let names := sptree.list_insert args (sptree.delete d ns)
  have mem (i : Nat) : lookup i names = some () ↔ i ∈ args ∨ i ≠ d ∧ lookup i ns = some () := by
    rw [list_insert_mem, Aux.lookup_delete]
    by_cases h : i = d <;> simp [h]
  obtain ⟨e, he⟩ : ∃ e, cut_env names l = some e := by
    apply cut_exists
    intro i hi
    rcases (mem i).mp hi with hin | ⟨hne, hin⟩
    · exact vars_in hv i hin
    · simpa only [Aux.lookup_insert, if_neg hne] using (cut_spec hc).1 i hin
  refine ⟨e, he, vars_agree hv ?_, ?_⟩
  · intro i hi y hy
    exact ((cut_spec he).2 i y).mpr ⟨(mem i).mpr (.inl hi), hy⟩
  · intro i y hy
    obtain ⟨hin, hx⟩ := ((cut_spec hc).2 i y).mp hy
    rw [Aux.lookup_insert] at hx ⊢
    by_cases h : i = d
    · simpa only [if_pos h] using hx
    · rw [if_neg h] at hx ⊢
      exact ((cut_spec he).2 i y).mpr ⟨(mem i).mpr (.inr ⟨h, hin⟩), hx⟩

theorem step_seq {a : prog} (b : prog) {s t : state α β}
    (h : evaluate (a, s) = (none, t)) :
    evaluate (dataLang.Seq a b, s) = evaluate (b, t) := by
  rw [seq_eq, h]
  simp

theorem first_ok {a b : prog} {s t : state α β} {r}
    (hn : r ≠ some (Rerr (Rabort Rtype_error)))
    (he : evaluate (dataLang.Seq a b, s) = (r, t)) :
    (evaluate (a, s)).1 ≠ some (Rerr (Rabort Rtype_error)) := by
  rw [seq_eq] at he
  rcases ha : evaluate (a, s) with ⟨_ | x, u⟩
  · simp
  · simp only [ha, reduceCtorEq, if_false] at he
    cases he
    exact hn

theorem step_space {k : Nat} {ns : num_set} {s : state α β} {l}
    (b : prog) (hc : cut_env ns s.locals = some l) :
    evaluate (dataLang.Seq (MakeSpace k ns) b, s) = evaluate (b, add_space {s with locals := l} k) := by
  apply step_seq
  simp only [dataSem.evaluateEqs, hc]

theorem get_space {k : Nat} {ns : num_set} {s t : state α β} {r b}
    (hn : r ≠ some (Rerr (Rabort Rtype_error)))
    (he : evaluate (dataLang.Seq (MakeSpace k ns) b, s) = (r, t)) :
    ∃ l, cut_env ns s.locals = some l ∧
      evaluate (b, add_space {s with locals := l} k) = (r, t) := by
  cases hc : cut_env ns s.locals with
  | none =>
    have h := first_ok hn he
    simp [dataSem.evaluateEqs, hc] at h
  | some l => exact ⟨l, rfl, (step_space b hc).symm.trans he⟩

theorem sim_merge (k₁ k₂ : Nat) (a b : num_set) (p : prog) :
    Sim α β (dataLang.Seq (MakeSpace k₁ a) (dataLang.Seq (MakeSpace k₂ b) p))
      (dataLang.Seq (MakeSpace k₂ (inter a b)) p) := by
  intro s r t hn he
  obtain ⟨u, hu, h⟩ := get_space hn he
  obtain ⟨w, hw, h'⟩ := get_space hn h
  obtain ⟨e, hc, hl⟩ := cut_merge hu hw
  rw [step_space p hc]
  apply sim_input (sim_refl p) _ hn h'
  let z := add_space {s with locals := e} k₂
  exact ⟨e, z.safe_for_space, z.peak_heap_length, z.stack_max, by rw [if_pos rfl]; rfl, hl⟩

theorem sim_move (d i k : Nat) (ns : num_set) (p : prog) :
    Sim α β (dataLang.Seq (Move d i) (dataLang.Seq (MakeSpace k ns) p))
      (dataLang.Seq (MakeSpace k (sptree.insert i () (sptree.delete d ns))) (dataLang.Seq (Move d i) p)) := by
  intro s r t hn he
  cases hi : get_var i s.locals with
  | none =>
    have h := first_ok hn he
    simp [dataSem.evaluateEqs, hi] at h
  | some x =>
    have hm : evaluate (Move d i, s) = (none, set_var d x s) := by
      simp only [evaluateEqs, hi]
    rw [step_seq _ hm] at he
    obtain ⟨w, hw, hp⟩ := get_space hn he
    have hv : get_vars [i] s.locals = some [x] := by simp [get_vars, hi]
    obtain ⟨e, hc, hv', hl⟩ := cut_write (d := d) (x := x) hv hw
    simp only [sptree.list_insert] at hc
    have hi' : get_var i e = some x := by
      cases hg : get_var i e <;> simp [get_vars, hg] at hv' ⊢
      exact hv'
    let z := add_space {s with locals := e} k
    have hm' : evaluate (Move d i, z) = (none, set_var d x z) := by
      have h : get_var i z.locals = some x := hi'
      simp only [evaluateEqs, h]
    rw [step_space _ hc, step_seq _ hm']
    apply sim_input (sim_refl p) _ hn hp
    exact ⟨_, z.safe_for_space, z.peak_heap_length, z.stack_max, by rw [if_pos rfl]; rfl, hl⟩

-- For a non-resetting operation, reserving the operation's cost plus k
-- leaves precisely k after the application.
theorem app_space {op : closLang.op} {vs : List v} {s u : state α β} {x : v}
    (ho : ¬op_requires_names op) (ha : do_app op vs s = Rval (x, u))
    (l : spt v) (k : Nat) :
    do_app op vs {s with locals := l, space := op_space_req op (LENGTH vs) + k} =
      Rval (x, {u with locals := l, space := k}) := by
  have hreset : ¬op_space_reset op := fun h => ho (.inl h)
  have hinst : op ≠ .Install := by
    intro h
    apply ho
    simp [op_requires_names, h]
  let n := op_space_req op (LENGTH vs)
  have cost (z : state α β) :
      do_space op vs z = if z.space < n then none else some {z with space := z.space - n} := by
    simp only [do_space, if_neg hreset, consume_space]
    by_cases h : op_space_req op (LENGTH vs) = 0
    · simp [n, h]
    · rw [if_neg h]
  unfold do_app at ha ⊢
  rw [if_neg hinst] at ha ⊢
  split at ha
  · contradiction
  rename_i hg
  rw [if_neg hg]
  rw [cost] at ha ⊢
  split at ha
  · contradiction
  · next hs =>
    split at hs
    · contradiction
    cases hs
    simp only [n, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left]
    let z := do_stack op vs (do_lim_safe {s with space := s.space - n} op vs)
    change do_app_aux op vs z = Rval (x, u) at ha
    change do_app_aux op vs {z with locals := l, space := k} = _
    rw [show ({z with locals := l, space := k} : state α β) = {{z with locals := l} with space := k} from rfl,
      dataProps.do_app_aux_with_space, dataProps.do_app_aux_with_locals, ha]
    rfl

theorem app_add_space {op : closLang.op} {vs : List v} {s u : state α β} {x : v}
    (ho : ¬op_requires_names op) (ha : do_app op vs s = Rval (x, u))
    (l : spt v) (k : Nat) :
    ∃ safe peak,
      do_app op vs (add_space {s with locals := l} (op_space_req op (LENGTH vs) + k)) =
        Rval (x, {u with locals := l, space := k, safe_for_space := safe, peak_heap_length := peak}) := by
  let z := add_space {s with locals := l} (op_space_req op (LENGTH vs) + k)
  exact dataProps.do_app_safe_peak_swap op vs _ x _ z.safe_for_space z.peak_heap_length
    (app_space ho ha l k)

theorem get_assign {d : Nat} {op : closLang.op} {args : List Nat} {s : state α β}
    (h : (evaluate (Assign d op args none, s)).1 ≠ some (Rerr (Rabort Rtype_error))) :
    ¬op_requires_names op ∧ ∃ vs x u, get_vars args s.locals = some vs ∧
      do_app op vs s = Rval (x, u) := by
  simp only [evaluateEqs, IS_NONE, eq_iff_iff, iff_true, cut_state_opt] at h
  by_cases ho : op_requires_names op
  · simp [ho] at h
  refine ⟨ho, ?_⟩
  rw [if_neg ho] at h
  cases hv : get_vars args s.locals with
  | none => simp [hv] at h
  | some vs =>
    cases ha : do_app op vs s with
    | Rval p => exact ⟨vs, p.1, p.2, rfl, ha⟩
    | Rerr e =>
      rcases dataProps.do_app_err _ _ _ _ ha with rfl | ⟨i, y, rfl, _⟩
      · simp [hv, ha] at h
      · exact (ho (.inr (.inl ⟨i, rfl⟩))).elim

theorem eval_assign {op : closLang.op} {args : List Nat} {s u : state α β} {vs x}
    (d : Nat) (ho : ¬op_requires_names op) (hv : get_vars args s.locals = some vs)
    (ha : do_app op vs s = Rval (x, u)) :
    evaluate (Assign d op args none, s) = (none, set_var d x (install_sfs op u)) := by
  simp only [evaluateEqs, IS_NONE, eq_iff_iff, iff_true, ho, if_false, hv, cut_state_opt, ha]

theorem sim_assign (d : Nat) (op : closLang.op) (args : List Nat) (k : Nat) (ns : num_set) (p : prog) :
    Sim α β (dataLang.Seq (Assign d op args none) (dataLang.Seq (MakeSpace k ns) p))
      (dataLang.Seq (MakeSpace (op_space_req op (LENGTH args) + k)
        (sptree.list_insert args (sptree.delete d ns))) (dataLang.Seq (Assign d op args none) p)) := by
  intro s r t hn he
  obtain ⟨ho, vs, x, u, hv, ha⟩ := get_assign (first_ok hn he)
  rw [step_seq _ (eval_assign d ho hv ha)] at he
  obtain ⟨w, hw, hp⟩ := get_space hn he
  change cut_env ns (sptree.insert d x u.locals) = some w at hw
  rw [(dataProps.do_app_const _ _ _ _ _ ha).2.2.1] at hw
  obtain ⟨e, hc, hv', hl⟩ := cut_write hv hw
  obtain ⟨safe, peak, ha'⟩ := app_add_space ho ha e k
  rw [get_vars_IMP_LENGTH _ _ _ hv] at ha'
  rw [step_space _ hc, step_seq _ (eval_assign d ho hv' ha')]
  apply sim_input (sim_refl p) _ hn hp
  exact ⟨_, op ≠ .Install ∧ safe, peak, u.stack_max, by rw [if_pos rfl]; rfl, hl⟩

theorem sim_skip {a b : prog} (h : Sim α β a b) : Sim α β (dataLang.Seq Skip a) b := by
  intro s r t hn he
  rw [step_seq a (show evaluate (Skip, s) = (none, s) by rw [evaluate])] at he
  exact h s r t hn he

theorem sim_compile (p : prog) : Sim α β p (compile p) := by
  induction p using space.induct with
  | case1 k ns =>
    intro s r t hn he
    refine ⟨t, ?_, rel_refl _ _⟩
    rw [compile, space, pMakeSpace, seq_eq, he]
    cases r <;> simp [evaluateEqs]
  | case2 b x c h k ns _ hb =>
    unfold compile at hb ⊢
    change space b = .inl c at h
    rw [space]
    simp only [h, pMakeSpace] at hb ⊢
    exact sim_seq (sim_refl _) hb
  | case3 b x c h _ hb =>
    unfold compile at hb ⊢
    change space b = .inl c at h
    rw [space]
    simp only [h] at hb ⊢
    exact sim_skip hb
  | case4 a b x c h hmake hskip ha hb =>
    unfold compile at ha hb ⊢
    change space b = .inl c at h
    rw [space]
    simp only [h] at hb ⊢
    exact sim_seq ha hb
  | case5 b x k ns c h _ hb =>
    unfold compile at hb ⊢
    change space b = .inr (k, ns, c) at h
    rw [space]
    simp only [h] at hb ⊢
    exact sim_skip hb
  | case6 b x k ns c h k' ns' _ hb =>
    unfold compile at hb ⊢
    change space b = .inr (k, ns, c) at h
    rw [space]
    simp only [h, pMakeSpace] at hb ⊢
    exact sim_trans (sim_seq (sim_refl _) hb) (sim_merge k' k ns' ns c)
  | case7 b x k ns c h d i _ hb =>
    unfold compile at hb ⊢
    change space b = .inr (k, ns, c) at h
    rw [space]
    simp only [h, pMakeSpace] at hb ⊢
    exact sim_trans (sim_seq (sim_refl _) hb) (sim_move d i k ns c)
  | case8 b x k ns c h d op args _ hb =>
    unfold compile at hb ⊢
    change space b = .inr (k, ns, c) at h
    rw [space]
    simp only [h, pMakeSpace] at hb ⊢
    exact sim_trans (sim_seq (sim_refl _) hb) (sim_assign d op args k ns c)
  | case9 a b x k ns c h hskip hmake hmove hassign ha hb =>
    unfold compile at ha hb ⊢
    change space b = .inr (k, ns, c) at h
    rw [space]
    simp only [h] at hb ⊢
    exact sim_seq ha hb
  | case10 n a b ha hb =>
    rw [compile, space, pMakeSpace]
    exact sim_if n ha hb
  | case11 a h1 h2 h3 =>
    rw [compile, space.eq_4 a h1 h2 h3, pMakeSpace]
    exact sim_refl _

end Aux.M17PartV

namespace data_spaceProof
open HOL
open dataLang (prog)
open dataProps (get_code_labels locals_ok)
open dataSem (evaluate state v)
open data_space (compile space)
open semanticPrimitives (Rabort Rerr Rtype_error result)
open Aux.M17PartV

/- HOL4: ∀c s res s2 vars l.
    res ≠ SOME (Rerr (Rabort Rtype_error)) ∧ evaluate (c,s) = (res,s2) ∧ locals_ok s.locals l ⇒
    ∃w safe peak smx.
      evaluate (compile c,s with locals := l) =
      (res,
       if res = NONE then s2 with <|locals := w; safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>
       else s2 with <|safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>) ∧ locals_ok s2.locals w -/
theorem evaluate_compile {γ β α : Type} (c : prog) (s : state α β) (res : Option (result (List v) v)) (s2 : state α β) (vars : γ) (l : spt v) :
    ¬res = some (Rerr (Rabort Rtype_error)) ∧ evaluate (c, s) = (res, s2) ∧ locals_ok (state.locals s) l →
      ∃ w safe peak smx,
        evaluate (compile c, { s with locals := l }) =
            (res,
              if res = none then
                { s2 with locals := w, stack_max := smx, safe_for_space := safe, peak_heap_length := peak }
              else { s2 with stack_max := smx, safe_for_space := safe, peak_heap_length := peak }) ∧
          locals_ok (state.locals s2) w := by
  rintro ⟨hn, he, hl⟩
  have h : Related none s {s with locals := l} :=
    ⟨l, s.safe_for_space, s.peak_heap_length, s.stack_max, by rw [if_pos rfl], hl⟩
  obtain ⟨u, hu, w, safe, peak, smx, rfl, hw⟩ :=
    sim_input (sim_compile c) h hn he
  exact ⟨w, safe, peak, smx, hu, hw⟩

/- HOL4: ∀c s.
    FST (evaluate (c,s)) ≠ NONE ∧ FST (evaluate (c,s)) ≠ SOME (Rerr (Rabort Rtype_error)) ⇒
    ∃safe peak smx.
      evaluate (compile c,s) =
      (I ## (λs. s with <|safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>)) (evaluate (c,s)) -/
theorem compile_correct {α β : Type} (c : prog) (s : state α β) :
    ¬Prod.fst (evaluate (c, s)) = none ∧ ¬Prod.fst (evaluate (c, s)) = some (Rerr (Rabort Rtype_error)) →
      ∃ safe peak smx,
        evaluate (compile c, s) =
          PAIR_MAP I (fun s => { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak })
            (evaluate (c, s)) := by
  intro h
  generalize he : evaluate (c, s) = p at *
  obtain ⟨r, t⟩ := p
  change r ≠ none ∧ r ≠ _ at h
  obtain ⟨w, safe, peak, smx, hc, _⟩ := evaluate_compile c s r t () s.locals
    ⟨h.2, he, fun _ _ hx => hx⟩
  rw [if_neg h.1] at hc
  exact ⟨safe, peak, smx, hc⟩

/- HOL4: ∀x y y0 y1 y2.
    (space x = INL y ⇒ get_code_labels y = get_code_labels x) ∧
    (space x = INR (y0,y1,y2) ⇒ get_code_labels y2 = get_code_labels x) -/
theorem get_code_labels_space (x : prog) (y : prog) (y0 : Nat) (y1 : spt Unit) (y2 : prog) :
    (space x = Sum.inl y → get_code_labels y = get_code_labels x) ∧
      (space x = Sum.inr (y0, y1, y2) → get_code_labels y2 = get_code_labels x) := by
  have push (k : Nat) (ns : spt Unit) (a : prog) :
      get_code_labels (data_space.pMakeSpace (.inr (k, ns, a))) = get_code_labels a := by
    funext z
    simp [data_space.pMakeSpace, get_code_labels, UNION, EMPTY]
  have empty (a : Nat → Prop) : UNION EMPTY a = a := by
    funext z
    simp [UNION, EMPTY]
  have aux (p : prog) : get_code_labels (data_space.pMakeSpace (space p)) = get_code_labels p := by
    induction p using data_space.space.induct
    all_goals
      rw [space]
      all_goals try assumption
      all_goals simp_all +zetaDelta only [data_space.pMakeSpace.eq_1, get_code_labels]
    all_goals
      split <;> first | (exfalso; apply_assumption; rfl) | simp_all only [data_space.pMakeSpace.eq_1, get_code_labels, push]
  constructor
  · intro h
    simpa only [h, data_space.pMakeSpace.eq_1] using aux x
  · intro h
    simpa only [h, push] using aux x

/- HOL4: ∀x. get_code_labels (compile x) = get_code_labels x -/
theorem get_code_labels_compile (x : prog) : get_code_labels (compile x) = get_code_labels x := by
  unfold compile
  rcases h : space x with y | ⟨k, ns, y⟩
  · exact (get_code_labels_space x y 0 LN y).1 h
  · rw [data_space.pMakeSpace, get_code_labels, get_code_labels,
      (get_code_labels_space x y k ns y).2 h]
    funext z
    simp [UNION, EMPTY]

end data_spaceProof
