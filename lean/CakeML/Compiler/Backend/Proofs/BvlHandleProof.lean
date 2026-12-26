import CakeML.Compiler.Backend.BvlHandle
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Prelude.IndexedListRelations
import CakeML.Aux.M11PartC.BvlHandleSeq
open Classical
noncomputable section
namespace bvl_handleProof
open HOL bvl bvl_handle db_vars misc bvlProps bvlSem semanticPrimitives
local notation "evaluate" => bvlSem.evaluate

/- HOL4: (let_ok (Let xs b) <=> EVERY isVar xs /\ bVarBound (LENGTH xs) [b]) /\
  (let_ok _ = F) -/
def let_ok : bvl.exp → Prop
  | .Let xs b => xs.all isVar ∧ bVarBound xs.length [b]
  | _ => False

/- HOL4:
  (handle_ok [] <=> T) /\
  (handle_ok ((x:bvl$exp)::y::xs) <=> handle_ok [x] /\ handle_ok (y::xs)) /\
  (handle_ok [Var v] <=> T) /\
  (handle_ok [If x1 x2 x3] <=> handle_ok [x1] /\ handle_ok [x2] /\ handle_ok [x3]) /\
  (handle_ok [Let xs x2] <=>
     if LENGTH xs = 0 then let_ok x2 /\ (!ys y. x2 = Let ys y ==> handle_ok [y])
     else handle_ok xs /\ handle_ok [x2]) /\
  (handle_ok [Raise x1] <=> handle_ok [x1]) /\
  (handle_ok [Tick x1] <=> handle_ok [x1]) /\
  (handle_ok [Op op xs] <=> handle_ok xs) /\
  (handle_ok [Handle x1 x2] <=> case x1 of
     | Let xs b => EVERY isVar xs /\ bVarBound (LENGTH xs) [b] /\ handle_ok [b] /\ handle_ok [x2]
     | _ => F) /\
  (handle_ok [Force loc n] <=> T) ∧
  (handle_ok [Call ticks dest xs] <=> handle_ok xs) -/
def handle_ok : List bvl.exp → Prop
  | [] => True
  | x::y::xs => handle_ok [x] ∧ handle_ok (y::xs)
  | [.Var _] => True
  | [.If a b c] => handle_ok [a] ∧ handle_ok [b] ∧ handle_ok [c]
  | [.Let xs e] =>
      if xs.isEmpty then let_ok e ∧ (∀ ys y, e = .Let ys y → handle_ok [y])
      else handle_ok xs ∧ handle_ok [e]
  | [.Raise e] | [.Tick e] => handle_ok [e]
  | [.Op _ xs] => handle_ok xs
  | [.Handle a b] =>
      match a with
      | .Let xs body => xs.all isVar ∧ bVarBound xs.length [body] ∧ handle_ok [body] ∧ handle_ok [b]
      | _ => False
  | [.Force _ _] => True
  | [.Call _ _ xs] => handle_ok xs
termination_by xs => bvl.Aux.exps_size xs
decreasing_by all_goals simp_wf <;> simp_all [bvl.Aux.exps_size, bvl.exp_size] <;> omega
/- HOL4: env_rel l env env1 = LIST_RELi (λi v1 v2. has_var i l ⇒ v1 = v2) env env1 -/
def env_rel {α : Type} (l : db_var_set) (env env1 : List α) : Prop :=
  HOL.LIST_RELi (fun i v1 v2 => has_var i l → v1 = v2) env env1

end bvl_handleProof
namespace Aux.M11PartC
open HOL bvl bvl_handle db_vars bvlProps bvl_handleProof

theorem env_rel_iff {α : Type} (l : db_var_set) (env env1 : List α) : env_rel l env env1 ↔ VR l env env1 := by
  constructor
  · intro h
    induction h with
    | nil => exact VR_refl _ _
    | @snoc h1 h2 l1 l2 hr hrel ih =>
      obtain ⟨hl, hi⟩ := ih
      refine ⟨by simp [hl], fun i hv => ?_⟩
      rcases Nat.lt_trichotomy i l1.length with h | h | h
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h]; exact hi i hv
      · subst h
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl, hr hv]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · suffices ∀ (n : Nat) (env env1 : List α), env.length = n → VR l env env1 → env_rel l env env1 from this _ _ _ rfl
    intro n
    induction n with
    | zero =>
      intro env env1 hn h
      obtain rfl := List.length_eq_zero_iff.1 hn
      obtain rfl := List.length_eq_zero_iff.1 h.1
      exact .nil
    | succ n ih =>
      intro env env1 hn h
      rcases _root_.Aux.eq_nil_or_snoc env with rfl | ⟨l1, h1, rfl⟩
      · simp at hn
      rcases _root_.Aux.eq_nil_or_snoc env1 with rfl | ⟨l2, h2, rfl⟩
      · have := h.1; simp at this
      obtain ⟨hl, hi⟩ := h
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hn hl
      refine .snoc (fun hv => ?_) (ih l1 l2 hn ⟨hl, fun i hv => ?_⟩)
      · have := hi _ hv
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl] at this
        simpa using this.symm
      · rcases Nat.lt_or_ge i l1.length with h | h
        · have := hi _ hv
          rwa [List.getElem?_append_left (by omega), List.getElem?_append_left h] at this
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem ok_cons (x : bvl.exp) (xs : List bvl.exp) : handle_ok (x::xs) ↔ handle_ok [x] ∧ handle_ok xs := by
  cases xs with
  | nil => simp [handle_ok]
  | cons y ys => simp [handle_ok]

theorem ok_all (xs : List bvl.exp) : handle_ok xs ↔ ∀ x ∈ xs, handle_ok [x] := by
  induction xs with
  | nil => simp [handle_ok]
  | cons x xs ih => rw [ok_cons, ih]; simp

theorem ok_smart (xs : List bvl.exp) (x : bvl.exp) : handle_ok [SmartLet xs x] ↔ handle_ok xs ∧ handle_ok [x] := by
  cases xs <;> simp [SmartLet, handle_ok]

theorem ok_const (i : Int) : handle_ok [.Op (.IntOp (.Const i)) []] := by
  rw [handle_ok.eq_8, handle_ok.eq_1]; exact True.intro
theorem ok_var (n : Nat) : handle_ok [.Var n] := by simp [handle_ok]

theorem ok_inner (zs : List Nat) (n : Nat) (y : bvl.exp) (h : handle_ok [y]) :
    handle_ok [SmartLet (longList zs n) y] := by
  rw [ok_smart]
  refine ⟨(ok_all _).2 fun x hx => ?_, h⟩
  rcases longList_mem hx with rfl | ⟨k, rfl, -⟩
  · exact ok_const _
  · exact ok_var _

theorem vars_all (zs : List Nat) : ((zs.map bvl.Var).all isVar) = true := by
  simp [isVar]

theorem ok_letlet {α : Type} (n : Nat) (fvs : HOL.num_map α) (y : bvl.exp) (h : handle_ok [y]) (hb : bnd n y) :
    handle_ok [.Let [] (LetLet n fvs y)] := by
  rw [LetLet_unf]
  simp only [handle_ok, List.isEmpty_nil, if_true, let_ok]
  refine ⟨⟨vars_all _, (bVar_one _ _).2 (letlet_inner_bound _ _ _ _ hb (by simp))⟩, ?_⟩
  intro ys y' he
  cases he
  exact ok_inner _ _ _ h

theorem ok_handle {α : Type} (n : Nat) (fvs : HOL.num_map α) (y b : bvl.exp) (h : handle_ok [y]) (hb : bnd n y)
    (h2 : handle_ok [b]) : handle_ok [.Handle (LetLet n fvs y) b] := by
  rw [LetLet_unf]
  simp only [handle_ok]
  exact ⟨vars_all _, (bVar_one _ _).2 (letlet_inner_bound _ _ _ _ hb (by simp)), ok_inner _ _ _ h, h2⟩

theorem ok_olls {n s limit : Nat} {e : bvl.exp} {live : db_var_set} {nr : Prop} (h : bnd n e)
    (h2 : handle_ok [e]) : handle_ok [(OptionalLetLet_sing e n live s limit nr).1] := by
  unfold OptionalLetLet_sing
  split
  · exact h2
  · exact ok_letlet _ _ _ h2 h

theorem compile_list_ne {l n : Nat} {xs : List bvl.exp} (h : ¬ xs.isEmpty) :
    (compile_list l n xs).1.isEmpty = false := by
  have := compile_list_length l n xs
  cases xs with
  | nil => simp at h
  | cons x xs => rw [compile_list]; rfl

theorem compile_ok_syn (l : Nat) :
    (∀ x n, handle_ok [(compile_sing l n x).1]) ∧ (∀ xs n, handle_ok (compile_list l n xs).1) := by
  have B1 := (compile_bound l).1
  have B2 := (compile_bound l).2
  apply bvl_ind
  · intro v n
    rw [compile_sing]; split
    · exact ok_var _
    · exact ok_const _
  · intro a b c ha hb hc n
    rw [compile_sing]
    refine ok_olls ⟨B1 _ _ _ (Nat.le_refl _), B1 _ _ _ (Nat.le_refl _), B1 _ _ _ (Nat.le_refl _)⟩ ?_
    simp only [handle_ok]
    exact ⟨ha _, hb _, hc _⟩
  · intro xs e hxs he n
    rw [compile_sing]
    split
    · exact he _
    · rename_i hne
      refine ok_olls ⟨B2 _ _ _ (Nat.le_refl _), B1 _ _ _ ?_⟩ ?_
      · rw [compile_list_length]; omega
      · simp only [handle_ok, compile_list_ne hne, Bool.false_eq_true, if_false]
        exact ⟨hxs _, he _⟩
  · intro e he n
    rw [compile_sing]
    refine ok_olls (B1 e n n (Nat.le_refl _) : bnd n _) ?_
    simp only [handle_ok]; exact he _
  · intro a b ha hb n
    rw [compile_sing]
    dsimp only
    split
    · exact ha _
    · exact ok_handle _ _ _ _ (ha _) (B1 _ _ _ (Nat.le_refl _)) (hb _)
  · intro e he n
    rw [compile_sing]
    simp only [handle_ok]; exact he _
  · intro t d xs hxs n
    rw [compile_sing]
    refine ok_olls (B2 xs n n (Nat.le_refl _) : bVarBound n _) ?_
    simp only [handle_ok]; exact hxs _
  · intro t v n
    rw [compile_sing]; split
    · simp [handle_ok]
    · exact ok_const _
  · intro o xs hxs n
    rw [compile_sing]
    dsimp only
    split
    · simp only [handle_ok]; exact hxs _
    · refine ok_olls (B2 xs n n (Nat.le_refl _) : bVarBound n _) ?_
      simp only [handle_ok]; exact hxs _
  · intro n
    rw [compile_list]; simp [handle_ok]
  · intro x xs hx hxs n
    rw [compile_list]
    exact (ok_cons _ _).2 ⟨hx _, hxs _⟩

theorem compile_exp_ok (l n : Nat) (x : bvl.exp) : handle_ok [bvl_handle.compile_exp l n x] := by
  rw [compile_exp_eq']; exact (compile_ok_syn l).1 _ _

theorem compile_exp_bnd (l n : Nat) (x : bvl.exp) : bnd n (bvl_handle.compile_exp l n x) := by
  rw [compile_exp_eq']; exact (compile_bound l).1 _ _ _ (Nat.le_refl _)

theorem seqs_bnd (l : Nat) (x : bvl.exp) (acc : Option bvl.exp) :
    (∀ y, acc = some y → bnd 0 y) → bnd 0 (compile_seqs l x acc) := by
  fun_induction compile_seqs l x acc with
  | case1 l e1 e2 acc ih2 ih1 =>
    intro h
    exact ih1 (by rintro y hy; cases hy; exact ih2 h)
  | case2 l e _ new_e => intro h; exact compile_exp_bnd _ _ _
  | case3 l e _ new_e rest =>
    intro h
    exact ⟨⟨compile_exp_bnd _ _ _, trivial⟩, trivial, trivial, bnd_mono (h _ rfl) (Nat.zero_le _)⟩

theorem seqs_ok (l : Nat) (x : bvl.exp) (acc : Option bvl.exp) :
    (∀ y, acc = some y → handle_ok [y] ∧ bVarBound 0 [y]) → handle_ok [compile_seqs l x acc] := by
  fun_induction compile_seqs l x acc with
  | case1 l e1 e2 acc ih2 ih1 =>
    intro h
    refine ih1 ?_
    rintro y hy; cases hy
    exact ⟨ih2 h, (bVar_one _ _).2 (seqs_bnd _ _ _ fun y hy => (bVar_one _ _).1 (h y hy).2)⟩
  | case2 l e _ new_e => intro h; exact compile_exp_ok _ _ _
  | case3 l e _ new_e rest =>
    intro h
    obtain ⟨h1, h2⟩ := h _ rfl
    simp only [handle_ok, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, if_false, if_true, let_ok]
    refine ⟨compile_exp_ok _ _ _, ⟨rfl, h2⟩, ?_⟩
    intro ys y he
    cases he
    exact h1

theorem compile_exp_gl (l n : Nat) (x : bvl.exp) (i : Nat) (h : gl (bvl_handle.compile_exp l n x) i) : gl x i := by
  rw [compile_exp_eq'] at h
  exact bvl_constProof.compile_exp_code_labels _ _
    ((simp_gl (handle_size (bvl_const.compile_exp x) + 1)).1 _ (by omega) _ ((compile_gl l).1 _ _ _ h))

theorem seqs_gl (l : Nat) (x : bvl.exp) (acc : Option bvl.exp) (i : Nat) :
    gl (compile_seqs l x acc) i → gl x i ∨ ∃ y, acc = some y ∧ gl y i := by
  fun_induction compile_seqs l x acc with
  | case1 l e1 e2 acc ih2 ih1 =>
    intro h
    rcases ih1 h with h | ⟨y, hy, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · cases hy
      rcases ih2 h with h | h
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr h
  | case2 l e _ new_e => intro h; exact Or.inl (compile_exp_gl _ _ _ _ h)
  | case3 l e _ new_e rest =>
    intro h
    rcases h with (h | h) | h | h | h
    · exact Or.inl (compile_exp_gl _ _ _ _ h)
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact Or.inr ⟨_, rfl, h⟩

end Aux.M11PartC
namespace bvl_handleProof
open HOL bvl bvl_handle db_vars misc bvlProps bvlSem semanticPrimitives
local notation "evaluate" => bvlSem.evaluate

/- HOL4: (∀e env s (s:('a,'b) state). evaluate ([e],env,s) = (Rerr (Rraise a),r) ⇒ can_raise e) /\ ∀es env s (s:('a,'b) state). evaluate (es,env,s) = (Rerr (Rraise a),r) ⇒ can_raise1 es -/
theorem can_raise_thm {κ φ : Type} :
    (∀ e (env : List bvlSem.v) (s : bvlSem.state κ φ) a r, evaluate ([e], env, s) = (semanticPrimitives.Rerr (semanticPrimitives.Rraise a), r) → can_raise e) ∧
      ∀ es (env : List bvlSem.v) (s : bvlSem.state κ φ) a r, evaluate (es, env, s) = (semanticPrimitives.Rerr (semanticPrimitives.Rraise a), r) → can_raise1 es :=
  Aux.M11PartC.can_raise_both

/- HOL4: (∀x l. handle_adj_vars l 0 x = x) /\ ∀x l. handle_adj_vars1 l 0 x = x -/
theorem handle_adj_vars_0 :
    (∀ x l, handle_adj_vars l 0 x = x) ∧ ∀ x l, handle_adj_vars1 l 0 x = x := Aux.M11PartC.adj_vars_0

/- HOL4: (∀x xs a env r. evaluate ([handle_adj_vars (LENGTH xs) (LENGTH a) x],xs ++ (a ++ env),r) = evaluate ([x],xs ++ env,r)) /\ ∀x xs a env r. evaluate (handle_adj_vars1 (LENGTH xs) (LENGTH a) x,xs ++ (a ++ env),r) = evaluate (x,xs ++ env,r) -/
theorem evaluate_handle_adj_vars_lemma {κ φ : Type} :
    (∀ x (xs a env : List bvlSem.v) (r : bvlSem.state κ φ), evaluate ([handle_adj_vars xs.length a.length x], xs ++ (a ++ env), r) = evaluate ([x], xs ++ env, r)) ∧
      ∀ x (xs a env : List bvlSem.v) (r : bvlSem.state κ φ), evaluate (handle_adj_vars1 xs.length a.length x, xs ++ (a ++ env), r) = evaluate (x, xs ++ env, r) :=
  Aux.M11PartC.adj_eval

/- HOL4: ∀xs l a env r. l ≤ LENGTH env ⇒ evaluate ([handle_adj_vars (LENGTH xs) (l + LENGTH a) x2],xs ++ (a ++ env),r) = evaluate ([handle_adj_vars (LENGTH xs) l x2],xs ++ env,r) -/
theorem evaluate_handle_adj_vars {κ φ : Type} : ∀ xs l a env (r : bvlSem.state κ φ), l ≤ env.length →
    evaluate ([handle_adj_vars xs.length (l + a.length) x2], xs ++ (a ++ env), r) =
      evaluate ([handle_adj_vars xs.length l x2], xs ++ env, r) :=
  fun xs l a env r h => Aux.M11PartC.adj_eval_shift x2 xs l a env r h

/- HOL4: (∀env. evaluate ([x1],env,r) = evaluate ([x2],env,r)) ∧ d + l ≤ LENGTH env ⇒ evaluate ([handle_adj_vars d l x1],env,r) = evaluate ([handle_adj_vars d l x2],env,r) -/
theorem handle_adj_vars_evaluate {κ φ : Type} (r : bvlSem.state κ φ) :
    (∀ (env : List bvlSem.v), evaluate ([x1], env, r) = evaluate ([x2], env, r)) ∧ d + l ≤ env.length →
      evaluate ([handle_adj_vars d l x1], env, r) = evaluate ([handle_adj_vars d l x2], env, r) :=
  fun h => Aux.M11PartC.adj_eval_congr _ _ _ _ _ _ h.1 h.2

/- HOL4: (∀x env s. evaluate ([handle_simp x],env,s) = evaluate ([x],env,s)) /\ (∀xs env s. evaluate (handle_simp_list xs,env,s) = evaluate (xs,env,s)) /\ ∀x1 x2 l env s. l ≤ LENGTH env ⇒ evaluate ([make_handle x1 x2 l],env,s) = evaluate ([Handle x1 (handle_adj_vars 1 l x2)],env,s) -/
theorem evaluate_handle_simp {κ φ : Type} :
    (∀ x (env : List bvlSem.v) (s : bvlSem.state κ φ), evaluate ([handle_simp x], env, s) = evaluate ([x], env, s)) ∧
      (∀ xs (env : List bvlSem.v) (s : bvlSem.state κ φ), evaluate (handle_simp_list xs, env, s) = evaluate (xs, env, s)) ∧
      ∀ x1 x2 l (env : List bvlSem.v) (s : bvlSem.state κ φ), l ≤ env.length →
        evaluate ([make_handle x1 x2 l], env, s) = evaluate ([.Handle x1 (handle_adj_vars 1 l x2)], env, s) :=
  ⟨fun x => (Aux.M11PartC.simp_eval _).1 x (Nat.lt_succ_self _),
   fun xs => (Aux.M11PartC.simp_eval _).2.1 xs (Nat.lt_succ_self _),
   fun x1 x2 => (Aux.M11PartC.simp_eval _).2.2 x1 x2 (Nat.lt_succ_self _)⟩

/- HOL4: evaluate ([SmartLet xs x],env,s) = evaluate ([Let xs x],env,s) -/
theorem evaluate_SmartLet {κ φ : Type} (env : List bvlSem.v) (s : bvlSem.state κ φ) : evaluate ([SmartLet xs x], env, s) = evaluate ([.Let xs x], env, s) :=
  Aux.M11PartC.smartlet_eval _ _ _ _

/- HOL4: evaluate (GENLIST Var (LENGTH env),env ++ ys,s) = (Rval env,s) -/
theorem evaluate_GENLIST {κ φ : Type} (env ys : List bvlSem.v) (s : bvlSem.state κ φ) : evaluate (GENLIST bvl.Var env.length, env ++ ys, s) = (semanticPrimitives.Rval env, s) := by
  rw [_root_.Aux.GENLIST_eq, Aux.M11PartC.ev_map bvl.Var (fun i => EL i env)]
  · congr 2
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [_root_.Aux.EL_eq i env h2]
  · intro i hi
    rw [List.mem_range] at hi
    rw [Aux.M11PartC.ev_Var, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, _root_.Aux.EL_eq i env hi]

/- HOL4: ∀env env1. env_rel (mk_Union lx ly) env env1 ⇔ env_rel lx env env1 /\ env_rel ly env env1 -/
theorem env_rel_mk_Union {α : Type} : ∀ (env env1 : List α), env_rel (mk_Union lx ly) env env1 ↔ env_rel lx env env1 ∧ env_rel ly env env1 := by
  intro env env1
  simp only [Aux.M11PartC.env_rel_iff, Aux.M11PartC.VR_union]

/- HOL4: env_rel l env env1 ⇒ LENGTH env1 = LENGTH env -/
theorem env_rel_length {α : Type} : ∀ (l : db_var_set) (env env1 : List α), env_rel l env env1 → env1.length = env.length := by
  intro l env env1 h
  induction h with
  | nil => rfl
  | @snoc h1 h2 l1 l2 hr hrel ih => simp [List.length_append, ih]

/- HOL4: env_rel l1 env (MAPi (λi v. if has_var i l1 then v else Number 0) env) -/
theorem env_rel_MAPi : ∀ (l1 : db_var_set) (env : List bvlSem.v), env_rel l1 env (MAPi (fun i v => if has_var i l1 then v else bvlSem.v.Number 0) env) := by
  intro l1 env
  rw [Aux.M11PartC.env_rel_iff, _root_.Aux.MAPi_eq]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getElem?_mapIdx]
  simp only [hi, if_true]
  cases env[i]? <;> rfl

/- HOL4: k = LENGTH xs ⇒ (xs ++ [x] ++ ys)❲k❳ = x -/
theorem IMP_EL_SING {α : Type} [Nonempty α] : ∀ (k : Nat) (xs : List α) (x : α) (ys : List α), k = xs.length → EL k (xs ++ [x] ++ ys) = x := by
  intro k xs x ys hk
  subst hk
  rw [_root_.Aux.EL_eq _ _ (by simp)]
  simp

/- HOL4: ∀n k xs. n ≠ k ⇒ ALOOKUP (MAPi (λi x. (x,i)) (xs ++ [k])) n = ALOOKUP (MAPi (λi x. (x,i)) xs) n -/
theorem ALOOKUP_MAPi_SWAP {α : Type} : ∀ (n k : α) (xs : List α), n ≠ k →
    ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i)) (xs ++ [k])) n =
      ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i)) xs) n :=
  fun n k xs h => Aux.M11PartC.ALOOKUP_off_swap n k h xs 0

/- HOL4: ∀xs k. ¬MEM k xs ⇒ ALOOKUP (MAPi (λi x. (x,i)) (xs ++ [k])) k = SOME (LENGTH xs) -/
theorem ALOOKUP_MAPi_APPEND2 {α : Type} : ∀ (xs : List α) (k : α), ¬ MEM k xs →
    ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i)) (xs ++ [k])) k = some xs.length :=
  fun xs k h => Aux.M11PartC.ALOOKUP_off_append k xs h 0

/- HOL4: ∀n. IS_SOME (lookup n (db_to_set l)) ⇔ has_var n l -/
theorem IS_SOME_lookup_db_to_set : ∀ n, (sptree.lookup n (db_to_set l : HOL.num_set)).isSome ↔ has_var n l :=
  fun n => Aux.M11PartC.isSome_db l n

/- HOL4: (∀env2 extra. env_rel l1 env env2 ⇒ evaluate ([y],env2 ++ extra,s1) = res) ∧ env_rel l1 env env1 ⇒ evaluate ([LetLet (LENGTH env) (db_to_set l1) y],env1 ++ extra,s1) = res -/
theorem evaluate_LetLet {κ φ : Type} (env env1 : List bvlSem.v) (s1 : bvlSem.state κ φ)
    (res : semanticPrimitives.result (List bvlSem.v) bvlSem.v × bvlSem.state κ φ) :
    (∀ (env2 extra : List bvlSem.v), env_rel l1 env env2 → evaluate ([y], env2 ++ extra, s1) = res) ∧ env_rel l1 env env1 →
      evaluate ([LetLet env.length (db_to_set l1) y], env1 ++ extra, s1) = res := by
  rintro ⟨h, h1⟩
  exact Aux.M11PartC.letlet_eval_R (fun env2 extra hv => h env2 extra ((Aux.M11PartC.env_rel_iff _ _ _).2 hv)) _
    ((Aux.M11PartC.env_rel_iff _ _ _).1 h1)

/- HOL4: env_rel l env env -/
theorem env_rel_refl : env_rel l env env := by
  exact (Aux.M11PartC.env_rel_iff _ _ _).2 (Aux.M11PartC.VR_refl _ _)

/- HOL4: x = y <=> (x = SOME () <=> y = SOME ()) -/
theorem opt_lemma : x = y ↔ (x = some () ↔ y = some ()) := by
  cases x <;> cases y <;> simp

/- HOL4: (ys,l,s',nr') = OptionalLetLet y (LENGTH env) lx s1 limit nr /\ (∀env2 extra. env_rel l env env2 ⇒ evaluate ([y],env2 ++ extra,s) = res) /\ env_rel l env env1 /\ b ==> evaluate (ys,env1 ++ extra,s) = res /\ b -/
theorem OptionalLetLet_IMP :
    (ys,l,s',nr') = OptionalLetLet y env.length lx s1 limit nr ∧
      (∀ env2 extra, env_rel l env env2 → evaluate ([y], env2 ++ extra, s) = res) ∧
      env_rel l env env1 ∧ b → evaluate (ys, env1 ++ extra, s) = res ∧ b := by
  rintro ⟨h, he, hr, hb⟩
  refine ⟨?_, hb⟩
  unfold OptionalLetLet at h
  split at h
  · cases h; exact he _ _ hr
  · cases h
    simp only [Aux.M11PartC.env_rel_iff, Aux.M11PartC.VR, Aux.M11PartC.has_var_flat] at he hr
    rw [Aux.M11PartC.ev_LetNil]
    exact Aux.M11PartC.letlet_eval_R (fun env2 extra hv => he env2 extra hv) _ hr

/- HOL4: (ys,l,s',nr') = OptionalLetLet e (LENGTH env) lx s1 limit nr /\ env_rel l env env1 ==> env_rel lx env env1 -/
theorem OptionalLetLet_limit :
    (ys,l,s',nr') = OptionalLetLet e env.length lx s1 limit nr ∧ env_rel l env env1 → env_rel lx env env1 := by
  rintro ⟨h, hr⟩
  unfold OptionalLetLet at h
  split at h
  · cases h; exact hr
  · cases h
    simpa only [Aux.M11PartC.env_rel_iff, Aux.M11PartC.VR, Aux.M11PartC.has_var_flat] using hr

/- HOL4: (ys,l,s',nr') = OptionalLetLet e (LENGTH env) lx s1 limit nr ==> nr' = nr -/
theorem OptionalLetLet_nr {α : Type} {env : List α} :
    (ys,l,s',nr') = OptionalLetLet e env.length lx s1 limit nr → nr' = nr := by
  intro h
  unfold OptionalLetLet at h
  split at h <;> (cases h; rfl)

/- HOL4: !xs env s1 ys env1 res s2 extra l s nr. compile limit (LENGTH env) xs = (ys,l,s,nr) /\ env_rel l env env1 /\ (evaluate (xs,env,s1) = (res,s2)) /\ res <> Rerr(Rabort Rtype_error) ==> (evaluate (ys,env1 ++ extra,s1) = (res,s2)) /\ (nr ==> !e. res <> Rerr (Rraise e)) -/
theorem compile_correct {κ φ : Type} :
    ∀ (xs : List bvl.exp) (env : List bvlSem.v) (s1 : bvlSem.state κ φ)
      (ys : List bvl.exp) (env1 : List bvlSem.v)
      (res : semanticPrimitives.result (List bvlSem.v) bvlSem.v)
      (s2 : bvlSem.state κ φ) (extra : List bvlSem.v) (l : db_var_set)
      (s : Nat) (nr : Prop) (limit : Nat),
      compile limit env.length xs = (ys,l,s,nr) ∧ env_rel l env env1 ∧
      evaluate (xs, env, s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
        evaluate (ys, env1 ++ extra, s1) = (res,s2) ∧
        (nr → ∀ e, res ≠ .Rerr (.Rraise e)) := by
  rintro xs env s1 ys env1 res s2 extra l s nr limit ⟨hc, hr, he, hne⟩
  obtain ⟨h1, h2⟩ := (Aux.M11PartC.compile_ok limit).2 xs env s1 s2 res ys l s nr hc he hne
  exact ⟨h1 _ _ ((Aux.M11PartC.env_rel_iff _ _ _).1 hr), h2⟩
/- HOL4: compile_correct[allow_rebind] = compile_correct -/
theorem compile_correct_1 {κ φ : Type} :
    ∀ (xs : List bvl.exp) (env : List bvlSem.v) (s1 : bvlSem.state κ φ)
      (ys : List bvl.exp) (env1 : List bvlSem.v)
      (res : semanticPrimitives.result (List bvlSem.v) bvlSem.v)
      (s2 : bvlSem.state κ φ) (extra : List bvlSem.v) (l : db_var_set)
      (s : Nat) (nr : Prop) (limit : Nat),
      compile limit env.length xs = (ys,l,s,nr) ∧ env_rel l env env1 ∧
      evaluate (xs, env, s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
        evaluate (ys, env1 ++ extra, s1) = (res,s2) ∧
        (nr → ∀ e, res ≠ .Rerr (.Rraise e)) := compile_correct
/- HOL4: (evaluate ([x],env,s1) = (res,s2)) /\ res <> Rerr(Rabort Rtype_error) /\ k = LENGTH env ==> (evaluate ([compile_exp l k x],env,s1) = (res,s2)) -/
theorem compile_correct_2 {κ φ : Type} (env : List bvlSem.v) (s1 s2 : bvlSem.state κ φ) (res : semanticPrimitives.result (List bvlSem.v) bvlSem.v) :
    evaluate ([x], env, s1) = (res, s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) ∧ k = env.length →
      evaluate ([compile_exp l k x], env, s1) = (res, s2) := by
  rintro ⟨h, hne, rfl⟩
  exact Aux.M11PartC.compile_exp_eval _ _ _ _ _ _ h hne

/- HOL4: ∀x. dest_Seq x = SOME (y0,y1) ⇔ x = Let [y0;y1] (Var 1) -/
theorem dest_Seq_thm : ∀ x, dest_Seq x = some (y0,y1) ↔ x = .Let [y0,y1] (.Var 1) := by
  intro x
  constructor
  · intro h
    unfold dest_Seq at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

/- HOL4: ∀l x acc s1 s2 s3 res res3. evaluate ([x],[],s1) = (res,s2) /\ (∀y r. acc = SOME y /\ res = Rval r ⇒ res3 <> Rerr (Rabort Rtype_error) /\ evaluate ([y],[],s2) = (res3,s3)) /\ res <> Rerr (Rabort Rtype_error) ⇒ evaluate ([compile_seqs l x acc],[],s1) = if acc = NONE then (res,s2) else case res of Rval v2 => (res3,s3) | Rerr v3 => (res,s2) -/
theorem compile_seqs_correct {κ φ : Type} : ∀ l x acc (s1 s2 s3 : bvlSem.state κ φ) res res3,
    evaluate ([x], [], s1) = (res,s2) ∧
      (∀ y r, acc = some y ∧ res = .Rval r → res3 ≠ .Rerr (.Rabort .Rtype_error) ∧ evaluate ([y], [], s2) = (res3,s3)) ∧
      res ≠ .Rerr (.Rabort .Rtype_error) →
      evaluate ([compile_seqs l x acc], [], s1) = if acc = none then (res,s2) else match res with | .Rval _ => (res3,s3) | .Rerr _ => (res,s2) := by
  rintro l x acc s1 s2 s3 res res3 ⟨h1, h2, h3⟩
  exact Aux.M11PartC.seqs_eval l x acc s1 s2 s3 res res3 h1 (fun y r hy hr => h2 y r ⟨hy, hr⟩) h3

/- HOL4: (evaluate ([x],env,s1) = (res,s2)) /\ res <> Rerr(Rabort Rtype_error) /\ k = LENGTH env ==> evaluate ([compile_any split_seq l k x],env,s1) = (res,s2) -/
theorem compile_any_correct {κ φ : Type} :
    evaluate ([x], env, s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) ∧ k = env.length →
      evaluate ([compile_any split_seq l k x], env, s1) = (res,s2) := by
  rintro ⟨h, hne, rfl⟩
  unfold compile_any
  split
  · rename_i h0
    obtain rfl := List.length_eq_zero_iff.1 h0.1
    rw [Aux.M11PartC.seqs_eval l x none s1 s2 s2 res res h (by intro y r hy; cases hy) hne]
    simp
  · exact Aux.M11PartC.compile_exp_eval _ _ _ _ _ _ h hne

/- HOL4: compile l n xs = (ys,l1,s1) ==> LENGTH ys = LENGTH xs -/
theorem compile_IMP_LENGTH : compile l n xs = (ys,l1,s1) → ys.length = xs.length := by
  intro h
  have := Aux.M11PartC.compile_list_length l n xs
  unfold compile at h
  rw [h] at this
  exact this

/- HOL4: bVarBound m [x] /\ bVarBound m xs ==> bVarBound m (x::xs) -/
theorem bVarBound_CONS : bVarBound m [x] ∧ bVarBound m xs → bVarBound m (x::xs) := by
  intro h
  simpa [bVarBound] using h

/- HOL4: bVarBound n xs ⇔ ∀x. MEM x xs ⇒ bVarBound n [x] -/
theorem bVarBound_MEM : bVarBound n xs ↔ ∀ x, x ∈ xs → bVarBound n [x] := by
  induction xs with
  | nil => simp [bVarBound]
  | cons x xs ih => simp [bVarBound, ih, and_assoc, and_left_comm, and_comm]

/- HOL4: bEvery p xs = ∀x. MEM x xs ⇒ bEvery p [x] -/
theorem bEvery_MEM : bEvery p xs ↔ ∀ x, x ∈ xs → bEvery p [x] := by
  induction xs with
  | nil => simp [bEvery]
  | cons x xs ih => simp [bEvery, ih, and_assoc, and_left_comm, and_comm]

/- HOL4: ∀m xs n. bVarBound m xs /\ m ≤ n ==> bVarBound n xs -/
theorem bVarBound_LESS_EQ : ∀ m xs n, bVarBound m xs ∧ m ≤ n → bVarBound n xs := by
  rintro m xs n ⟨h, hl⟩
  exact Aux.M11PartC.bnd_mono_both.2 xs m n h hl

/- HOL4: ∀xs i x. ALOOKUP (MAPi (λi x. (x,i)) xs) n = SOME x ⇒ x < LENGTH xs -/
theorem ALOOKUP_MAPi {α β : Type} : ∀ (xs : List α) (i : β) (n : α) (x : Nat),
    ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i)) xs) n = some x → x < xs.length := by
  have aux : ∀ (off : Nat) (xs : List α) (n : α) (x : Nat),
      ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i+off)) xs) n = some x →
        x < off + xs.length := by
    intro off xs
    induction xs generalizing off with
    | nil => simp [MAPi, ALOOKUP]
    | cons a xs ih =>
      intro n x h
      simp only [MAPi, ALOOKUP] at h
      split at h
      · cases h
        simp only [List.length_cons]
        omega
      · have hx := ih (off + 1) n x (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx
  intro xs i n x h
  have := aux 0 xs n x h
  simpa using this

/- HOL4: bVarBound m [SmartLet x xs] ⇔ bVarBound m [Let x xs] -/
theorem bVarBound_SmartLet : bVarBound m [SmartLet x xs] ↔ bVarBound m [.Let x xs] := by
  simp only [SmartLet]
  split <;> rename_i h
  · cases x <;> simp_all [bVarBound, Aux.bound]
  · simp [bVarBound, Aux.bound]

/- HOL4: bVarBound m [y] /\ n ≤ m ==> bVarBound m [LetLet n l1 y] -/
theorem bVarBound_LetLet : bVarBound m [y] ∧ n ≤ m → bVarBound m [LetLet n l1 y] := by
  rintro ⟨h, hn⟩
  rw [Aux.M11PartC.bVar_one] at h ⊢
  exact Aux.M11PartC.letlet_bound h hn

/- HOL4: bVarBound m [e] /\ n ≤ m ==> bVarBound m (FST (OptionalLetLet e n l s limit nr)) -/
theorem bVarBound_OptionalLetLet : bVarBound m [e] ∧ n ≤ m → bVarBound m (OptionalLetLet e n l s limit nr).1 := by
  rintro ⟨h, hn⟩
  have := Aux.M11PartC.olls_bound (s := s) (limit := limit) (live := l) (nr := nr) ((Aux.M11PartC.bVar_one _ _).1 h) hn
  unfold OptionalLetLet
  unfold OptionalLetLet_sing at this
  split
  · rename_i hs
    exact h
  · rename_i hs
    rw [if_neg hs] at this
    exact (Aux.M11PartC.bVar_one _ _).2 this

/- HOL4: ∀l n xs m. n ≤ m ⇒ bVarBound m (FST (compile l n xs)) -/
theorem bVarBound_compile : ∀ l n xs m, n ≤ m → bVarBound m (compile l n xs).1 :=
  fun l n xs m h => (Aux.M11PartC.compile_bound l).2 xs n m h

/- HOL4: compile l n xs = (ys,l2,s2) ==> bVarBound n ys -/
theorem compile_IMP_bVarBound : compile l n xs = (ys,l2,s2) → bVarBound n ys := by
  intro h
  have := bVarBound_compile l n xs n (Nat.le_refl _)
  rw [h] at this
  exact this

/- HOL4: bVarBound n [compile_exp l n x] -/
theorem compile_exp_bVarBound : bVarBound n [compile_exp l n x] :=
  (Aux.M11PartC.bVar_one _ _).2 (Aux.M11PartC.compile_exp_bnd _ _ _)

/- HOL4: ∀l x acc. (∀y. acc = SOME y ⇒ bVarBound 0 [y]) ⇒ bVarBound 0 [compile_seqs l x acc] -/
theorem compile_seqs_bVarBound : ∀ l x acc, (∀ y, acc = some y → bVarBound 0 [y]) → bVarBound 0 [compile_seqs l x acc] :=
  fun l x acc h => (Aux.M11PartC.bVar_one _ _).2
    (Aux.M11PartC.seqs_bnd l x acc fun y hy => (Aux.M11PartC.bVar_one _ _).1 (h y hy))

/- HOL4: bEvery p [x] /\ bEvery p xs ==> bEvery p (x::xs) -/
theorem bEvery_CONS : bEvery p [x] ∧ bEvery p xs → bEvery p (x::xs) := by
  intro h
  simpa [bEvery] using h

/- HOL4: EVERY (λx. ∃v i. x = Var v ∨ x = Op (IntOp (Const i)) []) xs ⇒ handle_ok xs -/
theorem handle_ok_Var_Const_list : HOL.EVERY (fun x => ∃ v i, x = .Var v ∨ x = .Op (.IntOp (.Const i)) []) xs → handle_ok xs := by
  intro h
  induction xs with
  | nil => simp [handle_ok, HOL.EVERY]
  | cons x xs ih =>
    simp only [HOL.EVERY] at h
    have hx : handle_ok [x] := by
      rcases h.1 with ⟨v, i, hv⟩
      rcases hv with rfl | rfl
      · rw [handle_ok.eq_3]
        exact True.intro
      · rw [handle_ok.eq_8, handle_ok.eq_1]
        exact True.intro
    cases xs with
    | nil => exact hx
    | cons y ys =>
      rw [handle_ok.eq_2]
      exact ⟨hx, ih h.2⟩

/- HOL4: handle_ok [SmartLet xs x] ⇔ handle_ok xs /\ handle_ok [x] -/
theorem handle_ok_SmartLet : handle_ok [SmartLet xs x] ↔ handle_ok xs ∧ handle_ok [x] := by
  cases xs <;> simp [SmartLet, handle_ok]

/- HOL4: handle_ok [e] /\ bVarBound n [e] ==> handle_ok (FST (OptionalLetLet e n lx s l nr)) -/
theorem handle_ok_OptionalLetLet : handle_ok [e] ∧ bVarBound n [e] → handle_ok (OptionalLetLet e n lx s l nr).1 := by
  rintro ⟨h, hb⟩
  unfold OptionalLetLet
  split
  · exact h
  · exact Aux.M11PartC.ok_letlet _ _ _ h ((Aux.M11PartC.bVar_one _ _).1 hb)

/- HOL4: ∀l n xs. handle_ok (FST (compile l n xs)) -/
theorem compile_handle_ok : ∀ l n xs, handle_ok (compile l n xs).1 :=
  fun l n xs => (Aux.M11PartC.compile_ok_syn l).2 xs n

/- HOL4: handle_ok [compile_exp l n x] -/
theorem compile_exp_handle_ok : handle_ok [compile_exp l n x] := Aux.M11PartC.compile_exp_ok _ _ _

/- HOL4: ∀l x acc. (∀y. acc = SOME y ⇒ handle_ok [y] /\ bVarBound 0 [y]) ⇒ handle_ok [compile_seqs l x acc] -/
theorem compile_seqs_handle_ok : ∀ l x acc, (∀ y, acc = some y → handle_ok [y] ∧ bVarBound 0 [y]) → handle_ok [compile_seqs l x acc] :=
  Aux.M11PartC.seqs_ok

/- HOL4: handle_ok [compile_any split_seq l n x] -/
theorem compile_any_handle_ok : handle_ok [compile_any split_seq l n x] := by
  unfold compile_any
  split
  · exact Aux.M11PartC.seqs_ok _ _ _ (by intro y hy; cases hy)
  · exact Aux.M11PartC.compile_exp_ok _ _ _

/- HOL4: ∀x xs. handle_ok (x::xs) ⇔ handle_ok [x] /\ handle_ok xs -/
theorem handle_ok_CONS : ∀ x xs, handle_ok (x::xs) ↔ handle_ok [x] ∧ handle_ok xs := by
  intro x xs
  induction xs with
  | nil => simp [handle_ok]
  | cons y ys => simp [handle_ok]

/- HOL4: ∀xs. handle_ok xs ⇔ EVERY (λx. handle_ok [x]) xs -/
theorem handle_ok_EVERY : ∀ xs, handle_ok xs ↔ HOL.EVERY (fun x => handle_ok [x]) xs := by
  intro xs
  induction xs with
  | nil => simp [handle_ok, HOL.EVERY]
  | cons x xs ih =>
    rw [handle_ok_CONS, ih]
    rfl

/- HOL4: get_code_labels (LetLet x y z) = get_code_labels z -/
theorem LetLet_code_labels : get_code_labels (LetLet x y z) = get_code_labels z := by
  funext i
  exact propext (Aux.M11PartC.gl_letlet x y z i)

/- HOL4: ∀a b c. BIGUNION (set (MAP get_code_labels (FST (compile a b c)))) ⊆ BIGUNION (set (MAP get_code_labels c)) -/
theorem compile_code_labels : ∀ a b c,
    HOL.SUBSET (BIGUNION (HOL.LIST_TO_SET ((compile a b c).1.map get_code_labels))) (BIGUNION (HOL.LIST_TO_SET (c.map get_code_labels))) := by
  intro a b c i h
  rw [Aux.M11PartC.big_iff] at h ⊢
  exact (Aux.M11PartC.compile_gl a).2 c b i h

/- HOL4: ∀c x. dest_handle_Raise c = SOME x ⇒ get_code_labels c = get_code_labels x -/
theorem get_code_labels_dest_handle_Raise : ∀ c x, dest_handle_Raise c = some x → get_code_labels c = get_code_labels x := by
  intro c x h
  unfold dest_handle_Raise at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

/- HOL4: (∀l d x. get_code_labels (handle_adj_vars l d x) = get_code_labels x) /\ (∀l d xs. MAP get_code_labels (handle_adj_vars1 l d xs) = MAP get_code_labels xs) -/
theorem get_code_labels_handle_adj_vars :
    (∀ l d x, get_code_labels (handle_adj_vars l d x) = get_code_labels x) ∧
      (∀ l d xs, (handle_adj_vars1 l d xs).map get_code_labels = xs.map get_code_labels) :=
  ⟨fun l d x => Aux.M11PartC.adj_gl.1 x l d, fun l d xs => (Aux.M11PartC.adj_gl.2 xs l d).1⟩

/- HOL4: (∀c. get_code_labels (handle_simp c) ⊆ get_code_labels c) /\ (∀c. BIGUNION (set (MAP get_code_labels (handle_simp_list c))) ⊆ BIGUNION (set (MAP get_code_labels c))) /\ ∀c d l. get_code_labels (make_handle c d l) ⊆ get_code_labels c ∪ get_code_labels d -/
theorem get_code_labels_handle_simp :
    (∀ c, HOL.SUBSET (get_code_labels (handle_simp c)) (get_code_labels c)) ∧
      (∀ c, HOL.SUBSET (BIGUNION (HOL.LIST_TO_SET ((handle_simp_list c).map get_code_labels))) (BIGUNION (HOL.LIST_TO_SET (c.map get_code_labels)))) ∧
      ∀ c d l, HOL.SUBSET (get_code_labels (make_handle c d l)) (HOL.UNION (get_code_labels c) (get_code_labels d)) := by
  refine ⟨fun c i h => (Aux.M11PartC.simp_gl _).1 c (Nat.lt_succ_self _) i h, fun c i h => ?_,
    fun c d l i h => (Aux.M11PartC.simp_gl _).2.2 c d (Nat.lt_succ_self _) l i h⟩
  rw [Aux.M11PartC.big_iff] at h ⊢
  exact (Aux.M11PartC.simp_gl _).2.1 c (Nat.lt_succ_self _) i h

/- HOL4: ∀a b c. get_code_labels (compile_exp a b c) ⊆ get_code_labels c -/
theorem compile_exp_code_labels : ∀ a b c, HOL.SUBSET (get_code_labels (compile_exp a b c)) (get_code_labels c) :=
  fun a b c i h => Aux.M11PartC.compile_exp_gl a b c i h

/- HOL4: ∀cut e acc. get_code_labels (compile_seqs cut e acc) SUBSET get_code_labels e UNION (case acc of NONE => {} | SOME r => get_code_labels r) -/
theorem compile_seqs_code_labels : ∀ cut e acc,
    HOL.SUBSET (get_code_labels (compile_seqs cut e acc)) (HOL.UNION (get_code_labels e) (match acc with | none => HOL.EMPTY | some r => get_code_labels r)) := by
  intro cut e acc i h
  rcases Aux.M11PartC.seqs_gl cut e acc i h with h' | ⟨y, rfl, h'⟩
  · exact Or.inl h'
  · exact Or.inr h'
end bvl_handleProof
