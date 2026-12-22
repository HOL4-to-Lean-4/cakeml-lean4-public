import CakeML.Characteristic.CfStore

noncomputable section
open Classical
namespace cfNormalise
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps


/- HOL4: Definition exp2v_def:
  exp2v _ (Lit l) = SOME (Litv l) /\
  exp2v env (Var name) = nsLookup env.v name /\
  exp2v _ _ = NONE -/
def exp2v (e : sem_env v) : exp → Option v
  | .Lit l => some (Litv l)
  | .Ident n => nsLookup e.v n
  | _ => none
/- HOL4: Definition exp2v_list_def:
  exp2v_list env [] = SOME [] /\
  exp2v_list env (x :: xs) =
    (case exp2v env x of
      | NONE => NONE
      | SOME v =>
        (case exp2v_list env xs of
          | NONE => NONE
          | SOME vs => SOME (v :: vs))) -/
def exp2v_list (e : sem_env v) : List exp → Option (List v)
  | [] => some []
  | x :: xs => do
    let y ← exp2v e x
    return y :: (← exp2v_list e xs)
/- HOL4: Definition dest_opapp_def:
  dest_opapp (App Opapp l) =
       (case l of
          | [f; x] =>
            (case dest_opapp f of
               | SOME (f', args) => SOME (f', args ++ [x])
               | NONE => SOME (f, [x]))
          | _ => NONE) /\
  dest_opapp _ = NONE -/
def dest_opapp : exp → Option (exp × List exp)
  | .App .Opapp [f,x] =>
    match dest_opapp f with
    | none => some (f,[x])
    | some (g,xs) => some (g,xs ++ [x])
  | _ => none

/- HOL4: !e env st v. exp2v env e = SOME v ==>
    evaluate st env [e] = (st, Rval [v]) -/
theorem exp2v_evaluate {α : Type} : ∀ e env (st : state α) v, exp2v env e = some v →
    evaluate st env [e] = (st, Rval [v]) := by
  intro e env st w h
  cases e <;> simp [exp2v] at h
  · subst w
    rw [evaluate]
  · rw [evaluate, h]

/- HOL4: !l lv env st. exp2v_list env l = SOME lv ==>
    evaluate st env l = (st, Rval lv) -/
theorem exp2v_list_evaluate {α : Type} : ∀ l lv env (st : state α), exp2v_list env l = some lv →
    evaluate st env l = (st, Rval lv) := by
  intro l lv env st h
  induction l generalizing lv with
  | nil =>
    simp [exp2v_list] at h
    subst lv
    exact evaluate_nil _ _
  | cons x xs ih =>
    cases hy : exp2v env x with
    | none => simp [exp2v_list, hy] at h
    | some y =>
      cases hys : exp2v_list env xs with
      | none => simp [exp2v_list, hy, hys] at h
      | some ys =>
        simp [exp2v_list, hy, hys] at h
        subst lv
        rw [evaluate_cons, exp2v_evaluate _ _ _ _ hy]
        simp [ih _ hys]

/- HOL4: !env st st' st'' l x lv v.
     evaluate st env l = (st', Rval lv) /\
     evaluate st' env [x] = (st'', Rval [v]) ==>
     evaluate st env (l ++ [x]) = (st'', Rval (lv ++ [v])) -/
theorem evaluate_rcons {α : Type} : ∀ env (st : state α) st' st'' l x lv v,
    evaluate st env l = (st', Rval lv) ∧ evaluate st' env [x] = (st'', Rval [v]) →
    evaluate st env (l ++ [x]) = (st'', Rval (lv ++ [v])) := by
  rintro env st s t l x vs w ⟨h,g⟩
  rw [evaluate_append, h]
  simp [g]

/- HOL4: !l (st: 'ffi semanticPrimitives$state) lv env. exp2v_list env l = SOME lv ==>
    evaluate st env (REVERSE l) = (st, Rval (REVERSE lv)) -/
theorem exp2v_list_REVERSE {φ : Type} : ∀ l (st : state φ) lv env, exp2v_list env l = some lv →
    evaluate st env (REVERSE l) = (st, Rval (REVERSE lv)) := by
  intro l st lv env h
  induction l generalizing lv with
  | nil =>
    simp [exp2v_list] at h
    subst lv
    exact evaluate_nil _ _
  | cons x xs ih =>
    cases hy : exp2v env x with
    | none => simp [exp2v_list, hy] at h
    | some y =>
      cases hys : exp2v_list env xs with
      | none => simp [exp2v_list, hy, hys] at h
      | some ys =>
        simp [exp2v_list, hy, hys] at h
        subst lv
        simp only [REVERSE, List.reverse_cons]
        exact evaluate_rcons _ _ _ _ _ _ _ _ ⟨ih _ hys, exp2v_evaluate _ _ _ _ hy⟩

/- HOL4: !xs x l env.
     exp2v_list env (xs ++ [x]) = SOME l ==>
     ?xvs xv.
       l = xvs ++ [xv] /\
       exp2v_list env xs = SOME xvs /\
       exp2v env x = SOME xv -/
theorem exp2v_list_rcons : ∀ xs x l env, exp2v_list env (xs ++ [x]) = some l →
    ∃ xvs xv, l = xvs ++ [xv] ∧ exp2v_list env xs = some xvs ∧ exp2v env x = some xv := by
  intro xs x l env h
  induction xs generalizing l with
  | nil =>
    simp [exp2v_list, Option.bind_eq_some_iff] at h
    obtain ⟨w,hw,rfl⟩ := h
    exact ⟨[],w,rfl,rfl,hw⟩
  | cons a as ih =>
    cases hy : exp2v env a with
    | none => simp [List.cons_append, exp2v_list, hy] at h
    | some y =>
      cases hys : exp2v_list env (as ++ [x]) with
      | none => simp [List.cons_append, exp2v_list, hy, hys] at h
      | some ys =>
        simp [List.cons_append, exp2v_list, hy, hys] at h
        subst l
        obtain ⟨zs,z,hcat,hzs,hz⟩ := ih ys hys
        exact ⟨y::zs,z, by simp [hcat], by simp [exp2v_list,hy,hzs],hz⟩

/- HOL4: !l lv env. exp2v_list env l = SOME lv ==> LENGTH l = LENGTH lv -/
theorem exp2v_list_LENGTH : ∀ l lv env, exp2v_list env l = some lv → LENGTH l = LENGTH lv := by
  intro l lv env h
  induction l generalizing lv with
  | nil => simp [exp2v_list] at h; subst lv; rfl
  | cons x xs ih =>
    cases hy : exp2v env x with
    | none => simp [exp2v_list, hy] at h
    | some y =>
      cases hys : exp2v_list env xs with
      | none => simp [exp2v_list, hy, hys] at h
      | some ys =>
        simp [exp2v_list, hy, hys] at h
        subst lv
        exact congrArg Nat.succ (ih ys hys)

end cfNormalise
