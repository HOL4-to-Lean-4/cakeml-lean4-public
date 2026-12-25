import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace clos_mti
open HOL closLang
set_option maxHeartbeats 4000000

/- HOL4: Definition collect_args_def:
  (collect_args max_app num_args (Fn t NONE NONE num_args' e) =
    if num_args + num_args' ≤ max_app then
      collect_args max_app (num_args + num_args') e
    else
      (num_args, Fn t NONE NONE num_args' e)) ∧
  (collect_args max_app num_args e = (num_args, e)) -/
def collect_args (m n : Nat) : exp → Nat × exp
  | .Fn t none none k x =>
    if n+k ≤ m then collect_args m (n+k) x else (n,.Fn t none none k x)
  | x => (n,x)
/- HOL4: Definition collect_apps_def:
  (collect_apps max_app args (App tra NONE e es) =
    if LENGTH args + LENGTH es ≤ max_app then
      collect_apps max_app (args ++ es) e
    else
      (args, App tra NONE e es)) ∧
  (collect_apps max_app args e = (args, e)) -/
def collect_apps (m : Nat) (args : List exp) : exp → List exp × exp
  | .App t none x xs =>
    if args.length + xs.length ≤ m then collect_apps m (args++xs) x else (args,.App t none x xs)
  | x => (args,x)

namespace Aux
theorem args_smaller (m n : Nat) (e : exp) :
    sizeOf (collect_args m n e).2 ≤ sizeOf e := by
  fun_induction collect_args m n e <;> simp_all <;> omega

theorem snd_smaller (z : Nat × exp) : sizeOf z.2 < sizeOf z := by
  cases z
  simp
  omega

theorem append_size (xs ys : List exp) : sizeOf (xs ++ ys) ≤ sizeOf xs + sizeOf ys := by
  induction xs <;> simp_all <;> omega

theorem apps_smaller (m : Nat) (xs : List exp) (e : exp) :
    sizeOf (collect_apps m xs e).2 ≤ sizeOf e ∧
    ∀ y ∈ (collect_apps m xs e).1, sizeOf y < sizeOf xs + sizeOf e := by
  fun_induction collect_apps m xs e
  · rename_i xs t x ys h ih
    constructor
    · have := ih.1
      simp
      omega
    · intro y hy
      have := ih.2 y hy
      have := append_size xs ys
      simp
      omega
  all_goals
    exact ⟨Nat.le_refl _, fun _ hy => Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hy) (Nat.le_add_right _ _)⟩
end Aux
/- HOL4: Definition intro_multi_def:
  (intro_multi max_app [] = []) ∧
  (intro_multi max_app (e1::e2::es) =
    HD (intro_multi max_app [e1]) :: HD (intro_multi max_app [e2]) :: intro_multi max_app es) ∧
  (intro_multi max_app [Var t n] = [Var t n]) ∧
  (intro_multi max_app [If t e1 e2 e3] =
   [If t (HD (intro_multi max_app [e1]))
         (HD (intro_multi max_app [e2]))
         (HD (intro_multi max_app [e3]))]) ∧
  (intro_multi max_app [Let t es e] =
    [Let t (intro_multi max_app es) (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Raise t e] =
    [Raise t (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Handle t e1 e2] =
    [Handle t (HD (intro_multi max_app [e1])) (HD (intro_multi max_app [e2]))]) ∧
  (intro_multi max_app [Tick t e] =
    [Tick t (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Call t ticks n es] =
    [Call t ticks n (intro_multi max_app es)]) ∧
  (intro_multi max_app [App t NONE e es] =
    let (es', e') = collect_apps max_app es e in
      [App t NONE (HD (intro_multi max_app [e'])) (intro_multi max_app es')]) ∧
  (intro_multi max_app [App t (SOME l) e es] =
    [App t (SOME l) (HD (intro_multi max_app [e])) (intro_multi max_app es)]) ∧
  (intro_multi max_app [Fn t NONE NONE num_args e] =
    let (num_args', e') = collect_args max_app num_args e in
      [Fn t NONE NONE num_args' (HD (intro_multi max_app [e']))]) ∧
  (intro_multi max_app [Fn t loc fvs num_args e] =
      [Fn t loc fvs num_args (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t NONE NONE funs e] =
    [Letrec t NONE NONE (MAP (\(num_args, e).
                            let (num_args', e') = collect_args max_app num_args e in
                              (num_args', HD (intro_multi max_app [e'])))
                          funs)
            (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t (SOME loc) fvs funs e] =
     [Letrec t (SOME loc) fvs funs (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t NONE (SOME fvs) funs e] =
     [Letrec t NONE (SOME fvs) funs (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Op t op es] =
    [Op t op (intro_multi max_app es)]) -/
def Aux.multi (m : Nat) : exp → exp
  | .Var t v => .Var t v
  | .If t a b c => .If t (Aux.multi m a) (Aux.multi m b) (Aux.multi m c)
  | .Let t xs y => .Let t (xs.attach.map fun z => Aux.multi m z.val) (Aux.multi m y)
  | .Raise t x => .Raise t (Aux.multi m x)
  | .Handle t x y => .Handle t (Aux.multi m x) (Aux.multi m y)
  | .Tick t x => .Tick t (Aux.multi m x)
  | .Call t a b xs => .Call t a b (xs.attach.map fun z => Aux.multi m z.val)
  | .App t none x xs =>
    let p := collect_apps m xs x
    .App t none (Aux.multi m p.2) (p.1.attach.map fun z => Aux.multi m z.val)
  | .App t l x xs => .App t l (Aux.multi m x) (xs.attach.map fun z => Aux.multi m z.val)
  | .Fn t none none n x =>
    let p := collect_args m n x
    .Fn t none none p.1 (Aux.multi m p.2)
  | .Fn t l w n x => .Fn t l w n (Aux.multi m x)
  | .Letrec t none none fs x =>
    .Letrec t none none (fs.attach.map fun z =>
      let p := collect_args m z.val.1 z.val.2
      (p.1,Aux.multi m p.2)) (Aux.multi m x)
  | .Letrec t l w fs x => .Letrec t l w fs (Aux.multi m x)
  | .Op t o xs => .Op t o (xs.attach.map fun z => Aux.multi m z.val)
termination_by e => sizeOf e
decreasing_by
  all_goals
    try have hb := List.sizeOf_lt_of_mem z.property
    try have ha := Aux.args_smaller m n x
    try have hc := Aux.apps_smaller m xs x
    try have hd := hc.2 z.val z.property
    try have he := Aux.args_smaller m z.val.1 z.val.2
    try have hf := Aux.snd_smaller z.val
    simp_wf
    omega
/- HOL4: Definition intro_multi_def:
  (intro_multi max_app [] = []) ∧
  (intro_multi max_app (e1::e2::es) =
    HD (intro_multi max_app [e1]) :: HD (intro_multi max_app [e2]) :: intro_multi max_app es) ∧
  (intro_multi max_app [Var t n] = [Var t n]) ∧
  (intro_multi max_app [If t e1 e2 e3] =
   [If t (HD (intro_multi max_app [e1]))
         (HD (intro_multi max_app [e2]))
         (HD (intro_multi max_app [e3]))]) ∧
  (intro_multi max_app [Let t es e] =
    [Let t (intro_multi max_app es) (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Raise t e] =
    [Raise t (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Handle t e1 e2] =
    [Handle t (HD (intro_multi max_app [e1])) (HD (intro_multi max_app [e2]))]) ∧
  (intro_multi max_app [Tick t e] =
    [Tick t (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Call t ticks n es] =
    [Call t ticks n (intro_multi max_app es)]) ∧
  (intro_multi max_app [App t NONE e es] =
    let (es', e') = collect_apps max_app es e in
      [App t NONE (HD (intro_multi max_app [e'])) (intro_multi max_app es')]) ∧
  (intro_multi max_app [App t (SOME l) e es] =
    [App t (SOME l) (HD (intro_multi max_app [e])) (intro_multi max_app es)]) ∧
  (intro_multi max_app [Fn t NONE NONE num_args e] =
    let (num_args', e') = collect_args max_app num_args e in
      [Fn t NONE NONE num_args' (HD (intro_multi max_app [e']))]) ∧
  (intro_multi max_app [Fn t loc fvs num_args e] =
      [Fn t loc fvs num_args (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t NONE NONE funs e] =
    [Letrec t NONE NONE (MAP (\(num_args, e).
                            let (num_args', e') = collect_args max_app num_args e in
                              (num_args', HD (intro_multi max_app [e'])))
                          funs)
            (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t (SOME loc) fvs funs e] =
     [Letrec t (SOME loc) fvs funs (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Letrec t NONE (SOME fvs) funs e] =
     [Letrec t NONE (SOME fvs) funs (HD (intro_multi max_app [e]))]) ∧
  (intro_multi max_app [Op t op es] =
    [Op t op (intro_multi max_app es)]) -/
def intro_multi (m : Nat) (xs : List exp) := xs.map (Aux.multi m)
/- HOL4: Definition compile_def:
  compile F max_app exps = exps /\
  compile T max_app exps = intro_multi max_app exps -/
def compile (b : Prop) (m : Nat) (xs : List exp) := if b then intro_multi m xs else xs
/- HOL4: Definition compile_inc_def:
  compile_inc max_app (e,es) =
    (intro_multi max_app e, []) -/
def compile_inc {α β : Type} (m : Nat) (p : List exp × α) : List exp × List β := (intro_multi m p.1,[])
/- HOL4: Definition cond_mti_compile_inc_def:
  cond_mti_compile_inc do_it max_app =
    if do_it then (compile_inc max_app) else I -/
def cond_mti_compile_inc {α : Type} (b : Prop) (m : Nat) (p : List exp × List α) :=
  if b then compile_inc m p else p

/- HOL4: !max_app num_args e num_args' e'.
    (num_args', e') = collect_args max_app num_args e ⇒
    num_args' + exp_size e' ≤ num_args + exp_size e -/
theorem collect_args_size :
    ∀ max_app num_args e num_args' e',
      (num_args', e') = collect_args max_app num_args e →
      num_args' + exp_size e' ≤ num_args + exp_size e := by
  intro m n e n' e'
  fun_induction collect_args m n e <;> intro h
  · rename_i ih
    have := ih h
    simp only [exp_size]
    omega
  all_goals cases h; exact Nat.le_refl _

/- HOL4: !max_app num_args e num_args' e'.
    (num_args', e') = collect_args max_app num_args e
    ⇒
    num_args ≤ num_args' -/
theorem collect_args_more :
    ∀ max_app num_args e num_args' e',
      (num_args', e') = collect_args max_app num_args e →
      num_args ≤ num_args' := by
  intro m n e n' e'
  fun_induction collect_args m n e <;> intro h
  · rename_i ih
    have := ih h
    omega
  all_goals cases h; exact Nat.le_refl _

/- HOL4: !max_app num_args e e'.
    collect_args max_app num_args e = (0, e')
    ⇒
    num_args = 0 -/
theorem collect_args_zero :
    ∀ max_app num_args e e',
      collect_args max_app num_args e = (0, e') →
      num_args = 0 := by
  intro m n e e' h
  exact Nat.eq_zero_of_le_zero (collect_args_more m n e 0 e' h.symm)

/- HOL4: !max_app args e args' e'.
    (args', e') = collect_apps max_app args e
    ⇒
    LENGTH args ≤ LENGTH args' -/
theorem collect_apps_more :
    ∀ max_app args e args' e',
      (args', e') = collect_apps max_app args e →
      List.length args ≤ List.length args' := by
  intro m n e n' e'
  fun_induction collect_apps m n e <;> intro h
  · rename_i ih
    have := ih h
    simp only [List.length_append] at this
    omega
  all_goals cases h; exact Nat.le_refl _

/- HOL4: !max_app args e args' e'.
    (args', e') = collect_apps max_app args e ⇒
    list_size exp_size args' + exp_size e' ≤ list_size exp_size args + exp_size e -/
theorem collect_apps_size :
    ∀ max_app args e args' e',
      (args', e') = collect_apps max_app args e →
      list_size exp_size args' + exp_size e' ≤ list_size exp_size args + exp_size e := by
  have eq (ys : List exp) : list_size exp_size ys = closLang.Aux.exps_size ys := by
    induction ys <;> simp [list_size, closLang.Aux.exps_size, *]
  have app (xs ys : List exp) :
      list_size exp_size (xs ++ ys) = list_size exp_size xs + closLang.Aux.exps_size ys := by
    induction xs with
    | nil => simp [list_size, eq]
    | cons x xs ih => simp [list_size, ih, Nat.add_assoc]
  intro m n e n' e'
  fun_induction collect_apps m n e <;> intro h
  · rename_i ih
    have := ih h
    rw [app] at this
    rw [exp_size]
    omega
  all_goals cases h; exact Nat.le_refl _

/- HOL4: !max_app es. LENGTH (intro_multi max_app es) = LENGTH es -/
theorem intro_multi_length :
    ∀ max_app es, List.length (intro_multi max_app es) = List.length es := by
  simp [intro_multi]

/- HOL4: !e max_app. ?e'. intro_multi max_app [e] = [e'] -/
theorem intro_multi_sing :
    ∀ e max_app, ∃ e', intro_multi max_app [e] = [e'] := by
  simp [intro_multi]

/- HOL4: !max_app num_args e num_args' e'.
    collect_args max_app num_args e = (num_args', e')
    ⇒
    collect_args max_app num_args' (HD (intro_multi max_app [e'])) = (num_args', (HD (intro_multi max_app [e']))) -/
theorem collect_args_idem :
    ∀ max_app num_args e num_args' e',
      collect_args max_app num_args e = (num_args', e') →
      collect_args max_app num_args' (HD (intro_multi max_app [e'])) = (num_args', (HD (intro_multi max_app [e']))) := by
  intro m n e n' e'
  fun_induction collect_args m n e <;> intro h
  · exact ‹_ → _› h
  · cases h
    rename_i t k x h
    have hle := collect_args_more m k x (collect_args m k x).1 (collect_args m k x).2 rfl
    simp only [intro_multi, List.map_cons, HD]
    rw [Aux.multi]
    simp only [collect_args]
    split <;> first | rfl | omega
  · cases h
    rename_i hx
    cases e' <;> (try cases ‹Option Nat›) <;> (try cases ‹Option (List Nat)›) <;> simp only [intro_multi, List.map_cons, HD] <;> rw [Aux.multi] <;> simp_all [collect_args]

/- HOL4: !max_app args e args' e'.
    collect_apps max_app args e = (args', e')
    ⇒
    collect_apps max_app (intro_multi max_app args') (HD (intro_multi max_app [e'])) = (intro_multi max_app args', (HD (intro_multi max_app [e']))) -/
theorem collect_apps_idem :
    ∀ max_app args e args' e',
      collect_apps max_app args e = (args', e') →
      collect_apps max_app (intro_multi max_app args') (HD (intro_multi max_app [e'])) = (intro_multi max_app args', (HD (intro_multi max_app [e']))) := by
  intro m n e n' e'
  fun_induction collect_apps m n e <;> intro h
  · exact ‹_ → _› h
  · cases h
    rename_i t x k h
    have hle := collect_apps_more m k x (collect_apps m k x).1 (collect_apps m k x).2 rfl
    simp only [intro_multi, List.map_cons, HD]
    rw [Aux.multi]
    simp only [collect_apps]
    simp only [List.length_map, List.length_attach]
    split <;> first | rfl | omega
  · cases h
    rename_i hx
    cases e' <;> (try cases ‹Option Nat›) <;> (try cases ‹Option (List Nat)›) <;> simp only [intro_multi, List.map_cons, HD] <;> rw [Aux.multi] <;> simp_all [collect_apps]

/- HOL4: !max_app e. intro_multi max_app (intro_multi max_app e) = intro_multi max_app e -/
theorem intro_multi_idem :
    ∀ max_app e, intro_multi max_app (intro_multi max_app e) = intro_multi max_app e := by
  intro m es
  have args (n : Nat) (x : exp) :
      let p := collect_args m n x
      collect_args m p.1 (Aux.multi m p.2) = (p.1, Aux.multi m p.2) :=
    collect_args_idem m n x _ _ rfl
  have apps (xs : List exp) (x : exp) :
      let p := collect_apps m xs x
      collect_apps m (p.1.map (Aux.multi m)) (Aux.multi m p.2) =
        (p.1.map (Aux.multi m), Aux.multi m p.2) :=
    collect_apps_idem m xs x _ _ rfl
  have idem (e : exp) : Aux.multi m (Aux.multi m e) = Aux.multi m e := by
    fun_induction Aux.multi m e <;> rw [Aux.multi] <;> try simp [*]
    case case8 =>
      rename_i t x xs p ih ihs
      rw [apps xs x]
      refine ⟨ih, ?_⟩
      rw [List.map_map]
      apply List.map_congr_left
      exact fun a ha => ihs ⟨a, ha⟩
    case case10 =>
      rename_i t n x p ih
      rw [args n x]
      exact ⟨rfl, ih⟩
    case case12 =>
      rename_i t fs x ihs ih
      let f := fun z : Nat × exp =>
        let p := collect_args m z.1 z.2
        (p.1, Aux.multi m p.2)
      change (List.map (f ∘ Subtype.val) (List.map (f ∘ Subtype.val) fs.attach).attach) =
        List.map (f ∘ Subtype.val) fs.attach
      have fm (ls : List (Nat × exp)) :
          List.map (f ∘ Subtype.val) ls.attach = ls.map f := by
        simp [Function.comp_def]
      rw [fm, fm]
      rw [List.map_map]
      apply List.map_congr_left
      intro z hz
      simp only [Function.comp_apply, f, args z.1 z.2]
      exact Prod.ext rfl (ihs ⟨z, hz⟩)
    all_goals first | assumption | (rename_i ih; exact fun a ha => ih ⟨a, ha⟩) | (rename_i ih _; exact fun a ha => ih ⟨a, ha⟩)
  simp [intro_multi, List.map_map, Function.comp_def, idem]

/- HOL4: compile do_mti max_app [] = [] -/
theorem compile_nil :
    ∀ do_mti max_app, compile do_mti max_app [] = [] := by
  simp [compile, intro_multi]

end clos_mti
