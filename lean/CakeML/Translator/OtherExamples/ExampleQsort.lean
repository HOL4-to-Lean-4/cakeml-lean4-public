-- Translation of CakeML `translator/other-examples/example_qsortScript.sml` (milestone 7).
import CakeML.Translator.StdPrelude
import CakeML.Aux.M7PartC.Eval
import CakeML.Translator.OtherExamples.Auxiliary.NinetyOne
import CakeML.Translator.OtherExamples.Auxiliary.RegexpMatch
import CakeML.Prelude.Translator

noncomputable section
open Classical
namespace example_qsort
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (t_'a_v : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some a => Conv (some (TypeStamp (mlit "Some") 2 1)) [t_'a_v a]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, v => v = (Conv (some (TypeStamp (mlit "None") 2 0)) [])
  | some x_1_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Some") 2 1)) [v1_1])) ∧ (a x_1_x2_1_ v1_1)
/- HOL4: example_qsort_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def example_qsort_env : sem_env v :=
  write_cons (mlit "Some") (1, TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0, TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: append_v =
  Recclosure (merge_env example_qsort_env init_env)
    [(«append»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «append»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «append» -/
def append_v : v :=
  Recclosure (merge_env example_qsort_env init_env) [((mlit "append"), (mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "append")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]])]))] (mlit "append")
/- HOL4: example_qsort_env_0 = write «append» append_v example_qsort_env -/
def example_qsort_env_0 : sem_env v :=
  write (mlit "append") append_v example_qsort_env
/- HOL4: part_v =
  Recclosure (merge_env example_qsort_env_0 init_env)
    [(«part»,«v3»,
      Fun «v6»
        (Fun «v4»
           (Fun «v5»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v5»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                            Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]]; Var (Short «v5»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                            Var (Short «v4»)]; Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]))]))))]
    «part» -/
def part_v : v :=
  Recclosure (merge_env example_qsort_env_0 init_env) [((mlit "part"), (mlit "v3"), ast.Fun (mlit "v6") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "part")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]], ast.Var (Short (mlit "v5"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "part")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v5"))]]))]))))] (mlit "part")
/- HOL4: example_qsort_env_1 = write «part» part_v example_qsort_env_0 -/
def example_qsort_env_1 : sem_env v :=
  write (mlit "part") part_v example_qsort_env_0
/- HOL4: partition_v =
  Closure (merge_env example_qsort_env_1 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «part»); Var (Short «v1»)]; Var (Short «v2»)];
              Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])) -/
def partition_v : v :=
  Closure (merge_env example_qsort_env_1 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "part")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "[]"))) []]))
/- HOL4: example_qsort_env_2 = write «partition» partition_v example_qsort_env_1 -/
def example_qsort_env_2 : sem_env v :=
  write (mlit "partition") partition_v example_qsort_env_1
/- HOL4: qsort_v =
  Recclosure (merge_env example_qsort_env_2 init_env)
    [(«qsort»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Let (SOME «v3»)
               (App Opapp
                  [App Opapp
                     [Var (Short «partition»);
                      Fun «v4» (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v6»)])];
                   Var (Short «v5»)])
               (Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App ListAppend
                      [App ListAppend
                         [App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v2»)];
                          Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]];
                       App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v1»)]])]))]))] «qsort» -/
def qsort_v : v :=
  Recclosure (merge_env example_qsort_env_2 init_env) [((mlit "qsort"), (mlit "v7"), ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition")), ast.Fun (mlit "v4") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))])], ast.Var (Short (mlit "v5"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.ListAppend [ast.App ast.ListAppend [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "qsort")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "[]"))) []]], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "qsort")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]])]))]))] (mlit "qsort")
/- HOL4: example_qsort_env_3 = write «qsort» qsort_v example_qsort_env_2 -/
def example_qsort_env_3 : sem_env v :=
  write (mlit "qsort") qsort_v example_qsort_env_2
/- HOL4: ∀ffi po.
    example_qsort_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_qsort_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_partition_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_qsort$@temp____partition_code____ : exp -/
def temp_partition_code : ast.exp := temporaryCode.temp_partition_code

section SpecificationTheorems
set_option autoImplicit false

/- HOL4: (LIST_TYPE a ⟶ LIST_TYPE a ⟶ LIST_TYPE a) $++ append_v -/
theorem append_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) (fun x y : List α => x ++ y) append_v := by
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    apply Eval_Fun
    intro t ys ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval ht rfl
  | cons x xs ih =>
    apply recur
    intro u hu
    obtain ⟨y,z,rfl,hy,hz⟩ := hu
    apply Eval_Fun
    intro t ys ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact consEval rfl (variableEval hy rfl)
      (applyArg (call ih rfl (variableEval hz rfl)) (variableEval ht rfl))

/- HOL4: ((a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ LIST_TYPE a ⟶ LIST_TYPE a ⟶ PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PART part_v -/
theorem part_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a)
      (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))))) PART part_v := by
  apply arrow3
  intro p xs l
  induction xs generalizing l with
  | nil =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    apply funStep
    intro t ht
    apply Eval_Fun
    intro w r hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact pairEval (variableEval ht rfl) (variableEval hw rfl)
  | cons x xs ih =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    obtain ⟨y,z,rfl,hy,hz⟩ := hu
    apply funStep
    intro t ht
    apply Eval_Fun
    intro w r hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [PART]
    refine branch (call (hc x) rfl (variableEval hy rfl)) ?_ ?_
    · intro _
      exact applyArg (appStep (appStep (call (ih (x::l)) rfl (variableEval hc rfl))
        (variableEval hz rfl)) (consEval rfl (variableEval hy rfl) (variableEval ht rfl)))
        (variableEval hw rfl)
    · intro _
      exact applyArg (appStep (appStep (call (ih l) rfl (variableEval hc rfl))
        (variableEval hz rfl)) (variableEval ht rfl))
        (consEval rfl (variableEval hy rfl) (variableEval hw rfl))

/- HOL4: ((a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PARTITION partition_v -/
theorem partition_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))
      PARTITION partition_v := by
  apply closure
  intro p c hc
  apply Eval_Fun
  intro t xs ht
  unfold PARTITION
  exact applyArg (applyArg (applyArg (call (part_v_thm a p) rfl (variableEval hc rfl))
    (variableEval ht rfl)) (nilEval a rfl)) (nilEval a rfl)

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ LIST_TYPE a) QSORT qsort_v -/
theorem qsort_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) QSORT qsort_v := by
  intro ord
  apply allArgs (W := fun xs => Arr (LIST_TYPE a xs) (LIST_TYPE a (QSORT ord xs)))
  intro xs
  induction xs using (_root_.measure (List.length (α := α))).wf.induction with
  | h xs ih =>
    apply recur
    intro c hc
    apply funStep
    intro t ht
    cases xs with
    | nil =>
      rw [LIST_TYPE] at ht
      subst t
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [QSORT]
      exact nilEval a rfl
    | cons x xs =>
      obtain ⟨y,z,rfl,hy,hz⟩ := ht
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [QSORT]
      let p := fun u => ord u x
      refine Eval_Let (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) (LIST_TYPE a)
        (fun q => QSORT ord q.1 ++ [x] ++ QSORT ord q.2) _ _ _ _ (PARTITION p xs) ⟨?_,?_⟩
      · refine applyArg (call (partition_v_thm a p) rfl ?_) (variableEval hz rfl)
        apply Eval_Fun
        intro w u hw
        exact applyArg (x := x) (call (hc u) rfl (variableEval hw rfl)) (variableEval hy rfl)
      · have len := HOL.Aux.part_lengths p xs [] []
        change (PARTITION p xs).1.length + (PARTITION p xs).2.length = xs.length + 0 + 0 at len
        generalize PARTITION p xs = q at *
        obtain ⟨l,r⟩ := q
        change ∀ ys : List α, ys.length < xs.length + 1 → _ at ih
        simp only at len
        rintro w ⟨v₁,v₂,rfl,hl,hr⟩
        refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        exact Eval_ListAppend _ _ _ a _ _ (Eval_ListAppend _ _ _ a _ _
          (appStep (call (ih l (by omega)) rfl (variableEval hc rfl)) (variableEval hl rfl))
          (consEval rfl (variableEval hy rfl) (nilEval a rfl)))
          (appStep (call (ih r (by omega)) rfl (variableEval hc rfl)) (variableEval hr rfl))

end SpecificationTheorems

end example_qsort

