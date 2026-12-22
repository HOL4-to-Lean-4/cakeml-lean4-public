-- Translation of CakeML `translator/okasaki-examples/BottomUpMergeSortScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Aux.M7PartC.Eval
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg

noncomputable section
open Classical
namespace BottomUpMergeSort
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open okasaki_misc (list_to_bag)
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Type sortable = ``:num # 'a list list`` -/
abbrev sortable (α : Type) : Type := Nat × List (List α)

/- HOL4: (∀n m leq. sortable_inv leq (n,[]) m ⇔ n = 0) ∧
  ∀xss xs n m leq.
    sortable_inv leq (n,xs::xss) m ⇔
    if n = 0 then F
    else if n MOD 2 = 0 then sortable_inv leq (n DIV 2,xs::xss) (m * 2)
    else LENGTH xs = m ∧ SORTED leq xs ∧ sortable_inv leq (n DIV 2,xss) (m * 2) -/
def sortable_inv (leq : α → α → Prop) : Nat × List (List α) → Nat → Prop
  | (n, []), m => n = 0
  | (n, xs :: xss), m => if n = 0 then False else if (n % 2) = 0 then sortable_inv leq (n / 2, xs :: xss) (m * 2) else ((LENGTH xs) = m) ∧ ((SORTED leq xs) ∧ (sortable_inv leq (n / 2, xss) (m * 2)))
termination_by p _ => p.1
decreasing_by all_goals (simp_wf; omega)
/- HOL4: (∀size. sortable_to_bag (size,[]) = {||}) ∧
  ∀size segs seg. sortable_to_bag (size,seg::segs) = list_to_bag seg ⊎ sortable_to_bag (size − LENGTH seg,segs) -/
def sortable_to_bag : Nat × List (List α) → bag α
  | (size, []) => EMPTY_BAG
  | (size, seg :: segs) => BAG_UNION (list_to_bag seg) (sortable_to_bag (size - (LENGTH seg), segs))
termination_by p => p.2.length
decreasing_by all_goals (simp_wf)
/- HOL4: (∀ys leq. mrg leq [] ys = ys) ∧ (∀v5 v4 leq. mrg leq (v4::v5) [] = v4::v5) ∧
  ∀ys y xs x leq. mrg leq (x::xs) (y::ys) = if leq x y then x::mrg leq xs (y::ys) else y::mrg leq (x::xs) ys -/
def mrg (leq : α → α → Prop) : List α → List α → List α
  | [], ys => ys
  | v4 :: v5, [] => v4 :: v5
  | x :: xs, y :: ys => if leq x y then x :: (mrg leq xs (y :: ys)) else y :: (mrg leq (x :: xs) ys)
/- HOL4: ∀size segs seg leq.
    add_seg leq seg segs size =
    if size MOD 2 = 0 then seg::segs else add_seg leq (mrg leq seg (HD segs)) (TL segs) (size DIV 2) -/
def add_seg : (α → α → Prop) → List α → List (List α) → Nat → List (List α)
  | leq, seg, segs, size => if (size % 2) = 0 then seg :: segs else add_seg leq (mrg leq seg (HD segs)) (TL segs) (size / 2)
termination_by _ _ _ size => size
decreasing_by all_goals (simp_wf; omega)
/- HOL4: ∀leq x size segs. add leq x (size,segs) = (size + 1,add_seg leq [x] segs size) -/
def add : (α → α → Prop) → α → Nat × List (List α) → Nat × List (List α)
  | leq, x, (size, segs) => (size + 1, add_seg leq [x] segs size)
/- HOL4: (∀leq xs. mrg_all leq xs [] = xs) ∧ ∀leq xs seg segs. mrg_all leq xs (seg::segs) = mrg_all leq (mrg leq xs seg) segs -/
def mrg_all (leq : α → α → Prop) : List α → List (List α) → List α
  | xs, [] => xs
  | xs, seg :: segs => mrg_all leq (mrg leq xs seg) segs
/- HOL4: ∀leq size segs. sort leq (size,segs) = mrg_all leq [] segs -/
def sort : (α → α → Prop) → β × List (List α) → List α
  | leq, (size, segs) => mrg_all leq [] segs
/- HOL4: empty = (0,[]) -/
def empty : Nat × List α :=
  (0, [])

/- HOL4: ∀a0 a1 a2 a3.
    add_seg_side a0 a1 a2 a3 ⇔
    T ∧ ∀x1_n_. a3 MOD 2 = SUC x1_n_ ⇒ ((T ∧ add_seg_side a0 (mrg a0 a1 (HD a2)) (TL a2) (a3 DIV 2)) ∧ T) ∧ a2 ≠ [] -/
def add_seg_side : (α → α → Prop) → List α → List (List α) → Nat → Prop
  | a0, a1, a2, a3 =>
    True ∧ ∀ x1_n_, ∀ _h : a3 % 2 = x1_n_ + 1,
      ((True ∧ add_seg_side a0 (mrg a0 a1 (HD a2)) (TL a2) (a3 / 2)) ∧ True) ∧ a2 ≠ []
termination_by _ _ _ size => size
decreasing_by all_goals (simp_wf; omega)
/- HOL4: ∀v3 v5 v4. add_side v3 v5 v4 ⇔ ∀v2 v1. v4 = (v2,v1) ⇒ add_seg_side v3 [v5] v1 v2 -/
def add_side (v3 : α → α → Prop) (v5 : α) (v4 : Nat × List (List α)) : Prop :=
  ∀ v2 v1, (v4 = (v2, v1)) → (add_seg_side v3 [v5] v1 v2)
/- HOL4: empty_v, specified by the saved theorem PAIR_TYPE NUM (LIST_TYPE a) empty empty_v (which determines it) -/
def empty_v : v := PAIR_v NUM_v (LIST_v (α := v) id) empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: mrg_v =
  Recclosure (merge_env ListProg_env_81 init_env)
    [(«mrg»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    If (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v2»)])
                      (Con (SOME (Short «::»))
                         [Var (Short «v4»);
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «mrg»); Var (Short «v5»)]; Var (Short «v3»)];
                             Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])
                      (Con (SOME (Short «::»))
                         [Var (Short «v2»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «mrg»); Var (Short «v5»)];
                                Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]]; Var (Short «v1»)]]))])])))]
    «mrg» -/
def mrg_v : v :=
  Recclosure (merge_env ListProg_env_81 init_env) [((mlit "mrg"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v1"))]]))])])))] (mlit "mrg")
/- HOL4: BottomUpMergeSort_env = write «mrg» mrg_v ListProg_env_81 -/
def BottomUpMergeSort_env : sem_env v :=
  write (mlit "mrg") mrg_v ListProg_env_81
/- HOL4: BottomUpMergeSort_env_0 = write «empty» empty_v BottomUpMergeSort_env -/
def BottomUpMergeSort_env_0 : sem_env v :=
  write (mlit "empty") empty_v BottomUpMergeSort_env
/- HOL4: add_seg_v =
  Recclosure (merge_env BottomUpMergeSort_env_0 init_env)
    [(«add_seg»,«v1»,
      Fun «v2»
        (Fun «v3»
           (Fun «v4»
              (If
                 (App (Test Equal IntT)
                    [App (Arith (Mod RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]; Lit (IntLit 0)])
                 (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)])
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «add_seg»); Var (Short «v1»)];
                           App Opapp
                             [App Opapp [App Opapp [Var (Short «mrg»); Var (Short «v1»)]; Var (Short «v2»)];
                              App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v3»)]]];
                        App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v3»)]];
                     App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]])))))] «add_seg» -/
def add_seg_v : v :=
  Recclosure (merge_env BottomUpMergeSort_env_0 init_env) [((mlit "add_seg"), (mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)], ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "add_seg")), ast.Var (Short (mlit "v1"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Var (Short (mlit "v3"))]]], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "tl"))), ast.Var (Short (mlit "v3"))]], ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]])))))] (mlit "add_seg")
/- HOL4: BottomUpMergeSort_env_1 = write «add_seg» add_seg_v BottomUpMergeSort_env_0 -/
def BottomUpMergeSort_env_1 : sem_env v :=
  write (mlit "add_seg") add_seg_v BottomUpMergeSort_env_0
/- HOL4: add_v =
  Closure (merge_env BottomUpMergeSort_env_1 init_env) «v3»
    (Fun «v5»
       (Fun «v4»
          (Mat (Var (Short «v4»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Con NONE
                 [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)];
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «add_seg»); Var (Short «v3»)];
                           Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)];
                     Var (Short «v2»)]])]))) -/
def add_v : v :=
  Closure (merge_env BottomUpMergeSort_env_1 init_env) (mlit "v3") (ast.Fun (mlit "v5") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "add_seg")), ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]])])))
/- HOL4: BottomUpMergeSort_env_2 = write «add» add_v BottomUpMergeSort_env_1 -/
def BottomUpMergeSort_env_2 : sem_env v :=
  write (mlit "add") add_v BottomUpMergeSort_env_1
/- HOL4: mrg_all_v =
  Recclosure (merge_env BottomUpMergeSort_env_2 init_env)
    [(«mrg_all»,«v3»,
      Fun «v5»
        (Fun «v4»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v5»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «mrg_all»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «mrg»); Var (Short «v3»)]; Var (Short «v5»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])))] «mrg_all» -/
def mrg_all_v : v :=
  Recclosure (merge_env BottomUpMergeSort_env_2 init_env) [((mlit "mrg_all"), (mlit "v3"), ast.Fun (mlit "v5") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg_all")), ast.Var (Short (mlit "v3"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])])))] (mlit "mrg_all")
/- HOL4: BottomUpMergeSort_env_3 = write «mrg_all» mrg_all_v BottomUpMergeSort_env_2 -/
def BottomUpMergeSort_env_3 : sem_env v :=
  write (mlit "mrg_all") mrg_all_v BottomUpMergeSort_env_2
/- HOL4: sort_1_v =
  Closure (merge_env BottomUpMergeSort_env_3 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «mrg_all»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []];
               Var (Short «v1»)])])) -/
def sort_1_v : v :=
  Closure (merge_env BottomUpMergeSort_env_3 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "mrg_all")), ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v1"))])]))
/- HOL4: BottomUpMergeSort_env_4 = write «sort_1» sort_1_v BottomUpMergeSort_env_3 -/
def BottomUpMergeSort_env_4 : sem_env v :=
  write (mlit "sort_1") sort_1_v BottomUpMergeSort_env_3
/- HOL4: ∀ffi po.
    BottomUpMergeSort_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BottomUpMergeSort_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 6, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_sort_1_code : ast.exp
  temp_empty_code : ast.exp
  temp_add_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: BottomUpMergeSort$@temp____sort_1_code____ : exp -/
def temp_sort_1_code : ast.exp := temporaryCode.temp_sort_1_code
/- HOL4: BottomUpMergeSort$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: BottomUpMergeSort$@temp____add_code____ : exp -/
def temp_add_code : ast.exp := temporaryCode.temp_add_code

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ LIST_TYPE a ⟶ LIST_TYPE a) mrg mrg_v -/
theorem mrg_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a))) mrg mrg_v := by
  apply arrow3
  intro le xs ys
  induction xs generalizing ys with
  | nil =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    apply funStep
    intro t ht
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [mrg]
    exact variableEval ht rfl
  | cons x xs ih =>
    induction ys with
    | nil =>
      apply recur
      intro c hc
      apply funStep
      intro u hu
      apply funStep
      intro t ht
      obtain ⟨a₁,a₂,rfl,hx,hxs⟩ := hu
      rw [LIST_TYPE] at ht
      subst t
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [mrg]
      exact consEval rfl (variableEval hx rfl) (variableEval hxs rfl)
    | cons y ys jh =>
      apply recur
      intro c hc
      apply funStep
      intro u hu
      apply funStep
      intro t ht
      obtain ⟨a₁,a₂,rfl,hx,hxs⟩ := hu
      obtain ⟨b₁,b₂,rfl,hy,hys⟩ := ht
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [mrg]
      refine branch (applyArg (call (hc x) rfl (variableEval hx rfl)) (variableEval hy rfl)) ?_ ?_
      · intro _
        exact consEval rfl (variableEval hx rfl)
          (appStep (appStep (call (ih (y::ys)) rfl (variableEval hc rfl)) (variableEval hxs rfl))
            (consEval rfl (variableEval hy rfl) (variableEval hys rfl)))
      · intro _
        exact consEval rfl (variableEval hy rfl)
          (appStep (appStep (call jh rfl (variableEval hc rfl))
            (consEval rfl (variableEval hx rfl) (variableEval hxs rfl))) (variableEval hys rfl))

/- HOL4: PAIR_TYPE NUM (LIST_TYPE a) empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : PAIR_TYPE NUM (LIST_TYPE a) empty empty_v := by
  simp [empty_v, PAIR_TYPE, PAIR_v, NUM, LIST_TYPE, LIST_v, empty]

/- HOL4: hypotheses: PRECONDITION (add_seg_side v1 v2 v3 v4)
   conclusion: (Eq (a ⟶ a ⟶ BOOL) v1 ⟶ Eq (LIST_TYPE a) v2 ⟶ Eq (LIST_TYPE (LIST_TYPE a)) v3 ⟶ Eq NUM v4 ⟶ LIST_TYPE (LIST_TYPE a))
  add_seg add_seg_v -/
theorem add_seg_v_thm (a : α → v → Prop) (v1 : α → α → Prop) (v2 : List α) (v3 : List (List α)) (v4 : Nat) :
    PRECONDITION (add_seg_side v1 v2 v3 v4) →
    Arrow (ml_translator.Eq (Arrow a (Arrow a BOOL)) v1)
      (Arrow (ml_translator.Eq (LIST_TYPE a) v2)
        (Arrow (ml_translator.Eq (LIST_TYPE (LIST_TYPE a)) v3)
          (Arrow (ml_translator.Eq NUM v4) (LIST_TYPE (LIST_TYPE a))))) add_seg add_seg_v := by
  induction v4 using Nat.strongRecOn generalizing v2 v3 with
  | ind n ih =>
    intro side R
    apply recur
    rintro c ⟨rfl,hc⟩
    apply Eval_Fun
    rintro u seg ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t segs ⟨rfl,ht⟩
    apply Eval_Fun
    rintro w size ⟨rfl,hw⟩
    rw [add_seg]
    refine branch (Eval_NUM_EQ _ _ _ (n % 2) 0
      (Eval_NUM_MOD _ _ _ n 2 (variableEval hw rfl) (Eval_Val_NUM _ 2) (by unfold PRECONDITION; decide))
      (Eval_Val_NUM _ 0)) ?_ ?_
    · intro _
      exact consEval rfl (variableEval hu rfl) (variableEval ht rfl)
    · intro odd
      rw [PRECONDITION, add_seg_side] at side
      obtain ⟨⟨⟨_,recSide⟩,_⟩,hne⟩ := side.2 0 (by omega)
      cases v3 with
      | nil => contradiction
      | cons xs xss =>
        have hd : Arrow (ml_translator.Eq (LIST_TYPE (LIST_TYPE a)) (xs :: xss))
            (LIST_TYPE a) HD ListProg.hd_v := by
          apply closure
          rintro l z ⟨rfl,hz⟩
          obtain ⟨x,y,rfl,hx,hy⟩ := hz
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact variableEval hx rfl
        have tl : Arrow (ml_translator.Eq (LIST_TYPE (LIST_TYPE a)) (xs :: xss))
            (LIST_TYPE (LIST_TYPE a)) TL ListProg.tl_v := by
          apply closure
          rintro l z ⟨rfl,hz⟩
          obtain ⟨x,y,rfl,hx,hy⟩ := hz
          refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact variableEval hy rfl
        have hrec := ih (n / 2) (by omega) _ _ recSide
        exact applyArg (applyArg (applyArg (call (hrec v1) rfl (restrictArg (variableEval hc rfl)))
          (restrictArg (applyArg (applyArg (call (mrg_v_thm a v1) rfl (variableEval hc rfl))
            (variableEval hu rfl)) (applyArg (moduleEval hd rfl) (restrictArg (variableEval ht rfl))))))
          (restrictArg (applyArg (moduleEval tl rfl) (restrictArg (variableEval ht rfl)))))
          (restrictArg (Eval_NUM_DIV _ _ _ n 2 (variableEval hw rfl) (Eval_Val_NUM _ 2) (by unfold PRECONDITION; decide)))

/- HOL4: hypotheses: PRECONDITION (add_side v3 v5 v4)
   conclusion: (Eq (a ⟶ a ⟶ BOOL) v3 ⟶ Eq a v5 ⟶ Eq (PAIR_TYPE NUM (LIST_TYPE (LIST_TYPE a))) v4 ⟶
 PAIR_TYPE NUM (LIST_TYPE (LIST_TYPE a))) add add_v -/
theorem add_v_thm (a : α → v → Prop) (v3 : α → α → Prop) (v5 : α) (v4 : Nat × List (List α)) :
    PRECONDITION (add_side v3 v5 v4) →
    Arrow (ml_translator.Eq (Arrow a (Arrow a BOOL)) v3)
      (Arrow (ml_translator.Eq a v5)
        (Arrow (ml_translator.Eq (PAIR_TYPE NUM (LIST_TYPE (LIST_TYPE a))) v4)
          (PAIR_TYPE NUM (LIST_TYPE (LIST_TYPE a))))) add add_v := by
  obtain ⟨n,segs⟩ := v4
  intro side
  apply closure
  rintro R c ⟨rfl,hc⟩
  apply Eval_Fun
  rintro u x ⟨rfl,hu⟩
  apply Eval_Fun
  rintro t q ⟨rfl,ht⟩
  obtain ⟨w,y,rfl,hw,hy⟩ := ht
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  rw [add]
  have pushSeg := add_seg_v_thm a v3 [v5] segs n (side n segs rfl)
  exact pairEval (Eval_NUM_ADD _ _ _ n 1 (variableEval hw rfl) (Eval_Val_NUM _ 1))
    (applyArg (applyArg (applyArg (call (pushSeg v3) rfl (restrictArg (variableEval hc rfl)))
      (restrictArg (consEval rfl (variableEval hu rfl) (nilEval a rfl))))
      (restrictArg (variableEval hy rfl))) (restrictArg (variableEval hw rfl)))

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ LIST_TYPE a ⟶ LIST_TYPE (LIST_TYPE a) ⟶ LIST_TYPE a) mrg_all mrg_all_v -/
theorem mrg_all_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a)))
      mrg_all mrg_all_v := by
  apply arrow3
  intro le xs ys
  induction ys generalizing xs with
  | nil =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    apply funStep
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hu rfl
  | cons y ys ih =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    apply funStep
    intro t ht
    obtain ⟨v₁,v₂,rfl,hy,hys⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact appStep (appStep (call (ih (mrg le xs y)) rfl (variableEval hc rfl))
      (applyArg (applyArg (call (mrg_v_thm a le) rfl (variableEval hc rfl))
        (variableEval hu rfl)) (variableEval hy rfl))) (variableEval hys rfl)

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ PAIR_TYPE b (LIST_TYPE (LIST_TYPE a)) ⟶ LIST_TYPE a) sort sort_1_v -/
theorem sort_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (PAIR_TYPE b (LIST_TYPE (LIST_TYPE a))) (LIST_TYPE a))
      sort sort_1_v := by
  apply closure
  intro le c hc
  apply Eval_Fun
  rintro w ⟨size,segs⟩ ⟨t,u,rfl,ht,hu⟩
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  rw [sort]
  exact applyArg (applyArg (call (mrg_all_v_thm a le) rfl (variableEval hc rfl))
    (nilEval a rfl)) (variableEval hu rfl)

/- HOL4: !leq size segs m. sortable_inv leq (size,segs) m ⇒ EVERY (SORTED leq) segs -/
theorem sortable_inv_sorted : ∀ (leq : α → α → Prop) (size : Nat) (segs : List (List α)) (m : Nat),
    sortable_inv leq (size, segs) m → EVERY (SORTED leq) segs := by
  intro R size
  induction size using Nat.strongRecOn with
  | ind k ih =>
    intro segs m inv
    cases segs with
    | nil => trivial
    | cons x xs =>
      rw [sortable_inv] at inv
      split at inv
      · contradiction
      split at inv
      · exact ih _ (by omega) _ _ inv
      · exact ⟨inv.2.1, ih _ (by omega) _ _ inv.2.2⟩

/- HOL4: !leq xs ys.
  WeakLinearOrder leq ∧ SORTED leq xs ∧ SORTED leq ys
  ⇒
  SORTED leq (mrg leq xs ys) -/
theorem mrg_sorted : ∀ (leq : α → α → Prop) (xs ys : List α),
    WeakLinearOrder leq ∧ SORTED leq xs ∧ SORTED leq ys → SORTED leq (mrg leq xs ys) := by
  intro R xs ys
  have tailS : ∀ a (as : List α), SORTED R (a :: as) → SORTED R as := by
    intro a as h
    cases as with
    | nil => trivial
    | cons => exact h.2
  have prepend : ∀ a (bs cs : List α), SORTED R (a :: bs) → SORTED R (a :: cs) →
      SORTED R (mrg R bs cs) → SORTED R (a :: mrg R bs cs) := by
    intro a bs cs hb hc hm
    cases bs with
    | nil => simpa [mrg] using hc
    | cons b bs =>
      cases cs with
      | nil => simpa [mrg] using hb
      | cons c cs =>
        rw [mrg] at hm ⊢
        split at hm <;> simp_all only [if_pos, if_neg]
        · exact ⟨hb.1, hm⟩
        · exact ⟨hc.1, hm⟩
  induction xs generalizing ys with
  | nil => rw [mrg]; exact fun h => h.2.2
  | cons x xs ih =>
    induction ys with
    | nil => rw [mrg]; exact fun h => h.2.1
    | cons y ys jh =>
      rintro ⟨ord, hx, hy⟩
      rw [mrg]
      split
      · rename_i e
        exact prepend _ _ _ hx ⟨e, hy⟩ (ih _ ⟨ord, tailS _ _ hx, hy⟩)
      · rename_i e
        exact prepend _ _ _ ⟨((okasaki_misc.WeakLinearOrder_neg _ _ _ ord).mp e).1, hx⟩ hy
          (jh ⟨ord, hx, tailS _ _ hy⟩)

/- HOL4: !leq xs ys. PERM (mrg leq xs ys) (xs++ys) -/
theorem mrg_perm : ∀ (leq : α → α → Prop) (xs ys : List α), PERM (mrg leq xs ys) (xs ++ ys) := by
  intro R xs ys
  apply okasaki_misc.perm_to_list_to_bag
  rw [okasaki_misc.list_to_bag_append]
  induction xs generalizing ys with
  | nil => funext z; simp [mrg, list_to_bag, BAG_UNION, EMPTY_BAG]
  | cons x xs ih =>
    induction ys with
    | nil => funext z; simp [mrg, list_to_bag, BAG_UNION, EMPTY_BAG]
    | cons y ys jh =>
      rw [mrg]
      split
      · rw [list_to_bag, ih]
        funext z
        by_cases e : z = x <;> simp [list_to_bag, BAG_INSERT, BAG_UNION, e, Nat.add_right_comm]
      · rw [list_to_bag, jh]
        funext z
        by_cases e : z = y <;> simp [list_to_bag, BAG_INSERT, BAG_UNION, e, Nat.add_assoc]

/- HOL4: !leq xs ys. LENGTH (mrg leq xs ys) = LENGTH xs + LENGTH ys -/
theorem mrg_length : ∀ (leq : α → α → Prop) (xs ys : List α),
    LENGTH (mrg leq xs ys) = LENGTH xs + LENGTH ys := by
  intro R xs ys
  induction xs generalizing ys with
  | nil => simp [mrg, LENGTH]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mrg, LENGTH]
    | cons y ys jh =>
      rw [mrg]
      split <;> simp only [LENGTH, List.length_cons] at * <;> specialize ih (y :: ys) <;>
        simp only [List.length_cons] at ih <;> omega

/- HOL4: !leq xs ys.
  list_to_bag (mrg leq xs ys) = BAG_UNION (list_to_bag xs) (list_to_bag ys) -/
theorem mrg_bag : ∀ (leq : α → α → Prop) (xs ys : List α),
    list_to_bag (mrg leq xs ys) = BAG_UNION (list_to_bag xs) (list_to_bag ys) := by
  intro R xs ys
  rw [okasaki_misc.list_to_bag_to_perm _ _ (mrg_perm R xs ys), okasaki_misc.list_to_bag_append]

/- HOL4: !leq size segs n seg.
  WeakLinearOrder leq ∧
  (n ≠ 0) ∧
  sortable_inv leq (size,segs) n ∧
  SORTED leq seg ∧
  (LENGTH seg = n)
  ⇒
  sortable_inv leq (size+1, add_seg leq seg segs size) n -/
theorem add_seg_sub_inv : ∀ (leq : α → α → Prop) (size : Nat) (segs : List (List α)) (n : Nat) (seg : List α),
    WeakLinearOrder leq ∧ n ≠ 0 ∧ sortable_inv leq (size, segs) n ∧ SORTED leq seg ∧ LENGTH seg = n →
      sortable_inv leq (size + 1, add_seg leq seg segs size) n := by
  intro R size
  induction size using Nat.strongRecOn with
  | ind k ih =>
    rintro segs n seg ⟨ord, nz, inv, hs, len⟩
    rw [add_seg]
    split
    · rename_i e
      rw [sortable_inv, if_neg (by omega), if_neg (by omega), show (k + 1) / 2 = k / 2 by omega]
      refine ⟨len, hs, ?_⟩
      cases segs with
      | nil =>
        rw [sortable_inv] at inv ⊢
        omega
      | cons a l =>
        rw [sortable_inv] at inv
        split at inv
        · contradiction
        exact inv
    · rename_i e
      cases segs with
      | nil => rw [sortable_inv] at inv; omega
      | cons a l =>
        rw [sortable_inv, if_neg (by omega), if_neg e] at inv
        have recInv := ih (k / 2) (by omega) l (n * 2) (mrg R seg a)
          ⟨ord, by omega, inv.2.2, mrg_sorted _ _ _ ⟨ord, hs, inv.2.1⟩,
           by rw [mrg_length, len, inv.1]; omega⟩
        simp only [HD, TL]
        generalize add_seg R (mrg R seg a) l (k / 2) = zs at *
        cases zs with
        | nil => rw [sortable_inv] at recInv; omega
        | cons =>
          rw [sortable_inv, if_neg (by omega), if_pos (by omega), show (k + 1) / 2 = k / 2 + 1 by omega]
          exact recInv

/- HOL4: !leq size segs n seg SIZE.
  sortable_inv leq (size,segs) n
  ⇒
  (sortable_to_bag (SIZE, add_seg leq seg segs size) =
   BAG_UNION (list_to_bag seg) (sortable_to_bag (SIZE-LENGTH seg,segs))) -/
theorem add_seg_bag : ∀ (leq : α → α → Prop) (size : Nat) (segs : List (List α)) (n : Nat) (seg : List α)
    (SIZE : Nat), sortable_inv leq (size, segs) n →
      sortable_to_bag (SIZE, add_seg leq seg segs size) =
        BAG_UNION (list_to_bag seg) (sortable_to_bag (SIZE - LENGTH seg, segs)) := by
  intro R size
  induction size using Nat.strongRecOn with
  | ind k ih =>
    intro segs n seg total inv
    rw [add_seg]
    split
    · rw [sortable_to_bag]
    · rename_i e
      cases segs with
      | nil => rw [sortable_inv] at inv; omega
      | cons a l =>
        rw [sortable_inv, if_neg (by omega), if_neg e] at inv
        simp only [HD, TL]
        rw [ih _ (by omega) _ _ _ _ inv.2.2, mrg_bag, mrg_length, sortable_to_bag,
            Nat.sub_sub]
        funext z
        simp [BAG_UNION, Nat.add_assoc]

/- HOL4: !leq x size segs.
  sortable_inv leq (size,segs) 1
  ⇒
  (sortable_to_bag (add leq x (size, segs)) =
   BAG_INSERT x (sortable_to_bag (size, segs))) -/
theorem add_bag : ∀ (leq : α → α → Prop) (x : α) (size : Nat) (segs : List (List α)),
    sortable_inv leq (size, segs) 1 →
      sortable_to_bag (add leq x (size, segs)) = BAG_INSERT x (sortable_to_bag (size, segs)) := by
  intro R x k segs h
  rw [add, add_seg_bag _ _ _ _ _ _ h]
  funext z
  by_cases e : z = x <;> simp [LENGTH, list_to_bag, BAG_UNION, BAG_INSERT, EMPTY_BAG, e, Nat.add_comm]

/- HOL4: !leq x size segs.
  WeakLinearOrder leq ∧ sortable_inv leq (size,segs) 1
  ⇒
  sortable_inv leq (add leq x (size,segs)) 1 -/
theorem add_correct : ∀ (leq : α → α → Prop) (x : α) (size : Nat) (segs : List (List α)),
    WeakLinearOrder leq ∧ sortable_inv leq (size, segs) 1 →
      sortable_inv leq (add leq x (size, segs)) 1 := by
  rintro R x k segs ⟨ord, inv⟩
  exact add_seg_sub_inv _ _ _ _ [x] ⟨ord, by decide, inv, trivial, rfl⟩

/- HOL4: !leq xs segs.
  WeakLinearOrder leq ∧
  EVERY (SORTED leq) segs ∧ SORTED leq xs
  ⇒
  SORTED leq (mrg_all leq xs segs) -/
theorem mrg_all_sorted : ∀ (leq : α → α → Prop) (xs : List α) (segs : List (List α)),
    WeakLinearOrder leq ∧ EVERY (SORTED leq) segs ∧ SORTED leq xs → SORTED leq (mrg_all leq xs segs) := by
  intro R xs segs
  induction segs generalizing xs with
  | nil => exact fun h => h.2.2
  | cons a l ih =>
    rintro ⟨ord, h, hs⟩
    exact ih _ ⟨ord, h.2, mrg_sorted _ _ _ ⟨ord, hs, h.1⟩⟩

/- HOL4: !leq xs segs. PERM (mrg_all leq xs segs) (xs++FLAT segs) -/
theorem mrg_all_perm : ∀ (leq : α → α → Prop) (xs : List α) (segs : List (List α)),
    PERM (mrg_all leq xs segs) (xs ++ FLAT segs) := by
  intro R xs segs
  induction segs generalizing xs with
  | nil => simp [mrg_all, FLAT, PERM]
  | cons a l ih =>
    apply okasaki_misc.perm_to_list_to_bag
    rw [mrg_all, okasaki_misc.list_to_bag_to_perm _ _ (ih _), FLAT]
    simp only [okasaki_misc.list_to_bag_append, mrg_bag]
    funext x
    simp [BAG_UNION, Nat.add_assoc]

/- HOL4: !leq size segs.
  WeakLinearOrder leq ∧ sortable_inv leq (size,segs) 1
  ⇒
  SORTED leq (sort leq (size,segs)) -/
theorem sort_sorted : ∀ (leq : α → α → Prop) (size : Nat) (segs : List (List α)),
    WeakLinearOrder leq ∧ sortable_inv leq (size, segs) 1 → SORTED leq (sort leq (size, segs)) := by
  rintro R k segs ⟨ord, h⟩
  exact mrg_all_sorted R [] segs ⟨ord, sortable_inv_sorted _ _ _ _ h, trivial⟩

/- HOL4: !size segs. sortable_to_bag (size,segs) = list_to_bag (FLAT segs) -/
theorem sortable_to_bag_lem : ∀ (size : Nat) (segs : List (List α)),
    sortable_to_bag (size, segs) = list_to_bag (FLAT segs) := by
  intro k segs
  induction segs generalizing k with
  | nil => simp [sortable_to_bag, FLAT, list_to_bag]
  | cons => simp [sortable_to_bag, FLAT, okasaki_misc.list_to_bag_append, *]

/- HOL4: !leq x size segs.
  list_to_bag (sort leq (size,segs)) = sortable_to_bag (size,segs) -/
theorem sort_bag : ∀ (leq : α → α → Prop) (_x : β) (size : Nat) (segs : List (List α)),
    list_to_bag (sort leq (size, segs)) = sortable_to_bag (size, segs) := by
  intro R x k segs
  rw [sort, sortable_to_bag_lem, okasaki_misc.list_to_bag_to_perm _ _ (mrg_all_perm R [] segs)]
  rfl

/- HOL4: !leq size segs n seg.
  sortable_inv leq (size,segs) n ⇒ add_seg_side leq seg segs size -/
theorem add_seg_side_thm : ∀ (leq : α → α → Prop) (size : Nat) (segs : List (List α)) (n : Nat) (seg : List α),
    sortable_inv leq (size, segs) n → add_seg_side leq seg segs size := by
  intro R size
  induction size using Nat.strongRecOn with
  | ind k ih =>
    intro segs n seg inv
    rw [add_seg_side]
    refine ⟨trivial, fun i e => ?_⟩
    cases segs with
    | nil => rw [sortable_inv] at inv; omega
    | cons a l =>
      rw [sortable_inv, if_neg (by omega), if_neg (by omega)] at inv
      exact ⟨⟨⟨trivial, ih _ (by omega) l _ _ inv.2.2⟩, trivial⟩, by simp⟩

/- HOL4: !leq x size segs n.
  sortable_inv leq (size,segs) n ⇒ add_side leq x (size,segs) -/
theorem add_side_thm : ∀ (leq : α → α → Prop) (x : α) (size : Nat) (segs : List (List α)) (n : Nat),
    sortable_inv leq (size, segs) n → add_side leq x (size, segs) := by
  intro R x k segs n inv a l e
  cases e
  exact add_seg_side_thm _ _ _ _ _ inv

end BottomUpMergeSort

