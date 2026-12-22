-- Translation of CakeML `translator/okasaki-examples/BatchedQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartC.Eval
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace BatchedQueue
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  queue = QUEUE ('a list) ('a list) -/
inductive queue (α : Type) where
  | QUEUE : (List α) → (List α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.QUEUE [] []⟩
export queue (QUEUE)
/- HOL4: ∀a0 a1 f. queue_CASE (QUEUE a0 a1) f = f a0 a1 -/
def queue_CASE {α ρ : Type} : queue α → ((List α) → (List α) → ρ) → ρ
  | .QUEUE a0 a1, f => f a0 a1
/- HOL4: ∀f0 a0 a1. queue_size f0 (QUEUE a0 a1) = 1 + list_size f0 a0 + list_size f0 a1 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .QUEUE a0 a1 => (1 + (HOL.list_size f0 a0)) + (HOL.list_size f0 a1)
/- HOL4: queueMAP f (QUEUE a0 a1) = QUEUE (MAP f a0) (MAP f a1) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .QUEUE a0 a1 => QUEUE (MAP f a0) (MAP f a1)
/- HOL4: queueSET (QUEUE a0 a1) = set a0 ∪ set a1 -/
def queueSET {α : Type} : queue α → set α
  | .QUEUE a0 a1 => UNION (LIST_TO_SET a0) (LIST_TO_SET a1)
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((List α) × (List α)) → queue α
  | (x0, x1) => .QUEUE x0 x1
def Aux.queue_to {α : Type} : queue α → ((List α) × (List α))
  | .QUEUE x0 x1 => (x0, x1)
def Aux.queue_layerSET {α : Type} : ((List α) × (List α)) → set α
  | (x0, x1) => (UNION (LIST_TO_SET x0) (LIST_TO_SET x1))
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
/- HOL4: ∀f. queueMAP f = queue_ABS ∘ (MAP f ## MAP f) ∘ queue_REP -/
/- HOL4: queueSET = S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND) ∘ queue_REP -/
structure Aux.queueFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((List α) × (List α))) (queue α)
  natural : ∀ {α β : Type} (f : α → β) (x : queue α),
    queueMAP f x = (bij β).abs ((Prod.map (List.map f) (List.map f)) ((bij α).rep x))
  support : ∀ {α : Type} (x : queue α), queueSET x = Aux.queue_layerSET ((bij α).rep x)
def Aux.queue_family : Aux.queueFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.queue_from, Aux.queue_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by intro α x; cases x <;> rfl⟩⟩
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_ABS {α : Type} : ((List α) × (List α)) → queue α := (Aux.queue_family.bij α).abs
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_REP {α : Type} : queue α → ((List α) × (List α)) := (Aux.queue_family.bij α).rep
/- HOL4: queue_CONS = queue_ABS -/
def queue_CONS {α : Type} : ((List α) × (List α)) → queue α := queue_ABS
/- HOL4: empty = QUEUE [] [] -/
def empty : queue α :=
  QUEUE [] []
/- HOL4: (is_empty (QUEUE [] xs) ⇔ T) ∧ (is_empty (QUEUE (v4::v5) v1) ⇔ F) -/
def is_empty : queue α → Prop
  | .QUEUE [] xs => True
  | .QUEUE (v4 :: v5) v1 => False
/- HOL4: checkf (QUEUE [] xs) = QUEUE (REVERSE xs) [] ∧ checkf (QUEUE (v4::v5) v1) = QUEUE (v4::v5) v1 -/
def checkf : queue α → queue α
  | .QUEUE [] xs => QUEUE (REVERSE xs) []
  | .QUEUE (v4 :: v5) v1 => QUEUE (v4 :: v5) v1
/- HOL4: ∀f r x. snoc (QUEUE f r) x = checkf (QUEUE f (x::r)) -/
def snoc : queue α → α → queue α
  | .QUEUE f r, x => checkf (QUEUE f (x :: r))
/- HOL4: head = WFREC (@R. WF R) (λhead a. case a of QUEUE [] r => ARB | QUEUE (x::f) r => I x) -/
/- HOL4: head (QUEUE (x::f) r) = x -/
def head [Nonempty α] : queue α → α
  | .QUEUE (x :: f) r => x
  | _ => ARB
/- HOL4: tail = WFREC (@R. WF R) (λtail a. case a of QUEUE [] r => ARB | QUEUE (x::f) r => I (checkf (QUEUE f r))) -/
/- HOL4: tail (QUEUE (x::f) r) = checkf (QUEUE f r) -/
def tail : queue α → queue α
  | .QUEUE (x :: f) r => checkf (QUEUE f r)
  | _ => ARB
/- HOL4: ∀q xs ys. queue_inv q (QUEUE xs ys) ⇔ q = xs ++ REVERSE ys ∧ (xs = [] ⇒ ys = []) -/
def queue_inv (q : List α) : queue α → Prop
  | .QUEUE xs ys => (q = (xs ++ (REVERSE ys))) ∧ ((xs = []) → (ys = []))
/- HOL4: ∀v. head_side v ⇔ (∃r f x. v = QUEUE (x::f) r) ∧ ∀v3. v ≠ QUEUE [] v3 -/
def head_side (v : queue α) : Prop :=
  (∃ r f x, v = (QUEUE (x :: f) r)) ∧ (∀ v3, v ≠ (QUEUE [] v3))
/- HOL4: ∀v. tail_side v ⇔ (∃r f x. v = QUEUE (x::f) r) ∧ ∀v3. v ≠ QUEUE [] v3 -/
def tail_side (v : queue α) : Prop :=
  (∃ r f x, v = (QUEUE (x :: f) r)) ∧ (∀ v3, v ≠ (QUEUE [] v3))
/- HOL4: ∀t_'a_v l l0.
    BATCHEDQUEUE_QUEUE_v t_'a_v (QUEUE l l0) = Conv (SOME (TypeStamp «Queue» 6 0)) [LIST_v t_'a_v l; LIST_v t_'a_v l0] -/
def BATCHEDQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .QUEUE l l0 => Conv (some (TypeStamp (mlit "Queue") 6 0)) [LIST_v t_'a_v l, LIST_v t_'a_v l0]
/- HOL4: ∀a x_2_x1_1_ x_1_x1_2_ v.
    BATCHEDQUEUE_QUEUE_TYPE a (QUEUE x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Queue» 6 0)) [v1_1; v1_2] ∧ LIST_TYPE a x_2_x1_1_ v1_1 ∧ LIST_TYPE a x_1_x1_2_ v1_2 -/
def BATCHEDQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .QUEUE x_2_x1_1_ x_1_x1_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Queue") 6 0)) [v1_1, v1_2])) ∧ ((LIST_TYPE a x_2_x1_1_ v1_1) ∧ (LIST_TYPE a x_1_x1_2_ v1_2))
/- HOL4: empty_v, specified by the saved theorem BATCHEDQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := BATCHEDQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: BatchedQueue_env = write_cons «Queue» (2,TypeStamp «Queue» 6 0) ListProg_env_81 -/
def BatchedQueue_env : sem_env v :=
  write_cons (mlit "Queue") (2, TypeStamp (mlit "Queue") 6 0) ListProg_env_81
/- HOL4: BatchedQueue_env_0 = write «empty» empty_v BatchedQueue_env -/
def BatchedQueue_env_0 : sem_env v :=
  write (mlit "empty") empty_v BatchedQueue_env
/- HOL4: is_empty_v =
  Closure (merge_env BatchedQueue_env_0 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]) -/
def is_empty_v : v :=
  Closure (merge_env BatchedQueue_env_0 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])])
/- HOL4: BatchedQueue_env_1 = write «is_empty» is_empty_v BatchedQueue_env_0 -/
def BatchedQueue_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v BatchedQueue_env_0
/- HOL4: checkf_v =
  Closure (merge_env BatchedQueue_env_1 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Queue»))
               [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Queue»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v3»)])])]) -/
def checkf_v : v :=
  Closure (merge_env BatchedQueue_env_1 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Queue"))) [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Queue"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))])])])
/- HOL4: BatchedQueue_env_2 = write «checkf» checkf_v BatchedQueue_env_1 -/
def BatchedQueue_env_2 : sem_env v :=
  write (mlit "checkf") checkf_v BatchedQueue_env_1
/- HOL4: snoc_1_v =
  Closure (merge_env BatchedQueue_env_2 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Queue»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [Var (Short «checkf»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]]])])) -/
def snoc_1_v : v :=
  Closure (merge_env BatchedQueue_env_2 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "checkf")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))]]])]))
/- HOL4: BatchedQueue_env_3 = write «snoc_1» snoc_1_v BatchedQueue_env_2 -/
def BatchedQueue_env_3 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v BatchedQueue_env_2
/- HOL4: head_v =
  Closure (merge_env BatchedQueue_env_3 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))])]) -/
def head_v : v :=
  Closure (merge_env BatchedQueue_env_3 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])])
/- HOL4: BatchedQueue_env_4 = write «head» head_v BatchedQueue_env_3 -/
def BatchedQueue_env_4 : sem_env v :=
  write (mlit "head") head_v BatchedQueue_env_3
/- HOL4: tail_v =
  Closure (merge_env BatchedQueue_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [Var (Short «checkf»); Con (SOME (Short «Queue»)) [Var (Short «v1»); Var (Short «v3»)]])])]) -/
def tail_v : v :=
  Closure (merge_env BatchedQueue_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "checkf")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))]])])])
/- HOL4: BatchedQueue_env_5 = write «tail» tail_v BatchedQueue_env_4 -/
def BatchedQueue_env_5 : sem_env v :=
  write (mlit "tail") tail_v BatchedQueue_env_4
/- HOL4: ∀ffi po.
    BatchedQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def BatchedQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    BatchedQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BatchedQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_tail_code : ast.exp
  temp_snoc_1_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_head_code : ast.exp
  temp_empty_code : ast.exp
  temp_checkf_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: BatchedQueue$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: BatchedQueue$@temp____snoc_1_code____ : exp -/
def temp_snoc_1_code : ast.exp := temporaryCode.temp_snoc_1_code
/- HOL4: BatchedQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: BatchedQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: BatchedQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: BatchedQueue$@temp____checkf_code____ : exp -/
def temp_checkf_code : ast.exp := temporaryCode.temp_checkf_code

/- HOL4: BATCHEDQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : BATCHEDQUEUE_QUEUE_TYPE a empty empty_v := by
  simp [BATCHEDQUEUE_QUEUE_TYPE, empty, empty_v, BATCHEDQUEUE_QUEUE_v, LIST_TYPE, LIST_v]

/- HOL4: (BATCHEDQUEUE_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (BATCHEDQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  apply closure
  rintro ⟨f,r⟩ w hw
  obtain ⟨u,t,rfl,hf,hr⟩ := hw
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  cases f with
  | nil =>
    rw [LIST_TYPE] at hf
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_T _
  | cons x xs =>
    obtain ⟨y,z,rfl,hx,hxs⟩ := hf
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_F _

/- HOL4: (BATCHEDQUEUE_QUEUE_TYPE a ⟶ BATCHEDQUEUE_QUEUE_TYPE a) checkf checkf_v -/
theorem checkf_v_thm (a : α → v → Prop) :
    Arrow (BATCHEDQUEUE_QUEUE_TYPE a) (BATCHEDQUEUE_QUEUE_TYPE a) checkf checkf_v := by
  have revAcc : Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a))
      (fun xs ys => xs.reverse ++ ys) ListProg.rev_v := by
    intro xs
    induction xs with
    | nil =>
      apply recur
      intro w hw
      rw [LIST_TYPE] at hw
      subst w
      apply Eval_Fun
      intro t ys hy
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact variableEval hy rfl
    | cons x xs ih =>
      apply recur
      intro w hw
      obtain ⟨u,v',rfl,hx,hxs⟩ := hw
      apply Eval_Fun
      intro t ys hy
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact applyArg (call ih rfl (variableEval hxs rfl))
        (consEval rfl (variableEval hx rfl) (variableEval hy rfl))
  have rev : Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE ListProg.reverse_v := by
    apply closure
    intro xs w hw
    rw [REVERSE, ← List.append_nil xs.reverse]
    exact applyArg (call (revAcc xs) rfl (variableEval hw rfl)) (nilEval a rfl)
  apply closure
  rintro ⟨f,r⟩ w hw
  obtain ⟨u,t,rfl,hf,hr⟩ := hw
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  cases f with
  | nil =>
    rw [LIST_TYPE] at hf
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conTwo rfl (applyArg (moduleEval rev rfl) (variableEval hr rfl))
      (nilEval a rfl) (fun x y h g => ⟨x,y,rfl,h,g⟩)
  | cons x xs =>
    obtain ⟨y,z,rfl,hx,hxs⟩ := hf
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conTwo rfl (consEval rfl (variableEval hx rfl) (variableEval hxs rfl))
      (variableEval hr rfl) (fun x y h g => ⟨x,y,rfl,h,g⟩)

/- HOL4: (BATCHEDQUEUE_QUEUE_TYPE a ⟶ a ⟶ BATCHEDQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm (a : α → v → Prop) :
    Arrow (BATCHEDQUEUE_QUEUE_TYPE a) (Arrow a (BATCHEDQUEUE_QUEUE_TYPE a)) snoc snoc_1_v := by
  apply closure
  rintro ⟨f,r⟩ w hw
  obtain ⟨u,t,rfl,hf,hr⟩ := hw
  apply Eval_Fun
  intro y x hx
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact call (checkf_v_thm a (QUEUE f (x::r))) rfl
    (conTwo rfl (variableEval hf rfl) (consEval rfl (variableEval hx rfl)
      (variableEval hr rfl)) (fun x y h g => ⟨x,y,rfl,h,g⟩))

/- HOL4: hypotheses: PRECONDITION (head_side v)
   conclusion: (Eq (BATCHEDQUEUE_QUEUE_TYPE a) v ⟶ a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v : queue α) :
    PRECONDITION (head_side v) →
    Arrow (ml_translator.Eq (BATCHEDQUEUE_QUEUE_TYPE a) v) a head head_v := by
  rintro ⟨⟨r,f,x,rfl⟩,_⟩
  apply closure
  rintro q w ⟨rfl, hw⟩
  obtain ⟨u,t,rfl,hf,hr⟩ := hw
  obtain ⟨y,z,rfl,hx,hxs⟩ := hf
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact variableEval hx rfl

/- HOL4: hypotheses: PRECONDITION (tail_side v)
   conclusion: (Eq (BATCHEDQUEUE_QUEUE_TYPE a) v ⟶ BATCHEDQUEUE_QUEUE_TYPE a) tail tail_v -/
theorem tail_v_thm (a : α → v → Prop) (v : queue α) :
    PRECONDITION (tail_side v) →
    Arrow (ml_translator.Eq (BATCHEDQUEUE_QUEUE_TYPE a) v) (BATCHEDQUEUE_QUEUE_TYPE a) tail tail_v := by
  rintro ⟨⟨r,f,x,rfl⟩,_⟩
  apply closure
  rintro q w ⟨rfl, hw⟩
  obtain ⟨u,t,rfl,hf,hr⟩ := hw
  obtain ⟨y,z,rfl,hx,hxs⟩ := hf
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact call (checkf_v_thm a (QUEUE f r)) rfl
    (conTwo rfl (variableEval hxs rfl) (variableEval hr rfl) (fun x y h g => ⟨x,y,rfl,h,g⟩))

/- HOL4: !xs. queue_inv xs empty = (xs = []) -/
theorem empty_thm : ∀ xs : List α, queue_inv xs empty ↔ xs = [] := by
  simp [queue_inv, empty, REVERSE]

/- HOL4: !q xs. queue_inv xs q ==> (is_empty q = (xs = [])) -/
theorem is_empty_thm : ∀ (q : queue α) (xs : List α), queue_inv xs q → (is_empty q ↔ xs = []) := by
  rintro ⟨(_ | ⟨x, f⟩), r⟩ xs <;> simp [is_empty, queue_inv] <;> grind

/- HOL4: !q xs x. queue_inv xs q ==> queue_inv (xs ++ [x]) (snoc q x) -/
theorem snoc_thm : ∀ (q : queue α) (xs : List α) (x : α),
    queue_inv xs q → queue_inv (xs ++ [x]) (snoc q x) := by
  rintro ⟨f, r⟩ xs x ⟨rfl, _⟩
  cases f <;> simp [snoc, checkf, queue_inv, REVERSE]

/- HOL4: !q x xs. queue_inv (x::xs) q ==> (head q = x) -/
theorem head_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → head q = x := by
  rintro ⟨f, r⟩ x xs
  cases f <;> simp [queue_inv, head] <;> grind

/- HOL4: !q x xs. queue_inv (x::xs) q ==> queue_inv xs (tail q) -/
theorem tail_thm : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → queue_inv xs (tail q) := by
  rintro ⟨f, r⟩ x xs
  cases f with
  | nil => simp [queue_inv]; grind
  | cons y f =>
    cases f <;> simp [queue_inv, tail, checkf, REVERSE] <;> grind

end BatchedQueue

