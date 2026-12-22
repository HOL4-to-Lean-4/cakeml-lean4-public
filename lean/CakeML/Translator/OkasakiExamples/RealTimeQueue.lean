-- Translation of CakeML `translator/okasaki-examples/RealTimeQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace RealTimeQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  queue = QUEUE ('a list) ('a list) ('a list) -/
inductive queue (α : Type) where
  | QUEUE : (List α) → (List α) → (List α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.QUEUE [] [] []⟩
export queue (QUEUE)
/- HOL4: ∀a0 a1 a2 f. queue_CASE (QUEUE a0 a1 a2) f = f a0 a1 a2 -/
def queue_CASE {α ρ : Type} : queue α → ((List α) → (List α) → (List α) → ρ) → ρ
  | .QUEUE a0 a1 a2, f => f a0 a1 a2
/- HOL4: ∀f0 a0 a1 a2. queue_size f0 (QUEUE a0 a1 a2) = 1 + list_size f0 a0 + list_size f0 a1 + list_size f0 a2 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .QUEUE a0 a1 a2 => ((1 + (HOL.list_size f0 a0)) + (HOL.list_size f0 a1)) + (HOL.list_size f0 a2)
/- HOL4: queueMAP f (QUEUE a0 a1 a2) = QUEUE (MAP f a0) (MAP f a1) (MAP f a2) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .QUEUE a0 a1 a2 => QUEUE (MAP f a0) (MAP f a1) (MAP f a2)
/- HOL4: queueSET (QUEUE a0 a1 a2) = set a0 ∪ (set a1 ∪ set a2) -/
def queueSET {α : Type} : queue α → set α
  | .QUEUE a0 a1 a2 => UNION (LIST_TO_SET a0) (UNION (LIST_TO_SET a1) (LIST_TO_SET a2))
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((List α) × (List α) × (List α)) → queue α
  | (x0, x1, x2) => .QUEUE x0 x1 x2
def Aux.queue_to {α : Type} : queue α → ((List α) × (List α) × (List α))
  | .QUEUE x0 x1 x2 => (x0, x1, x2)
def Aux.queue_layerSET {α : Type} : ((List α) × (List α) × (List α)) → set α
  | (x0, x1, x2) => (UNION (UNION (LIST_TO_SET x0) (LIST_TO_SET x1)) (LIST_TO_SET x2))
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
/- HOL4: ∀f. queueMAP f = queue_ABS ∘ (MAP f ## MAP f ## MAP f) ∘ queue_REP -/
/- HOL4: queueSET =
  S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
    (BIMG (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND) ∘ queue_REP -/
structure Aux.queueFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((List α) × (List α) × (List α))) (queue α)
  natural : ∀ {α β : Type} (f : α → β) (x : queue α),
    queueMAP f x = (bij β).abs ((Prod.map (List.map f) (Prod.map (List.map f) (List.map f))) ((bij α).rep x))
  support : ∀ {α : Type} (x : queue α), queueSET x = Aux.queue_layerSET ((bij α).rep x)
def Aux.queue_family : Aux.queueFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.queue_from, Aux.queue_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by
    intro α x
    cases x <;> first
      | rfl
      | (funext y; simp [Aux.queue_to, queueSET, Aux.queue_layerSET, UNION, INSERT, EMPTY, or_assoc])⟩⟩
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_ABS {α : Type} : ((List α) × (List α) × (List α)) → queue α := (Aux.queue_family.bij α).abs
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_REP {α : Type} : queue α → ((List α) × (List α) × (List α)) := (Aux.queue_family.bij α).rep
/- HOL4: queue_CONS = queue_ABS -/
def queue_CONS {α : Type} : ((List α) × (List α) × (List α)) → queue α := queue_ABS
/- HOL4: empty = QUEUE [] [] [] -/
def empty : queue α :=
  QUEUE [] [] []
/- HOL4: (is_empty (QUEUE [] v0 v1) ⇔ T) ∧ (is_empty (QUEUE (v8::v9) v3 v4) ⇔ F) -/
def is_empty : queue α → Prop
  | .QUEUE [] v0 v1 => True
  | .QUEUE (v8 :: v9) v3 v4 => False
/- HOL4: rotate =
  WFREC (@R. WF R ∧ ∀x a y ys xs. R (QUEUE xs ys (y::a)) (QUEUE (x::xs) (y::ys) a))
    (λrotate a'.
       case a' of
         QUEUE v [] a => ARB
       | QUEUE [] (y::v0) a => I (y::a)
       | QUEUE (x::xs) (y::v0) a => I (x::rotate (QUEUE xs v0 (y::a)))) -/
/- HOL4: (∀y v0 a. rotate (QUEUE [] (y::v0) a) = y::a) ∧
  ∀ys y xs x a. rotate (QUEUE (x::xs) (y::ys) a) = x::rotate (QUEUE xs ys (y::a)) -/
def rotate : queue α → List α
  | .QUEUE [] (y :: v0) a => y :: a
  | .QUEUE (x :: xs) (y :: ys) a => x :: (rotate (QUEUE xs ys (y :: a)))
  | _ => ARB
/- HOL4: exec (QUEUE f r (x::s)) = QUEUE f r s ∧ exec (QUEUE f r []) = (let f = rotate (QUEUE f r []) in QUEUE f [] f) -/
def exec : queue α → queue α
  | .QUEUE f r (x :: s) => QUEUE f r s
  | .QUEUE f r [] => let f := rotate (QUEUE f r []); QUEUE f [] f
/- HOL4: ∀f r s x. snoc (QUEUE f r s) x = exec (QUEUE f (x::r) s) -/
def snoc : queue α → α → queue α
  | .QUEUE f r s, x => exec (QUEUE f (x :: r) s)
/- HOL4: head = WFREC (@R. WF R) (λhead a. case a of QUEUE [] r s => ARB | QUEUE (x::f) r s => I x) -/
/- HOL4: head (QUEUE (x::f) r s) = x -/
def head [Nonempty α] : queue α → α
  | .QUEUE (x :: f) r s => x
  | _ => ARB
/- HOL4: tail = WFREC (@R. WF R) (λtail a. case a of QUEUE [] r s => ARB | QUEUE (x::f) r s => I (exec (QUEUE f r s))) -/
/- HOL4: tail (QUEUE (x::f) r s) = exec (QUEUE f r s) -/
def tail : queue α → queue α
  | .QUEUE (x :: f) r s => exec (QUEUE f r s)
  | _ => ARB
/- HOL4: ∀d q f r s. prop d q (QUEUE f r s) ⇔ q = f ++ REVERSE r ∧ LENGTH s + LENGTH r = LENGTH f + d -/
def prop : Nat → List α → queue α → Prop
  | d, q, .QUEUE f r s => (q = (f ++ (REVERSE r))) ∧ (((LENGTH s) + (LENGTH r)) = ((LENGTH f) + d))
/- HOL4: ∀q f r s. queue_inv q (QUEUE f r s) ⇔ prop 0 q (QUEUE f r s) -/
def queue_inv : List α → queue α → Prop
  | q, .QUEUE f r s => prop 0 q (QUEUE f r s)
/- HOL4: ∀a0.
    rotate_side a0 ⇔
    ((∃x3_a_ x2_v0_ x1_y_. a0 = QUEUE [] (x1_y_::x2_v0_) x3_a_) ∨
     ∃x6_a_ x5_ys_ x4_y'_ xs x. a0 = QUEUE (x::xs) (x4_y'_::x5_ys_) x6_a_) ∧
    ∀x13_v9_ x12_v8_ x11_v7_.
      a0 = QUEUE x13_v9_ x12_v8_ x11_v7_ ⇒
      ∀x10_v6_ x9_v5_.
        (x13_v9_ = [] ⇒ x12_v8_ = [] ⇒ F) ∧
        (x13_v9_ = x10_v6_::x9_v5_ ⇒
         ∀x8_v4_ x7_v3_.
           (x12_v8_ = [] ⇒ F) ∧ (x12_v8_ = x8_v4_::x7_v3_ ⇒ T ∧ rotate_side (QUEUE x9_v5_ x7_v3_ (x8_v4_::x11_v7_)))) -/
def rotate_side : queue α → Prop
  | .QUEUE [] (_ :: _) _ => True
  | .QUEUE (_ :: xs) (y :: ys) a => True ∧ rotate_side (.QUEUE xs ys (y :: a))
  | .QUEUE _ [] _ => False
/- HOL4: ∀v7. exec_side v7 ⇔ ∀v6 v5. v7 = QUEUE v6 v5 [] ⇒ rotate_side (QUEUE v6 v5 []) -/
def exec_side (v7 : queue α) : Prop :=
  ∀ v6 v5, (v7 = (QUEUE v6 v5 [])) → (rotate_side (QUEUE v6 v5 []))
/- HOL4: ∀v4 v5. snoc_1_side v4 v5 ⇔ ∀v3 v2 v1. v4 = QUEUE v3 v2 v1 ⇒ exec_side (QUEUE v3 (v5::v2) v1) -/
def snoc_1_side (v4 : queue α) (v5 : α) : Prop :=
  ∀ v3 v2 v1, (v4 = (QUEUE v3 v2 v1)) → (exec_side (QUEUE v3 (v5 :: v2) v1))
/- HOL4: ∀v. head_side v ⇔ (∃s r f x. v = QUEUE (x::f) r s) ∧ ∀v4 v3. v ≠ QUEUE [] v4 v3 -/
def head_side (v : queue α) : Prop :=
  (∃ s r f x, v = (QUEUE (x :: f) r s)) ∧ (∀ v4 v3, v ≠ (QUEUE [] v4 v3))
/- HOL4: ∀v. tail_side v ⇔
      (∃s r f x. v = QUEUE (x::f) r s) ∧
      ∀v5 v4 v3. v = QUEUE v5 v4 v3 ⇒ ∀v2 v1. v5 ≠ [] ∧ (v5 = v2::v1 ⇒ exec_side (QUEUE v1 v4 v3)) -/
def tail_side (v : queue α) : Prop :=
  (∃ s r f x, v = (QUEUE (x :: f) r s)) ∧ (∀ v5 v4 v3, (v = (QUEUE v5 v4 v3)) → (∀ v2 v1, (v5 ≠ []) ∧ ((v5 = (v2 :: v1)) → (exec_side (QUEUE v1 v4 v3)))))
/- HOL4: ∀t_'a_v l l0 l1.
    REALTIMEQUEUE_QUEUE_v t_'a_v (QUEUE l l0 l1) =
    Conv (SOME (TypeStamp «Queue» 6 0)) [LIST_v t_'a_v l; LIST_v t_'a_v l0; LIST_v t_'a_v l1] -/
def REALTIMEQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .QUEUE l l0 l1 => Conv (some (TypeStamp (mlit "Queue") 6 0)) [LIST_v t_'a_v l, LIST_v t_'a_v l0, LIST_v t_'a_v l1]
/- HOL4: ∀a x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    REALTIMEQUEUE_QUEUE_TYPE a (QUEUE x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Queue» 6 0)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE a x_3_x1_1_ v1_1 ∧
      LIST_TYPE a x_2_x1_2_ v1_2 ∧ LIST_TYPE a x_1_x1_3_ v1_3 -/
def REALTIMEQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .QUEUE x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Queue") 6 0)) [v1_1, v1_2, v1_3])) ∧ ((LIST_TYPE a x_3_x1_1_ v1_1) ∧ ((LIST_TYPE a x_2_x1_2_ v1_2) ∧ (LIST_TYPE a x_1_x1_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem REALTIMEQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := REALTIMEQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: RealTimeQueue_env = write_cons «Queue» (3,TypeStamp «Queue» 6 0) ListProg_env_81 -/
def RealTimeQueue_env : sem_env v :=
  write_cons (mlit "Queue") (3, TypeStamp (mlit "Queue") 6 0) ListProg_env_81
/- HOL4: RealTimeQueue_env_0 = write «empty» empty_v RealTimeQueue_env -/
def RealTimeQueue_env_0 : sem_env v :=
  write (mlit "empty") empty_v RealTimeQueue_env
/- HOL4: is_empty_v =
  Closure (merge_env RealTimeQueue_env_0 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]) -/
def is_empty_v : v :=
  Closure (merge_env RealTimeQueue_env_0 init_env) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])])
/- HOL4: RealTimeQueue_env_1 = write «is_empty» is_empty_v RealTimeQueue_env_0 -/
def RealTimeQueue_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v RealTimeQueue_env_0
/- HOL4: rotate_v =
  Recclosure (merge_env RealTimeQueue_env_1 init_env)
    [(«rotate»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Queue»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Mat (Var (Short «v9»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v7»)])]);
             (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
              Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                 (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                  Con (SOME (Short «::»))
                    [Var (Short «v6»);
                     App Opapp
                       [Var (Short «rotate»);
                        Con (SOME (Short «Queue»))
                          [Var (Short «v5»); Var (Short «v3»);
                           Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v7»)]]]])])])])] «rotate» -/
def rotate_v : v :=
  Recclosure (merge_env RealTimeQueue_env_1 init_env) [((mlit "rotate"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v7"))])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.App ast.Opapp [ast.Var (Short (mlit "rotate")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v7"))]]]])])])])] (mlit "rotate")
/- HOL4: RealTimeQueue_env_2 = write «rotate» rotate_v RealTimeQueue_env_1 -/
def RealTimeQueue_env_2 : sem_env v :=
  write (mlit "rotate") rotate_v RealTimeQueue_env_1
/- HOL4: exec_v =
  Closure (merge_env RealTimeQueue_env_2 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],
             Let (SOME «v1»)
               (App Opapp
                  [Var (Short «rotate»);
                   Con (SOME (Short «Queue»)) [Var (Short «v6»); Var (Short «v5»); Con (SOME (Short «[]»)) []]])
               (Con (SOME (Short «Queue»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []; Var (Short «v1»)]));
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «Queue»)) [Var (Short «v6»); Var (Short «v5»); Var (Short «v2»)])])]) -/
def exec_v : v :=
  Closure (merge_env RealTimeQueue_env_2 init_env) (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "rotate")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]]) (ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v1"))])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))])])])
/- HOL4: RealTimeQueue_env_3 = write «exec» exec_v RealTimeQueue_env_2 -/
def RealTimeQueue_env_3 : sem_env v :=
  write (mlit "exec") exec_v RealTimeQueue_env_2
/- HOL4: snoc_1_v =
  Closure (merge_env RealTimeQueue_env_3 init_env) «v4»
    (Fun «v5»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Queue»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [Var (Short «exec»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)]])])) -/
def snoc_1_v : v :=
  Closure (merge_env RealTimeQueue_env_3 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "exec")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]])]))
/- HOL4: RealTimeQueue_env_4 = write «snoc_1» snoc_1_v RealTimeQueue_env_3 -/
def RealTimeQueue_env_4 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v RealTimeQueue_env_3
/- HOL4: head_v =
  Closure (merge_env RealTimeQueue_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))])]) -/
def head_v : v :=
  Closure (merge_env RealTimeQueue_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])])
/- HOL4: RealTimeQueue_env_5 = write «head» head_v RealTimeQueue_env_4 -/
def RealTimeQueue_env_5 : sem_env v :=
  write (mlit "head") head_v RealTimeQueue_env_4
/- HOL4: tail_v =
  Closure (merge_env RealTimeQueue_env_5 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «exec»); Con (SOME (Short «Queue»)) [Var (Short «v1»); Var (Short «v4»); Var (Short «v3»)]])])]) -/
def tail_v : v :=
  Closure (merge_env RealTimeQueue_env_5 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "exec")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]])])])
/- HOL4: RealTimeQueue_env_6 = write «tail» tail_v RealTimeQueue_env_5 -/
def RealTimeQueue_env_6 : sem_env v :=
  write (mlit "tail") tail_v RealTimeQueue_env_5
/- HOL4: ∀ffi po.
    RealTimeQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def RealTimeQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    RealTimeQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def RealTimeQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_tail_code : ast.exp
  temp_snoc_1_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_head_code : ast.exp
  temp_exec_code : ast.exp
  temp_empty_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: RealTimeQueue$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: RealTimeQueue$@temp____snoc_1_code____ : exp -/
def temp_snoc_1_code : ast.exp := temporaryCode.temp_snoc_1_code
/- HOL4: RealTimeQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: RealTimeQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: RealTimeQueue$@temp____exec_code____ : exp -/
def temp_exec_code : ast.exp := temporaryCode.temp_exec_code
/- HOL4: RealTimeQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code

/- HOL4: !xs. queue_inv xs empty = (xs = []) -/
theorem empty_thm : ∀ xs : List α, queue_inv xs empty ↔ (xs = []) := by
  simp [queue_inv, prop, empty, LENGTH, REVERSE]

/- HOL4: !q xs. queue_inv xs q ==> (is_empty q = (xs = [])) -/
theorem is_empty_thm : ∀ (q : queue α) (xs : List α), queue_inv xs q → (is_empty q ↔ (xs = [])) := by
  rintro ⟨f,r,s⟩ xs
  cases f <;> cases r <;> simp [queue_inv,prop,LENGTH,REVERSE,is_empty] <;> grind

/- HOL4: !f r s.
      (LENGTH r = LENGTH f + 1) ==>
      (rotate (QUEUE f r s) = f ++ REVERSE r ++ s) -/
theorem rotate_thm : ∀ f r s : List α,
    LENGTH r = LENGTH f + 1 → rotate (QUEUE f r s) = f ++ REVERSE r ++ s := by
  intro f r s
  induction f generalizing r s with
  | nil =>
    cases r <;> simp [LENGTH, REVERSE, rotate] <;> grind
  | cons a f ih =>
    cases r <;> simp [rotate, LENGTH, REVERSE] at *
    intro h
    rw [ih _ _ h]

/- HOL4: prop 1 xs (QUEUE f r s) ==>
    queue_inv xs (exec (QUEUE f r s)) -/
theorem exec_thm (xs f r s : List α) :
    prop 1 xs (QUEUE f r s) → queue_inv xs (exec (QUEUE f r s)) := by
  intro h
  rw [prop] at h
  cases s with
  | nil =>
    have e : LENGTH r = LENGTH f + 1 := by simpa [LENGTH] using h.2
    simp [exec, rotate_thm _ _ _ e, queue_inv, prop, REVERSE, LENGTH, h.1]
  | cons a s =>
    simp [exec, queue_inv, prop, LENGTH] at *
    exact ⟨h.1,by omega⟩

/- HOL4: !q xs x. queue_inv xs q ==> queue_inv (xs ++ [x]) (snoc q x) -/
theorem snoc_thm : ∀ (q : queue α) (xs : List α) (x : α),
    queue_inv xs q → queue_inv (xs ++ [x]) (snoc q x) := by
  rintro ⟨f,r,s⟩ xs x h
  apply exec_thm
  simp [queue_inv, prop, LENGTH, REVERSE] at *
  grind

/- HOL4: !q x xs. queue_inv (x::xs) q ==> (head q = x) -/
theorem head_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → head q = x := by
  rintro ⟨f,r,s⟩ x xs h
  cases f <;> cases r <;> simp [queue_inv,prop,LENGTH,REVERSE,head] at * <;> grind

/- HOL4: !q x xs. queue_inv (x::xs) q ==> queue_inv xs (tail q) -/
theorem tail_thm : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → queue_inv xs (tail q) := by
  rintro ⟨f,r,s⟩ x xs h
  cases f with
  | nil => cases r <;> simp [queue_inv,prop,LENGTH,REVERSE] at h <;> grind
  | cons a f =>
    rw [tail]
    apply exec_thm
    simp [queue_inv,prop,LENGTH,REVERSE] at *
    grind

/- HOL4: [PRECONDITION (tail_side v)]
  ⊢ (Eq (REALTIMEQUEUE_QUEUE_TYPE a) v ⟶ REALTIMEQUEUE_QUEUE_TYPE a) tail tail_v -/
end RealTimeQueue

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog RealTimeQueue
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type} {a : α → v → Prop} {env : sem_env v}

theorem rtNil
    (h : nsLookup env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (ast.Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
  refine ⟨h,trivial,?_⟩
  intro vs g; cases vs <;> simp [LIST_REL,LIST_TYPE] at g ⊢

theorem rtCons {x : α} {xs : List α} {p q : ast.exp}
    (h : nsLookup env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hp : Eval env p (a x)) (hq : Eval env q (LIST_TYPE a xs)) :
    Eval env (ast.Con (some (Short (mlit "::"))) [p,q]) (LIST_TYPE a (x::xs)) := by
  apply Eval_Con _ _ _ [(a x,p),(LIST_TYPE a xs,q)] (TypeStamp (mlit "::") 1 1)
  refine ⟨h,⟨hp,hq,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|os⟩⟩) h <;> simp [LIST_REL] at h
  exact ⟨i,j,rfl,h⟩

theorem rtCon {xs ys zs : List α} {i j k : ast.exp}
    (h : nsLookup env.c (Short (mlit "Queue")) = some (3,TypeStamp (mlit "Queue") 6 0))
    (hi : Eval env i (LIST_TYPE a xs)) (hj : Eval env j (LIST_TYPE a ys))
    (hk : Eval env k (LIST_TYPE a zs)) :
    Eval env (ast.Con (some (Short (mlit "Queue"))) [i,j,k])
      (REALTIMEQUEUE_QUEUE_TYPE a (QUEUE xs ys zs)) := by
  apply Eval_Con _ _ _ [(LIST_TYPE a xs,i),(LIST_TYPE a ys,j),(LIST_TYPE a zs,k)]
    (TypeStamp (mlit "Queue") 6 0)
  refine ⟨h,⟨hi,hj,hk,trivial⟩,?_⟩
  rintro (_|⟨u,_|⟨w,_|⟨o,_|os⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨u,w,o,rfl,g⟩

theorem rotateEval (a : α → v → Prop) (q : queue α) (h : rotate_side q) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) q) (LIST_TYPE a) rotate rotate_v := by
  let E := merge_env RealTimeQueue_env_1 init_env
  let base := write (mlit "rotate") rotate_v E
  let body := match rotate_v with
    | .Recclosure _ [(_,_,t)] _ => t
    | _ => ast.Var (Short (mlit "rotate"))
  have step : ∀ q : queue α, (∀ u, REALTIMEQUEUE_QUEUE_TYPE a q u →
      Eval (write (mlit "v") u base) body (LIST_TYPE a (rotate q))) →
      Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) q) (LIST_TYPE a) rotate rotate_v := by
    rintro q g _ u ⟨rfl,hu⟩ rs po
    obtain ⟨w,m,p,hw,hv⟩ := g u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,rotate_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have look : nsLookup base.c (Short (mlit "Queue")) =
      some (3,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h0 : nsLookup base.c (Short (mlit "[]")) =
      some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look h0 h1
  obtain ⟨f,r,sched⟩ := q
  induction f generalizing r sched
  all_goals
    cases r
    · simp [rotate_side] at h
    rename_i y ys
    apply step
    intro u hu
    simp only [body,rotate_v]
    rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
    obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
    apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
    · rw [Eval_Var_SIMP,if_pos rfl]
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,look,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun y => y = i)
    · apply Eval_Var_Short (fun y => y = i) i rfl
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    rw [LIST_TYPE] at hi
    first | subst hi | obtain ⟨ux,uf,rfl,hx,hf⟩ := hi
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun y => y = j)
    · apply Eval_Var_Short (fun y => y = j) j rfl
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl w
    rw [LIST_TYPE] at hj
    obtain ⟨uy,ur,rfl,hy,hr⟩ := hj
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [rotate]
    apply rtCons
    · exact h1
    · first
      | apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · rename_i x xs ih
    rw [rotate_side] at h
    apply Eval_Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) (QUEUE xs ys (y::sched)))
    · apply Eval_Var_Short _ _ (ih ys (y::sched) h.2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Eq
    apply rtCon
    · exact look
    · apply Eval_Var_Short _ _ hf; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply rtCons
    · exact h1
    · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

theorem execEval (a : α → v → Prop) (q : queue α) (h : exec_side q) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) q) (REALTIMEQUEUE_QUEUE_TYPE a) exec exec_v := by
  unfold exec_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  obtain ⟨f,r,sched⟩ := q
  have look : nsLookup (merge_env RealTimeQueue_env_2 init_env).c (Short (mlit "Queue")) =
      some (3,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h0 : nsLookup (merge_env RealTimeQueue_env_2 init_env).c (Short (mlit "[]")) =
      some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env RealTimeQueue_env_2 init_env).c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look h0 h1
  rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  cases sched
  all_goals
    apply Aux.M5PartA.matEval (P := fun y => y = k)
    · apply Eval_Var_Short (fun y => y = k) k rfl
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    rw [LIST_TYPE] at hk
    first | subst hk | obtain ⟨w,o,rfl,hw,ho⟩ := hk
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [exec]
  · apply Aux.M5PartA.letEval (P := LIST_TYPE a (rotate (QUEUE f r [])))
    · apply Eval_Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) (QUEUE f r [])) _ rotate
      · apply Eval_Var_Short _ _ (rotateEval a _ (h f r rfl)); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Eq
      apply rtCon
      · exact look
      · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact rtNil h0
    intro w hw
    apply rtCon
    · exact look
    · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · exact rtNil h0
    · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply rtCon
    · exact look
    · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

end Aux.M7PartD

namespace RealTimeQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

theorem tail_v_thm (a : α → v → Prop) (v : queue α) (h : PRECONDITION (tail_side v)) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) v) (REALTIMEQUEUE_QUEUE_TYPE a)
      tail tail_v := by
  unfold tail_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  obtain ⟨sched,r,f,x,rfl⟩ := h.1
  have hs := (h.2 (x::f) r sched rfl x f).2 rfl
  have look : nsLookup (merge_env RealTimeQueue_env_5 init_env).c (Short (mlit "Queue")) =
      some (3,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h0 : nsLookup (merge_env RealTimeQueue_env_5 init_env).c (Short (mlit "[]")) =
      some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env RealTimeQueue_env_5 init_env).c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look h0 h1
  rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  apply Aux.M5PartA.matEval (P := fun y => y = i)
  · apply Eval_Var_Short (fun y => y = i) i rfl
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl t
  rw [LIST_TYPE] at hi
  obtain ⟨w,o,rfl,hw,ho⟩ := hi
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [tail]
  apply Eval_Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) (QUEUE f r sched)) _ exec
  · apply Eval_Var_Short _ _ (Aux.M7PartD.execEval a _ hs); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  apply Eval_Eq
  apply Aux.M7PartD.rtCon
  · exact look
  · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: [PRECONDITION (snoc_1_side v4 v5)]
  ⊢ (Eq (REALTIMEQUEUE_QUEUE_TYPE a) v4 ⟶ Eq a v5 ⟶ REALTIMEQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm (a : α → v → Prop) (v4 : queue α) (v5 : α)
    (h : PRECONDITION (snoc_1_side v4 v5)) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) v4)
      (Arrow (ml_translator.Eq a v5) (REALTIMEQUEUE_QUEUE_TYPE a)) snoc snoc_1_v := by
  unfold snoc_1_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  apply Eval_Fun
  rintro w _ ⟨rfl,hw⟩
  obtain ⟨f,r,sched⟩ := v4
  have look : nsLookup (merge_env RealTimeQueue_env_3 init_env).c (Short (mlit "Queue")) =
      some (3,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h0 : nsLookup (merge_env RealTimeQueue_env_3 init_env).c (Short (mlit "[]")) =
      some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env RealTimeQueue_env_3 init_env).c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look h0 h1
  rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP,if_neg (by simp +decide [mlit]),Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [snoc]
  apply Eval_Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) (QUEUE f (v5::r) sched)) _ exec
  · apply Eval_Var_Short _ _ (Aux.M7PartD.execEval a _ (h f r sched rfl)); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  apply Eval_Eq
  apply Aux.M7PartD.rtCon
  · exact look
  · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Aux.M7PartD.rtCons
    · exact h1
    · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: [PRECONDITION (rotate_side v)]
  ⊢ (Eq (REALTIMEQUEUE_QUEUE_TYPE a) v ⟶ LIST_TYPE a) rotate rotate_v -/
theorem rotate_v_thm (a : α → v → Prop) (v : queue α) (h : PRECONDITION (rotate_side v)) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) v) (LIST_TYPE a) rotate rotate_v := by
  exact Aux.M7PartD.rotateEval a v h

/- HOL4: (REALTIMEQUEUE_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (REALTIMEQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨x,m,l⟩ hu
  rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env RealTimeQueue_env_0 init_env).c (Short (mlit "Queue")) =
      some (3, TypeStamp (mlit "Queue") 6 0) := by
    unfold merge_env RealTimeQueue_env_0 RealTimeQueue_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env RealTimeQueue_env_0 init_env).c (Short (implode (HOL.lit "Queue"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    have nilLook : nsLookup (merge_env RealTimeQueue_env_0 init_env).c (Short (mlit "[]")) =
        some (0,TypeStamp (mlit "[]") 1 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have consLook : nsLookup (merge_env RealTimeQueue_env_0 init_env).c (Short (mlit "::")) =
        some (2,TypeStamp (mlit "::") 1 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at nilLook consLook
    apply Aux.M5PartA.matEval (P := fun y => y = i)
    · apply Eval_Var_Short (fun y => y = i) i rfl
      cases (merge_env RealTimeQueue_env_0 init_env).v
      simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit]
    rintro _ rfl t
    cases x <;> rw [LIST_TYPE] at hi
    all_goals first | subst i | obtain ⟨u,v,rfl,hu,hv⟩ := hi
    all_goals
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        first | exact Eval_Val_BOOL_T _ | exact Eval_Val_BOOL_F _

/- HOL4: [PRECONDITION (head_side v)]
  ⊢ (Eq (REALTIMEQUEUE_QUEUE_TYPE a) v ⟶ a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v : queue α) (h : PRECONDITION (head_side v)) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) v) a head head_v := by
  unfold head_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  obtain ⟨l,m,xs,x,rfl⟩ := h.1
  rw [REALTIMEQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env RealTimeQueue_env_4 init_env).c (Short (mlit "Queue")) =
      some (3, TypeStamp (mlit "Queue") 6 0) := by
    unfold merge_env RealTimeQueue_env_4 RealTimeQueue_env_3 RealTimeQueue_env_2 RealTimeQueue_env_1 RealTimeQueue_env_0 RealTimeQueue_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env RealTimeQueue_env_4 init_env).c (Short (implode (HOL.lit "Queue"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    have nilLook : nsLookup (merge_env RealTimeQueue_env_4 init_env).c (Short (mlit "[]")) =
        some (0,TypeStamp (mlit "[]") 1 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have consLook : nsLookup (merge_env RealTimeQueue_env_4 init_env).c (Short (mlit "::")) =
        some (2,TypeStamp (mlit "::") 1 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at nilLook consLook
    apply Aux.M5PartA.matEval (P := fun y => y = i)
    · apply Eval_Var_Short (fun y => y = i) i rfl
      cases (merge_env RealTimeQueue_env_4 init_env).v
      simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit]
    rintro _ rfl t
    rw [LIST_TYPE] at hi
    obtain ⟨u,v,rfl,hu,hv⟩ := hi
    all_goals
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        exact Eval_Var_Short _ _ hu _ _ (by cases (merge_env RealTimeQueue_env_4 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: [PRECONDITION (exec_side v7)]
  ⊢ (Eq (REALTIMEQUEUE_QUEUE_TYPE a) v7 ⟶ REALTIMEQUEUE_QUEUE_TYPE a) exec exec_v -/
theorem exec_v_thm (a : α → v → Prop) (v7 : queue α) (h : PRECONDITION (exec_side v7)) :
    Arrow (ml_translator.Eq (REALTIMEQUEUE_QUEUE_TYPE a) v7) (REALTIMEQUEUE_QUEUE_TYPE a)
      exec exec_v := by
  exact Aux.M7PartD.execEval a v7 h

/- HOL4: REALTIMEQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : REALTIMEQUEUE_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩

end RealTimeQueue

