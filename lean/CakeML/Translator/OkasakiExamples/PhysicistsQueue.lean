-- Translation of CakeML `translator/okasaki-examples/PhysicistsQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Aux.M7PartB.Lists
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace PhysicistsQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  queue = QUEUE ('a list) num ('a list) num ('a list) -/
inductive queue (α : Type) where
  | QUEUE : (List α) → (Nat) → (List α) → (Nat) → (List α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.QUEUE [] Classical.ofNonempty [] Classical.ofNonempty []⟩
export queue (QUEUE)
/- HOL4: ∀a0 a1 a2 a3 a4 f. queue_CASE (QUEUE a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def queue_CASE {α ρ : Type} : queue α → ((List α) → (Nat) → (List α) → (Nat) → (List α) → ρ) → ρ
  | .QUEUE a0 a1 a2 a3 a4, f => f a0 a1 a2 a3 a4
/- HOL4: ∀f0 a0 a1 a2 a3 a4.
    queue_size f0 (QUEUE a0 a1 a2 a3 a4) = 1 + list_size f0 a0 + a1 + list_size f0 a2 + a3 + list_size f0 a4 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .QUEUE a0 a1 a2 a3 a4 => ((((1 + (HOL.list_size f0 a0)) + a1) + (HOL.list_size f0 a2)) + a3) + (HOL.list_size f0 a4)
/- HOL4: queueMAP f (QUEUE a0 a1 a2 a3 a4) = QUEUE (MAP f a0) a1 (MAP f a2) a3 (MAP f a4) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .QUEUE a0 a1 a2 a3 a4 => QUEUE (MAP f a0) a1 (MAP f a2) a3 (MAP f a4)
/- HOL4: queueSET (QUEUE a0 a1 a2 a3 a4) = set a0 ∪ (set a2 ∪ set a4) -/
def queueSET {α : Type} : queue α → set α
  | .QUEUE a0 a1 a2 a3 a4 => UNION (LIST_TO_SET a0) (UNION (LIST_TO_SET a2) (LIST_TO_SET a4))
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((List α) × (Nat) × (List α) × (Nat) × (List α)) → queue α
  | (x0, x1, x2, x3, x4) => .QUEUE x0 x1 x2 x3 x4
def Aux.queue_to {α : Type} : queue α → ((List α) × (Nat) × (List α) × (Nat) × (List α))
  | .QUEUE x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
def Aux.queue_layerSET {α : Type} : ((List α) × (Nat) × (List α) × (Nat) × (List α)) → set α
  | (x0, x1, x2, x3, x4) => (UNION (UNION (LIST_TO_SET x0) (LIST_TO_SET x2)) (LIST_TO_SET x4))
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
/- HOL4: ∀f. queueMAP f = queue_ABS ∘ (MAP f ## I ## MAP f ## I ## MAP f) ∘ queue_REP -/
/- HOL4: queueSET =
  S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
    (BIMG
       (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
          (BIMG
             (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
                (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND)) ∘ setSND)) ∘ setSND) ∘
  queue_REP -/
structure Aux.queueFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((List α) × (Nat) × (List α) × (Nat) × (List α))) (queue α)
  natural : ∀ {α β : Type} (f : α → β) (x : queue α),
    queueMAP f x = (bij β).abs ((Prod.map (List.map f) (Prod.map _root_.id (Prod.map (List.map f) (Prod.map _root_.id (List.map f))))) ((bij α).rep x))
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
def queue_ABS {α : Type} : ((List α) × (Nat) × (List α) × (Nat) × (List α)) → queue α := (Aux.queue_family.bij α).abs
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_REP {α : Type} : queue α → ((List α) × (Nat) × (List α) × (Nat) × (List α)) := (Aux.queue_family.bij α).rep
/- HOL4: queue_CONS = queue_ABS -/
def queue_CONS {α : Type} : ((List α) × (Nat) × (List α) × (Nat) × (List α)) → queue α := queue_ABS
/- HOL4: empty = QUEUE [] 0 [] 0 [] -/
def empty : queue α :=
  QUEUE [] 0 [] 0 []
/- HOL4: ∀v0 lenf v1 v2 v3. is_empty (QUEUE v0 lenf v1 v2 v3) ⇔ lenf = 0 -/
def is_empty : queue α → Prop
  | .QUEUE v0 lenf v1 v2 v3 => lenf = 0
/- HOL4: checkw (QUEUE [] lenf f lenr r) = QUEUE f lenf f lenr r ∧
  checkw (QUEUE (v10::v11) v1 v2 v3 v4) = QUEUE (v10::v11) v1 v2 v3 v4 -/
def checkw : queue α → queue α
  | .QUEUE [] lenf f lenr r => QUEUE f lenf f lenr r
  | .QUEUE (v10 :: v11) v1 v2 v3 v4 => QUEUE (v10 :: v11) v1 v2 v3 v4
/- HOL4: ∀w lenf f lenr r.
    check (QUEUE w lenf f lenr r) =
    if lenr ≤ lenf then checkw (QUEUE w lenf f lenr r) else checkw (QUEUE f (lenf + lenr) (f ++ REVERSE r) 0 []) -/
def check : queue α → queue α
  | .QUEUE w lenf f lenr r => if lenr ≤ lenf then checkw (QUEUE w lenf f lenr r) else checkw (QUEUE f (lenf + lenr) (f ++ (REVERSE r)) 0 [])
/- HOL4: ∀w lenf f lenr r x. snoc (QUEUE w lenf f lenr r) x = check (QUEUE w lenf f (lenr + 1) (x::r)) -/
def snoc : queue α → α → queue α
  | .QUEUE w lenf f lenr r, x => check (QUEUE w lenf f (lenr + 1) (x :: r))
/- HOL4: head = WFREC (@R. WF R) (λhead a. case a of QUEUE [] lenf f lenr r => ARB | QUEUE (x::xs) lenf f lenr r => I x) -/
/- HOL4: head (QUEUE (x::xs) lenf f lenr r) = x -/
def head [Nonempty α] : queue α → α
  | .QUEUE (x :: xs) lenf f lenr r => x
  | _ => ARB
/- HOL4: tail =
  WFREC (@R. WF R)
    (λtail a.
       case a of
         QUEUE [] lenf f lenr r => ARB
       | QUEUE (x::xs) lenf f lenr r => I (check (QUEUE xs (lenf − 1) (TL f) lenr r))) -/
/- HOL4: tail (QUEUE (x::xs) lenf f lenr r) = check (QUEUE xs (lenf − 1) (TL f) lenr r) -/
def tail : queue α → queue α
  | .QUEUE (x :: xs) lenf f lenr r => check (QUEUE xs (lenf - 1) (TL f) lenr r)
  | _ => ARB
/- HOL4: ∀q w lenf f lenr r.
    queue_inv q (QUEUE w lenf f lenr r) ⇔
    q = f ++ REVERSE r ∧ lenr = LENGTH r ∧ lenf = LENGTH f ∧ lenr ≤ lenf ∧ (w = [] ⇒ q = []) ∧ w ≼ f -/
def queue_inv : List α → queue α → Prop
  | q, .QUEUE w lenf f lenr r => (q = (f ++ (REVERSE r))) ∧ ((lenr = (LENGTH r)) ∧ ((lenf = (LENGTH f)) ∧ ((lenr ≤ lenf) ∧ (((w = []) → (q = [])) ∧ (isPREFIX w f)))))
/- HOL4: ∀v. head_side v ⇔ (∃r lenr f lenf xs x. v = QUEUE (x::xs) lenf f lenr r) ∧ ∀v6 v5 v4 v3. v ≠ QUEUE [] v6 v5 v4 v3 -/
def head_side (v : queue α) : Prop :=
  (∃ r lenr f lenf xs x, v = (QUEUE (x :: xs) lenf f lenr r)) ∧ (∀ v6 v5 v4 v3, v ≠ (QUEUE [] v6 v5 v4 v3))
/- HOL4: ∀v. tail_side v ⇔
      (∃r lenr f lenf xs x. v = QUEUE (x::xs) lenf f lenr r) ∧
      ∀v7 v6 v5 v4 v3. v = QUEUE v7 v6 v5 v4 v3 ⇒ ∀v2 v1. v7 ≠ [] ∧ (v7 = v2::v1 ⇒ 1 ≤ v6) -/
def tail_side (v : queue α) : Prop :=
  (∃ r lenr f lenf xs x, v = (QUEUE (x :: xs) lenf f lenr r)) ∧ (∀ v7 v6 v5 v4 v3, (v = (QUEUE v7 v6 v5 v4 v3)) → (∀ v2 v1, (v7 ≠ []) ∧ ((v7 = (v2 :: v1)) → (1 ≤ v6))))
/- HOL4: ∀t_'a_v l n l0 n0 l1.
    PHYSICISTSQUEUE_QUEUE_v t_'a_v (QUEUE l n l0 n0 l1) =
    Conv (SOME (TypeStamp «Queue» 6 0)) [LIST_v t_'a_v l; NUM_v n; LIST_v t_'a_v l0; NUM_v n0; LIST_v t_'a_v l1] -/
def PHYSICISTSQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .QUEUE l n l0 n0 l1 => Conv (some (TypeStamp (mlit "Queue") 6 0)) [LIST_v t_'a_v l, NUM_v n, LIST_v t_'a_v l0, NUM_v n0, LIST_v t_'a_v l1]
/- HOL4: ∀a x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    PHYSICISTSQUEUE_QUEUE_TYPE a (QUEUE x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Queue» 6 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ LIST_TYPE a x_5_x1_1_ v1_1 ∧
      NUM x_4_x1_2_ v1_2 ∧ LIST_TYPE a x_3_x1_3_ v1_3 ∧ NUM x_2_x1_4_ v1_4 ∧ LIST_TYPE a x_1_x1_5_ v1_5 -/
def PHYSICISTSQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .QUEUE x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_, v => ∃ v1_1 v1_2 v1_3 v1_4 v1_5, (v = (Conv (some (TypeStamp (mlit "Queue") 6 0)) [v1_1, v1_2, v1_3, v1_4, v1_5])) ∧ ((LIST_TYPE a x_5_x1_1_ v1_1) ∧ ((NUM x_4_x1_2_ v1_2) ∧ ((LIST_TYPE a x_3_x1_3_ v1_3) ∧ ((NUM x_2_x1_4_ v1_4) ∧ (LIST_TYPE a x_1_x1_5_ v1_5)))))
/- HOL4: empty_v, specified by the saved theorem PHYSICISTSQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := PHYSICISTSQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: PhysicistsQueue_env = write_cons «Queue» (5,TypeStamp «Queue» 6 0) ListProg_env_81 -/
def PhysicistsQueue_env : sem_env v :=
  write_cons (mlit "Queue") (5, TypeStamp (mlit "Queue") 6 0) ListProg_env_81
/- HOL4: PhysicistsQueue_env_0 = write «empty» empty_v PhysicistsQueue_env -/
def PhysicistsQueue_env_0 : sem_env v :=
  write (mlit "empty") empty_v PhysicistsQueue_env
/- HOL4: is_empty_v =
  Closure (merge_env PhysicistsQueue_env_0 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env PhysicistsQueue_env_0 init_env) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)])])
/- HOL4: PhysicistsQueue_env_1 = write «is_empty» is_empty_v PhysicistsQueue_env_0 -/
def PhysicistsQueue_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v PhysicistsQueue_env_0
/- HOL4: checkw_v =
  Closure (merge_env PhysicistsQueue_env_1 init_env) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Queue»))
               [Var (Short «v5»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Queue»))
               [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v6»); Var (Short «v5»);
                Var (Short «v4»); Var (Short «v3»)])])]) -/
def checkw_v : v :=
  Closure (merge_env PhysicistsQueue_env_1 init_env) (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Queue"))) [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))])])])
/- HOL4: PhysicistsQueue_env_2 = write «checkw» checkw_v PhysicistsQueue_env_1 -/
def PhysicistsQueue_env_2 : sem_env v :=
  write (mlit "checkw") checkw_v PhysicistsQueue_env_1
/- HOL4: check_v =
  Closure (merge_env PhysicistsQueue_env_2 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v4»)])
           (App Opapp
              [Var (Short «checkw»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])
           (App Opapp
              [Var (Short «checkw»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v3»); App (Arith Add IntT) [Var (Short «v4»); Var (Short «v2»)];
                  App ListAppend [Var (Short «v3»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]];
                  Lit (IntLit 0); Con (SOME (Short «[]»)) []]]))]) -/
def check_v : v :=
  Closure (merge_env PhysicistsQueue_env_2 init_env) (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "checkw")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App ast.Opapp [ast.Var (Short (mlit "checkw")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.App ast.ListAppend [ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v1"))]], ast.Lit (ast.IntLit 0), ast.Con (some (Short (mlit "[]"))) []]]))])
/- HOL4: PhysicistsQueue_env_3 = write «check» check_v PhysicistsQueue_env_2 -/
def PhysicistsQueue_env_3 : sem_env v :=
  write (mlit "check") check_v PhysicistsQueue_env_2
/- HOL4: snoc_1_v =
  Closure (merge_env PhysicistsQueue_env_3 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Queue»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [Var (Short «check»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
                  App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)];
                  Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v1»)]]])])) -/
def snoc_1_v : v :=
  Closure (merge_env PhysicistsQueue_env_3 init_env) (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "check")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v1"))]]])]))
/- HOL4: PhysicistsQueue_env_4 = write «snoc_1» snoc_1_v PhysicistsQueue_env_3 -/
def PhysicistsQueue_env_4 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v PhysicistsQueue_env_3
/- HOL4: head_v =
  Closure (merge_env PhysicistsQueue_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))])]) -/
def head_v : v :=
  Closure (merge_env PhysicistsQueue_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])])
/- HOL4: PhysicistsQueue_env_5 = write «head» head_v PhysicistsQueue_env_4 -/
def PhysicistsQueue_env_5 : sem_env v :=
  write (mlit "head") head_v PhysicistsQueue_env_4
/- HOL4: tail_v =
  Closure (merge_env PhysicistsQueue_env_5 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «check»);
                Con (SOME (Short «Queue»))
                  [Var (Short «v1»); App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)];
                   App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»)]])])]) -/
def tail_v : v :=
  Closure (merge_env PhysicistsQueue_env_5 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "check")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v1")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "tl"))), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]])])])
/- HOL4: PhysicistsQueue_env_6 = write «tail» tail_v PhysicistsQueue_env_5 -/
def PhysicistsQueue_env_6 : sem_env v :=
  write (mlit "tail") tail_v PhysicistsQueue_env_5
/- HOL4: ∀ffi po.
    PhysicistsQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def PhysicistsQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    PhysicistsQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def PhysicistsQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_tail_code : ast.exp
  temp_snoc_1_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_head_code : ast.exp
  temp_empty_code : ast.exp
  temp_checkw_code : ast.exp
  temp_check_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: PhysicistsQueue$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: PhysicistsQueue$@temp____snoc_1_code____ : exp -/
def temp_snoc_1_code : ast.exp := temporaryCode.temp_snoc_1_code
/- HOL4: PhysicistsQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: PhysicistsQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: PhysicistsQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: PhysicistsQueue$@temp____checkw_code____ : exp -/
def temp_checkw_code : ast.exp := temporaryCode.temp_checkw_code
/- HOL4: PhysicistsQueue$@temp____check_code____ : exp -/
def temp_check_code : ast.exp := temporaryCode.temp_check_code

/- HOL4: !xs. queue_inv xs empty = (xs = []) -/
theorem empty_thm : ∀ xs : List α, queue_inv xs empty ↔ xs = [] := by
  intro xs; simp [empty,queue_inv,REVERSE,LENGTH,isPREFIX]

/- HOL4: !q xs. queue_inv xs q ==> (is_empty q = (xs = [])) -/
theorem is_empty_thm : ∀ (q : queue α) (xs : List α),
    queue_inv xs q → (is_empty q ↔ xs = []) := by
  rintro ⟨w,n,f,m,r⟩ xs h
  rw [queue_inv] at h
  obtain ⟨rfl,rfl,rfl,b,_,_⟩ := h
  simp [is_empty,LENGTH,REVERSE]
  intro hf
  subst f
  simpa [LENGTH] using b

/- HOL4: !xs ys. isPREFIX xs (xs ++ ys) -/
theorem isPREFIX_APPEND : ∀ xs ys : List α, isPREFIX xs (xs ++ ys) := by
  intro xs ys
  induction xs <;> simp_all [isPREFIX]

/- HOL4: !xs ys. isPREFIX xs xs -/
theorem isPREFIX_REFL {β : Type} : ∀ (xs : List α) (_ys : β), isPREFIX xs xs := by
  intro xs _
  induction xs <;> simp_all [isPREFIX]

/- HOL4: !q xs x. queue_inv xs q ==> queue_inv (xs ++ [x]) (snoc q x) -/
end PhysicistsQueue

namespace Aux.M7PartB
open HOL PhysicistsQueue

theorem check_inv {α : Type} (w f r : List α) (p : isPREFIX w f) :
    queue_inv (f ++ REVERSE r) (check (QUEUE w (LENGTH f) f (LENGTH r) r)) := by
  have aux (a b c : List α) (h : isPREFIX a b) (n : LENGTH c ≤ LENGTH b) :
      queue_inv (b ++ REVERSE c) (checkw (QUEUE a (LENGTH b) b (LENGTH c) c)) := by
    cases a with
    | nil =>
      rw [checkw,queue_inv]
      refine ⟨rfl,rfl,rfl,n,?_,isPREFIX_REFL b ()⟩
      rintro rfl
      simp [LENGTH] at n
      simp [n,REVERSE]
    | cons x xs =>
      rw [checkw,queue_inv]
      exact ⟨rfl,rfl,rfl,n,by simp,h⟩
  rw [check]
  split
  · exact aux _ _ _ p (by assumption)
  · simpa [LENGTH,REVERSE] using
      aux f (f ++ REVERSE r) [] (isPREFIX_APPEND _ _) (Nat.zero_le _)
end Aux.M7PartB

namespace PhysicistsQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
variable {α φ : Type}

theorem snoc_thm : ∀ (q : queue α) (xs : List α) (x : α),
    queue_inv xs q → queue_inv (xs ++ [x]) (snoc q x) := by
  rintro ⟨w,n,f,m,r⟩ xs x h
  rw [queue_inv] at h
  obtain ⟨rfl,rfl,rfl,_,_,p⟩ := h
  simpa [snoc,REVERSE,LENGTH] using Aux.M7PartB.check_inv w f (x::r) p

/- HOL4: !q x xs. queue_inv (x::xs) q ==> (head q = x) -/
theorem head_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → head q = x := by
  rintro ⟨w,n,f,m,r⟩ x xs h
  rw [queue_inv] at h
  obtain ⟨e,_,_,_,a,p⟩ := h
  cases w <;> cases f <;> simp_all [isPREFIX,head]

/- HOL4: !q x xs. queue_inv (x::xs) q ==> queue_inv xs (tail q) -/
theorem tail_thm : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → queue_inv xs (tail q) := by
  rintro ⟨w,n,f,m,r⟩ x xs h
  rw [queue_inv] at h
  obtain ⟨e,rfl,rfl,_,a,p⟩ := h
  cases w with
  | nil => simp at a
  | cons y ys =>
    cases f with
    | nil => simp [isPREFIX] at p
    | cons z zs =>
      simp only [List.cons_append,List.cons.injEq] at e
      rw [e.2]
      rw [isPREFIX] at p
      simpa [tail,LENGTH,TL] using Aux.M7PartB.check_inv ys zs r p.2

end PhysicistsQueue

namespace Aux.M7PartB
open PhysicistsQueue HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
variable {α : Type} (a : α → v → Prop)

theorem physWork : Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) (PHYSICISTSQUEUE_QUEUE_TYPE a) checkw checkw_v := by
  apply closure
  rintro ⟨w,n,f,m,r⟩ v hw
  have h0 : nsLookup (merge_env PhysicistsQueue_env_1 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  obtain ⟨p,q,u,s,t,rfl,hp,hq,hu,hs,ht⟩ := hw
  apply casesVar
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
  apply Exists.intro
  apply Exists.intro
  constructor
  · intro j
    simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    rfl
  cases w with
  | nil =>
    rw [LIST_TYPE] at hp
    subst p
    rw [checkw]
    refine nilCase ?_ ?_ ?_ (con5 (readVar hu ?_) (readVar hq ?_) (readVar hu ?_)
      (readVar hs ?_) (readVar ht ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs =>
    obtain ⟨b,d,rfl,hb,hd⟩ := hp
    rw [checkw]
    refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_
      (con5 (consList (readVar hb ?_) (readVar hd ?_) ?_) (readVar hq ?_) (readVar hu ?_)
        (readVar hs ?_) (readVar ht ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem physCheck : Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) (PHYSICISTSQUEUE_QUEUE_TYPE a) check check_v := by
  apply closure
  rintro ⟨w,n,f,m,r⟩ v hw
  have h0 : nsLookup (merge_env PhysicistsQueue_env_2 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  obtain ⟨p,q,u,s,t,rfl,hp,hq,hu,hs,ht⟩ := hw
  apply casesVar
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
  apply Exists.intro
  apply Exists.intro
  constructor
  · intro j
    simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    rfl
  rw [check]
  refine Aux.M5PartA.ifBool (Eval_NUM_LESS_EQ _ _ _ m n (readVar hs ?_) (readVar hq ?_)) ?_ ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  · intro h
    rw [if_pos h]
    refine Eval_Arrow _ _ checkw _ _ _ (QUEUE w n f m r) (readVar (physWork a) ?_)
      (con5 (readVar hp ?_) (readVar hq ?_) (readVar hu ?_) (readVar hs ?_) (readVar ht ?_)
        h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · intro h
    rw [if_neg h]
    refine Eval_Arrow _ _ checkw _ _ _ (QUEUE f (n+m) (f ++ REVERSE r) 0 [])
      (readVar (physWork a) ?_)
      (con5 (readVar hu ?_) (Eval_NUM_ADD _ _ _ n m (readVar hq ?_) (readVar hs ?_))
        (Eval_ListAppend _ _ _ a f (REVERSE r) (readVar hu ?_)
          (Eval_Arrow _ _ REVERSE _ _ _ r (readVar (revArrow a) ?_) (readVar ht ?_)))
        (Eval_Val_NUM _ 0) (nilList a ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide)

end Aux.M7PartB

namespace PhysicistsQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
variable {α φ : Type}

/- HOL4: PRECONDITION (tail_side v) ⊢
  (Eq (PHYSICISTSQUEUE_QUEUE_TYPE a) v ⟶ PHYSICISTSQUEUE_QUEUE_TYPE a) tail tail_v -/
theorem tail_v_thm (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (tail_side v0) →
    Arrow (ml_translator.Eq (PHYSICISTSQUEUE_QUEUE_TYPE a) v0) (PHYSICISTSQUEUE_QUEUE_TYPE a)
      tail tail_v := by
  rintro ⟨⟨r,m,f,n,xs,x,rfl⟩,side⟩
  have hle := (side _ _ _ _ _ rfl x xs).2 rfl
  apply closure
  rintro _ v ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env PhysicistsQueue_env_5 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  obtain ⟨p,q,u,s,t,rfl,hp,hq,hu,hs,ht⟩ := hw
  apply casesVar
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
  apply Exists.intro
  apply Exists.intro
  constructor
  · intro j
    simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    rfl
  obtain ⟨b,d,rfl,hb,hd⟩ := hp
  rw [tail]
  refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_
    (Eval_Arrow _ _ check _ _ _ (QUEUE xs (n-1) (TL f) m r) (readVar (physCheck a) ?_)
      (con5 (readVar hd ?_) (Eval_NUM_SUB _ _ _ 1 n (readVar hq ?_) (Eval_Val_NUM _ 1) hle)
        (Eval_Arrow _ _ TL _ _ _ f (readVar (tlArrow a) ?_) (readVar hu ?_))
        (readVar hs ?_) (readVar ht ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide | apply inModule | apply nextModule; · apply litNe; decide)

/- HOL4: (PHYSICISTSQUEUE_QUEUE_TYPE a ⟶ a ⟶ PHYSICISTSQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm (a : α → v → Prop) :
    Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) (Arrow a (PHYSICISTSQUEUE_QUEUE_TYPE a))
      snoc snoc_1_v := by
  apply closure
  rintro ⟨w,n,f,m,r⟩ v hw
  apply Eval_Fun
  intro b x hb
  have h0 : nsLookup (merge_env PhysicistsQueue_env_3 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  obtain ⟨p,q,u,s,t,rfl,hp,hq,hu,hs,ht⟩ := hw
  refine nested (w := Conv (some (TypeStamp (mlit "Queue") 6 0)) [p,q,u,s,t]) (readVar rfl (by repeat (first | apply hit | apply skip; · apply litNe; decide))) ?_
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
  apply Exists.intro
  apply Exists.intro
  constructor
  · intro j
    simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    rfl
  rw [snoc]
  refine Eval_Arrow _ _ check _ _ _ (QUEUE w n f (m+1) (x::r)) (readVar (physCheck a) ?_)
    (con5 (readVar hp ?_) (readVar hq ?_) (readVar hu ?_)
      (Eval_NUM_ADD _ _ _ m 1 (readVar hs ?_) (Eval_Val_NUM _ 1))
      (consList (readVar hb ?_) (readVar ht ?_) ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (PHYSICISTSQUEUE_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env PhysicistsQueue_env_0 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | QUEUE l n f m r =>
    obtain ⟨p,q,u,s,t,rfl,_,hn,_⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
        rfl
      · refine Eval_NUM_EQ _ _ _ n 0 (Aux.M7PartB.readVar hn ?_) (Eval_Val_NUM _ 0)
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (head_side v) ⊢
  (Eq (PHYSICISTSQUEUE_QUEUE_TYPE a) v ⟶ a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (head_side v0) →
    Arrow (ml_translator.Eq (PHYSICISTSQUEUE_QUEUE_TYPE a) v0) a head head_v := by
  rintro ⟨⟨_,_,_,_,_,_,rfl⟩,_⟩
  apply Aux.M7PartB.closure
  rintro _ w ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env PhysicistsQueue_env_4 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  obtain ⟨p,q,r,s,t,rfl,hl,_⟩ := hw
  obtain ⟨u,z,rfl,hu,hz⟩ := hl
  apply Aux.M7PartB.casesVar
  intro st
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
  · apply Exists.intro
    apply Exists.intro
    constructor
    · intro j
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, same_type, same_ctor, LENGTH]
      rfl
    · refine Aux.M7PartB.front (xs := z) hu ?_ ?_ ?_
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PHYSICISTSQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : PHYSICISTSQUEUE_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/- HOL4: (PHYSICISTSQUEUE_QUEUE_TYPE a ⟶ PHYSICISTSQUEUE_QUEUE_TYPE a) checkw checkw_v -/
theorem checkw_v_thm (a : α → v → Prop) :
    Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) (PHYSICISTSQUEUE_QUEUE_TYPE a) checkw checkw_v := by
  exact physWork a

/- HOL4: (PHYSICISTSQUEUE_QUEUE_TYPE a ⟶ PHYSICISTSQUEUE_QUEUE_TYPE a) check check_v -/
theorem check_v_thm (a : α → v → Prop) :
    Arrow (PHYSICISTSQUEUE_QUEUE_TYPE a) (PHYSICISTSQUEUE_QUEUE_TYPE a) check check_v := by
  exact physCheck a

end PhysicistsQueue

