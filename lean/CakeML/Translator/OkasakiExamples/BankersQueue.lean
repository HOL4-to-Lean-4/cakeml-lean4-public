-- Translation of CakeML `translator/okasaki-examples/BankersQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace BankersQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  queue = QUEUE num ('a list) num ('a list) -/
inductive queue (α : Type) where
  | QUEUE : (Nat) → (List α) → (Nat) → (List α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.QUEUE Classical.ofNonempty [] Classical.ofNonempty []⟩
export queue (QUEUE)
/- HOL4: ∀a0 a1 a2 a3 f. queue_CASE (QUEUE a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
def queue_CASE {α ρ : Type} : queue α → ((Nat) → (List α) → (Nat) → (List α) → ρ) → ρ
  | .QUEUE a0 a1 a2 a3, f => f a0 a1 a2 a3
/- HOL4: ∀f0 a0 a1 a2 a3. queue_size f0 (QUEUE a0 a1 a2 a3) = 1 + a0 + list_size f0 a1 + a2 + list_size f0 a3 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .QUEUE a0 a1 a2 a3 => (((1 + a0) + (HOL.list_size f0 a1)) + a2) + (HOL.list_size f0 a3)
/- HOL4: queueMAP f (QUEUE a0 a1 a2 a3) = QUEUE a0 (MAP f a1) a2 (MAP f a3) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .QUEUE a0 a1 a2 a3 => QUEUE a0 (MAP f a1) a2 (MAP f a3)
/- HOL4: queueSET (QUEUE a0 a1 a2 a3) = set a1 ∪ set a3 -/
def queueSET {α : Type} : queue α → set α
  | .QUEUE a0 a1 a2 a3 => UNION (LIST_TO_SET a1) (LIST_TO_SET a3)
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((Nat) × (List α) × (Nat) × (List α)) → queue α
  | (x0, x1, x2, x3) => .QUEUE x0 x1 x2 x3
def Aux.queue_to {α : Type} : queue α → ((Nat) × (List α) × (Nat) × (List α))
  | .QUEUE x0 x1 x2 x3 => (x0, x1, x2, x3)
def Aux.queue_layerSET {α : Type} : ((Nat) × (List α) × (Nat) × (List α)) → set α
  | (x0, x1, x2, x3) => (UNION (LIST_TO_SET x1) (LIST_TO_SET x3))
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
/- HOL4: ∀f. queueMAP f = queue_ABS ∘ (I ## MAP f ## I ## MAP f) ∘ queue_REP -/
/- HOL4: queueSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setFST)
    (BIMG
       (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
          (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND)) ∘ setSND) ∘ queue_REP -/
structure Aux.queueFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((Nat) × (List α) × (Nat) × (List α))) (queue α)
  natural : ∀ {α β : Type} (f : α → β) (x : queue α),
    queueMAP f x = (bij β).abs ((Prod.map _root_.id (Prod.map (List.map f) (Prod.map _root_.id (List.map f)))) ((bij α).rep x))
  support : ∀ {α : Type} (x : queue α), queueSET x = Aux.queue_layerSET ((bij α).rep x)
def Aux.queue_family : Aux.queueFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.queue_from, Aux.queue_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by intro α x; cases x <;> rfl⟩⟩
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_ABS {α : Type} : ((Nat) × (List α) × (Nat) × (List α)) → queue α := (Aux.queue_family.bij α).abs
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_REP {α : Type} : queue α → ((Nat) × (List α) × (Nat) × (List α)) := (Aux.queue_family.bij α).rep
/- HOL4: queue_CONS = queue_ABS -/
def queue_CONS {α : Type} : ((Nat) × (List α) × (Nat) × (List α)) → queue α := queue_ABS
/- HOL4: empty = QUEUE 0 [] 0 [] -/
def empty : queue α :=
  QUEUE 0 [] 0 []
/- HOL4: ∀lenf v0 v1 v2. is_empty (QUEUE lenf v0 v1 v2) ⇔ lenf = 0 -/
def is_empty : queue α → Prop
  | .QUEUE lenf v0 v1 v2 => lenf = 0
/- HOL4: ∀lenf f lenr r.
    checkf (QUEUE lenf f lenr r) =
    if lenr ≤ lenf then QUEUE lenf f lenr r else QUEUE (lenf + lenr) (f ++ REVERSE r) 0 [] -/
def checkf : queue α → queue α
  | .QUEUE lenf f lenr r => if lenr ≤ lenf then QUEUE lenf f lenr r else QUEUE (lenf + lenr) (f ++ (REVERSE r)) 0 []
/- HOL4: ∀lenf f lenr r x. snoc (QUEUE lenf f lenr r) x = checkf (QUEUE lenf f (lenr + 1) (x::r)) -/
def snoc : queue α → α → queue α
  | .QUEUE lenf f lenr r, x => checkf (QUEUE lenf f (lenr + 1) (x :: r))
/- HOL4: head = WFREC (@R. WF R) (λhead a. case a of QUEUE lenf [] lenr r => ARB | QUEUE lenf (x::xs) lenr r => I x) -/
/- HOL4: head (QUEUE lenf (x::xs) lenr r) = x -/
def head [Nonempty α] : queue α → α
  | .QUEUE lenf (x :: xs) lenr r => x
  | _ => ARB
/- HOL4: tail =
  WFREC (@R. WF R)
    (λtail a.
       case a of QUEUE lenf [] lenr r => ARB | QUEUE lenf (x::xs) lenr r => I (checkf (QUEUE (lenf − 1) xs lenr r))) -/
/- HOL4: tail (QUEUE lenf (x::xs) lenr r) = checkf (QUEUE (lenf − 1) xs lenr r) -/
def tail : queue α → queue α
  | .QUEUE lenf (x :: xs) lenr r => checkf (QUEUE (lenf - 1) xs lenr r)
  | _ => ARB
/- HOL4: ∀q lenf f lenr r.
    queue_inv q (QUEUE lenf f lenr r) ⇔ q = f ++ REVERSE r ∧ lenr = LENGTH r ∧ lenf = LENGTH f ∧ lenr ≤ lenf -/
def queue_inv (q : List α) : queue α → Prop
  | .QUEUE lenf f lenr r => (q = (f ++ (REVERSE r))) ∧ ((lenr = (LENGTH r)) ∧ ((lenf = (LENGTH f)) ∧ (lenr ≤ lenf)))
/- HOL4: ∀v. head_side v ⇔ (∃r lenr xs x lenf. v = QUEUE lenf (x::xs) lenr r) ∧ ∀v6 v4 v3. v ≠ QUEUE v6 [] v4 v3 -/
def head_side (v : queue α) : Prop :=
  (∃ r lenr xs x lenf, v = (QUEUE lenf (x :: xs) lenr r)) ∧ (∀ v6 v4 v3, v ≠ (QUEUE v6 [] v4 v3))
/- HOL4: ∀v. tail_side v ⇔
      (∃r lenr xs x lenf. v = QUEUE lenf (x::xs) lenr r) ∧
      ∀v6 v5 v4 v3. v = QUEUE v6 v5 v4 v3 ⇒ ∀v2 v1. v5 ≠ [] ∧ (v5 = v2::v1 ⇒ 1 ≤ v6) -/
def tail_side (v : queue α) : Prop :=
  (∃ r lenr xs x lenf, v = (QUEUE lenf (x :: xs) lenr r)) ∧ (∀ v6 v5 v4 v3, (v = (QUEUE v6 v5 v4 v3)) → (∀ v2 v1, (v5 ≠ []) ∧ ((v5 = (v2 :: v1)) → (1 ≤ v6))))
/- HOL4: ∀t_'a_v n l n0 l0.
    BANKERSQUEUE_QUEUE_v t_'a_v (QUEUE n l n0 l0) =
    Conv (SOME (TypeStamp «Queue» 6 0)) [NUM_v n; LIST_v t_'a_v l; NUM_v n0; LIST_v t_'a_v l0] -/
def BANKERSQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .QUEUE n l n0 l0 => Conv (some (TypeStamp (mlit "Queue") 6 0)) [NUM_v n, LIST_v t_'a_v l, NUM_v n0, LIST_v t_'a_v l0]
/- HOL4: ∀a x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
    BANKERSQUEUE_QUEUE_TYPE a (QUEUE x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Queue» 6 0)) [v1_1; v1_2; v1_3; v1_4] ∧ NUM x_4_x1_1_ v1_1 ∧
      LIST_TYPE a x_3_x1_2_ v1_2 ∧ NUM x_2_x1_3_ v1_3 ∧ LIST_TYPE a x_1_x1_4_ v1_4 -/
def BANKERSQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .QUEUE x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v => ∃ v1_1 v1_2 v1_3 v1_4, (v = (Conv (some (TypeStamp (mlit "Queue") 6 0)) [v1_1, v1_2, v1_3, v1_4])) ∧ ((NUM x_4_x1_1_ v1_1) ∧ ((LIST_TYPE a x_3_x1_2_ v1_2) ∧ ((NUM x_2_x1_3_ v1_3) ∧ (LIST_TYPE a x_1_x1_4_ v1_4))))
/- HOL4: empty_v, specified by the saved theorem BANKERSQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := BANKERSQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: BankersQueue_env = write_cons «Queue» (4,TypeStamp «Queue» 6 0) ListProg_env_81 -/
def BankersQueue_env : sem_env v :=
  write_cons (mlit "Queue") (4, TypeStamp (mlit "Queue") 6 0) ListProg_env_81
/- HOL4: BankersQueue_env_0 = write «empty» empty_v BankersQueue_env -/
def BankersQueue_env_0 : sem_env v :=
  write (mlit "empty") empty_v BankersQueue_env
/- HOL4: is_empty_v =
  Closure (merge_env BankersQueue_env_0 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env BankersQueue_env_0 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)])])
/- HOL4: BankersQueue_env_1 = write «is_empty» is_empty_v BankersQueue_env_0 -/
def BankersQueue_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v BankersQueue_env_0
/- HOL4: checkf_v =
  Closure (merge_env BankersQueue_env_1 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v4»)])
           (Con (SOME (Short «Queue»)) [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])
           (Con (SOME (Short «Queue»))
              [App (Arith Add IntT) [Var (Short «v4»); Var (Short «v2»)];
               App ListAppend [Var (Short «v3»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]];
               Lit (IntLit 0); Con (SOME (Short «[]»)) []]))]) -/
def checkf_v : v :=
  Closure (merge_env BankersQueue_env_1 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]) (ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Queue"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.App ast.ListAppend [ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v1"))]], ast.Lit (ast.IntLit 0), ast.Con (some (Short (mlit "[]"))) []]))])
/- HOL4: BankersQueue_env_2 = write «checkf» checkf_v BankersQueue_env_1 -/
def BankersQueue_env_2 : sem_env v :=
  write (mlit "checkf") checkf_v BankersQueue_env_1
/- HOL4: snoc_1_v =
  Closure (merge_env BankersQueue_env_2 init_env) «v5»
    (Fun «v6»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Queue»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [Var (Short «checkf»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v4»); Var (Short «v3»); App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)];
                  Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])) -/
def snoc_1_v : v :=
  Closure (merge_env BankersQueue_env_2 init_env) (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "checkf")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v1"))]]])]))
/- HOL4: BankersQueue_env_3 = write «snoc_1» snoc_1_v BankersQueue_env_2 -/
def BankersQueue_env_3 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v BankersQueue_env_2
/- HOL4: head_v =
  Closure (merge_env BankersQueue_env_3 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))])]) -/
def head_v : v :=
  Closure (merge_env BankersQueue_env_3 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])])
/- HOL4: BankersQueue_env_4 = write «head» head_v BankersQueue_env_3 -/
def BankersQueue_env_4 : sem_env v :=
  write (mlit "head") head_v BankersQueue_env_3
/- HOL4: tail_v =
  Closure (merge_env BankersQueue_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «checkf»);
                Con (SOME (Short «Queue»))
                  [App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)]; Var (Short «v1»); Var (Short «v4»);
                   Var (Short «v3»)]])])]) -/
def tail_v : v :=
  Closure (merge_env BankersQueue_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "checkf")), ast.Con (some (Short (mlit "Queue"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]])])])
/- HOL4: BankersQueue_env_5 = write «tail» tail_v BankersQueue_env_4 -/
def BankersQueue_env_5 : sem_env v :=
  write (mlit "tail") tail_v BankersQueue_env_4
/- HOL4: ∀ffi po.
    BankersQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def BankersQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    BankersQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BankersQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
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
/- HOL4: BankersQueue$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: BankersQueue$@temp____snoc_1_code____ : exp -/
def temp_snoc_1_code : ast.exp := temporaryCode.temp_snoc_1_code
/- HOL4: BankersQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: BankersQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: BankersQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: BankersQueue$@temp____checkf_code____ : exp -/
def temp_checkf_code : ast.exp := temporaryCode.temp_checkf_code

/- HOL4: !xs. queue_inv xs empty = (xs = []) -/
theorem empty_thm : ∀ xs : List α, queue_inv xs empty ↔ (xs = []) := by
  simp [queue_inv, empty, REVERSE, LENGTH]

/- HOL4: !q xs. queue_inv xs q ==> (is_empty q = (xs = [])) -/
theorem is_empty_thm : ∀ (q : queue α) (xs : List α), queue_inv xs q → (is_empty q ↔ (xs = [])) := by
  rintro ⟨n,f,m,r⟩ xs
  cases f <;> cases r <;> simp [is_empty, queue_inv, REVERSE, LENGTH] <;> grind

/- HOL4: !q xs x. queue_inv xs q ==> queue_inv (xs ++ [x]) (snoc q x) -/
theorem snoc_thm : ∀ (q : queue α) (xs : List α) (x : α),
    queue_inv xs q → queue_inv (xs ++ [x]) (snoc q x) := by
  rintro ⟨n,f,m,r⟩ xs x ⟨rfl,rfl,rfl,h⟩
  simp only [snoc, checkf]
  split <;> simp [queue_inv, LENGTH, REVERSE, *]

/- HOL4: !q x xs. queue_inv (x::xs) q ==> (head q = x) -/
theorem head_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → head q = x := by
  rintro ⟨n,f,m,r⟩ x xs
  cases f <;> cases r <;> simp [queue_inv, LENGTH, REVERSE, head] <;> grind

/- HOL4: !q x xs. queue_inv (x::xs) q ==> queue_inv xs (tail q) -/
theorem tail_thm : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → queue_inv xs (tail q) := by
  rintro ⟨n,f,m,r⟩ x xs
  cases f with
  | nil => cases r <;> simp [queue_inv, LENGTH, REVERSE]; grind
  | cons a f =>
    simp only [queue_inv, List.cons_append, List.cons.injEq]
    rintro ⟨⟨rfl,rfl⟩,rfl,rfl,h⟩
    simp only [tail, checkf]
    split <;> simp [queue_inv, LENGTH, REVERSE] at * <;> omega

/- HOL4: [PRECONDITION (tail_side v)]
  ⊢ (Eq (BANKERSQUEUE_QUEUE_TYPE a) v ⟶ BANKERSQUEUE_QUEUE_TYPE a) tail tail_v -/
end BankersQueue

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog BankersQueue
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type} {a : α → v → Prop} {env : sem_env v}

theorem listNil
    (h : nsLookup env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (ast.Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
  refine ⟨h,trivial,?_⟩
  intro vs g; cases vs <;> simp [LIST_REL,LIST_TYPE] at g ⊢

theorem listCons {x : α} {xs : List α} {p q : ast.exp}
    (h : nsLookup env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hp : Eval env p (a x)) (hq : Eval env q (LIST_TYPE a xs)) :
    Eval env (ast.Con (some (Short (mlit "::"))) [p,q]) (LIST_TYPE a (x::xs)) := by
  apply Eval_Con _ _ _ [(a x,p),(LIST_TYPE a xs,q)] (TypeStamp (mlit "::") 1 1)
  refine ⟨h,⟨hp,hq,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|os⟩⟩) h <;> simp [LIST_REL] at h
  exact ⟨i,j,rfl,h⟩

theorem revAcc (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a))
      (fun xs ys => xs.reverse ++ ys) ListProg.rev_v := by
  let E := merge_env empty_env (merge_env ListProg.ListProg_env_1 (merge_env ListProg.ListProg_env_0
    (merge_env ListProg.ListProg_env (merge_env OptionProg.OptionProg_env_11 init_env))))
  let body := match ListProg.rev_v with
    | .Recclosure _ [(_,_,.Fun _ t)] _ => t
    | _ => ast.Var (Short (mlit "rev"))
  let base := write (mlit "rev") ListProg.rev_v E
  have h0 : nsLookup base.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  have introRev : ∀ xs : List α, (∀ u, LIST_TYPE a xs u →
      Eval (write (mlit "v4") u base) (ast.Fun (mlit "v3") body)
        (Arrow (LIST_TYPE a) (LIST_TYPE a) (fun ys => xs.reverse ++ ys))) →
      AppReturns (LIST_TYPE a xs) ListProg.rev_v
        (Arrow (LIST_TYPE a) (LIST_TYPE a) (fun ys => xs.reverse ++ ys)) := by
    intro xs h u hu rs po
    obtain ⟨w,m,p,hw,hv⟩ := h u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,ListProg.rev_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  intro xs
  induction xs
  all_goals
      apply introRev
      intro u hu
      apply Eval_Fun
      intro w ys hw
      simp only [body,ListProg.rev_v]
      apply Aux.M5PartA.matEval (P := fun y => y = u)
      · rw [Eval_Var_SIMP,if_neg (by simp +decide [mlit]),Eval_Var_SIMP,if_pos rfl]
      rintro _ rfl s
      rw [LIST_TYPE] at hu
      first | subst hu | obtain ⟨i,j,rfl,hi,hj⟩ := hu
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first
      | apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | rename_i x xs ih
        apply Eval_Arrow (LIST_TYPE a) _ (fun ys => xs.reverse ++ ys)
        · apply Eval_Arrow (ml_translator.Eq (LIST_TYPE a) xs) _
            (fun l ys => l.reverse ++ ys) _ _ _ xs
          · have step : Arrow (ml_translator.Eq (LIST_TYPE a) xs)
                (Arrow (LIST_TYPE a) (LIST_TYPE a)) (fun l ys => l.reverse ++ ys) ListProg.rev_v := by
              rintro _ z ⟨rfl,hz⟩
              exact ih z hz
            apply Eval_Var_Short _ _ step; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Eq
          apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply listCons
        · exact h1
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

theorem revList (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE ListProg.reverse_v := by
  unfold ListProg.reverse_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u xs hu
  rw [show REVERSE xs = xs.reverse ++ [] by simp [REVERSE]]
  apply Eval_Arrow (LIST_TYPE a) _ (fun ys => xs.reverse ++ ys) _ _ _ []
  · apply Eval_Arrow (LIST_TYPE a) _ (fun l ys => l.reverse ++ ys) _ _ _ xs
    · apply Eval_Var_Short _ _ (revAcc a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  apply listNil
  change nsLookup («namespace».Bind _ _) _ = _
  simp +decide [nsLookup,ALOOKUP,mlit]

theorem queueCon {n m : Nat} {xs ys : List α} {i j k z : ast.exp}
    (h : nsLookup env.c (Short (mlit "Queue")) = some (4,TypeStamp (mlit "Queue") 6 0))
    (hi : Eval env i (NUM n)) (hj : Eval env j (LIST_TYPE a xs))
    (hk : Eval env k (NUM m)) (hz : Eval env z (LIST_TYPE a ys)) :
    Eval env (ast.Con (some (Short (mlit "Queue"))) [i,j,k,z])
      (BANKERSQUEUE_QUEUE_TYPE a (QUEUE n xs m ys)) := by
  apply Eval_Con _ _ _ [(NUM n,i),(LIST_TYPE a xs,j),(NUM m,k),(LIST_TYPE a ys,z)]
    (TypeStamp (mlit "Queue") 6 0)
  refine ⟨h,⟨hi,hj,hk,hz,trivial⟩,?_⟩
  rintro (_|⟨u,_|⟨w,_|⟨o,_|⟨p,_|os⟩⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨u,w,o,p,rfl,g⟩

theorem checkFront (a : α → v → Prop) :
    Arrow (BANKERSQUEUE_QUEUE_TYPE a) (BANKERSQUEUE_QUEUE_TYPE a) checkf checkf_v := by
  unfold checkf_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨n,f,m,r⟩ hu
  have look : nsLookup (merge_env BankersQueue_env_1 init_env).c (Short (mlit "Queue")) =
      some (4,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look
  rw [BANKERSQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,z,rfl,hi,hj,hk,hz⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k,z])
  · rw [Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [checkf]
  apply Aux.M5PartA.ifBool (p := m ≤ n)
  · apply Eval_NUM_LESS_EQ
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · intro h
    rw [if_pos h]
    apply queueCon
    · exact look
    · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  intro h
  rw [if_neg h]
  apply queueCon
  · exact look
  · apply Eval_NUM_ADD
    · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_ListAppend
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE
    · apply Eval_Var_general _ _ _ (revList a)
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · exact Eval_Val_NUM _ 0
  apply listNil
  change nsLookup («namespace».Bind _ _) _ = _
  simp +decide [nsLookup,ALOOKUP,mlit]

end Aux.M7PartD

namespace BankersQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

theorem tail_v_thm (a : α → v → Prop) (v : queue α) (h : PRECONDITION (tail_side v)) :
    Arrow (ml_translator.Eq (BANKERSQUEUE_QUEUE_TYPE a) v) (BANKERSQUEUE_QUEUE_TYPE a) tail tail_v := by
  unfold tail_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  obtain ⟨r,m,f,x,n,rfl⟩ := h.1
  have hn := (h.2 n (x::f) m r rfl x f).2 rfl
  have look : nsLookup (merge_env BankersQueue_env_4 init_env).c (Short (mlit "Queue")) =
      some (4,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look
  rw [BANKERSQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,z,rfl,hi,hj,hk,hz⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k,z])
  · rw [Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  have h0 : nsLookup (merge_env BankersQueue_env_4 init_env).c (Short (mlit "[]")) =
      some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env BankersQueue_env_4 init_env).c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  apply Aux.M5PartA.matEval (P := fun y => y = j)
  · apply Eval_Var_Short (fun u => u = j) j (show j = j from rfl); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl t
  rw [LIST_TYPE] at hj
  obtain ⟨w,o,rfl,hw,ho⟩ := hj
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [tail]
  apply Eval_Arrow (BANKERSQUEUE_QUEUE_TYPE a) _ checkf
  · apply Eval_Var_Short _ _ (Aux.M7PartD.checkFront a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  apply Aux.M7PartD.queueCon
  · exact look
  · apply Eval_NUM_SUB
    · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · exact Eval_Val_NUM _ 1
    · exact hn
  · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: (BANKERSQUEUE_QUEUE_TYPE a ⟶ a ⟶ BANKERSQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm (a : α → v → Prop) :
    Arrow (BANKERSQUEUE_QUEUE_TYPE a) (Arrow a (BANKERSQUEUE_QUEUE_TYPE a)) snoc snoc_1_v := by
  unfold snoc_1_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨n,f,m,r⟩ hu
  apply Eval_Fun
  intro w x hw
  have look : nsLookup (merge_env BankersQueue_env_2 init_env).c (Short (mlit "Queue")) =
      some (4,TypeStamp (mlit "Queue") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at look
  rw [BANKERSQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,z,rfl,hi,hj,hk,hz⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k,z])
  · rw [Eval_Var_SIMP,if_neg (by simp +decide [mlit]),Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,look,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [snoc]
  apply Eval_Arrow (BANKERSQUEUE_QUEUE_TYPE a) _ checkf
  · apply Eval_Var_Short _ _ (Aux.M7PartD.checkFront a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  apply Aux.M7PartD.queueCon
  · exact look
  · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_NUM_ADD
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    exact Eval_Val_NUM _ 1
  apply Aux.M7PartD.listCons
  · change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: (BANKERSQUEUE_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (BANKERSQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨n,x,m,l⟩ hu
  rw [BANKERSQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,z,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k,z])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env BankersQueue_env_0 init_env).c (Short (mlit "Queue")) =
      some (4, TypeStamp (mlit "Queue") 6 0) := by
    unfold merge_env BankersQueue_env_0 BankersQueue_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env BankersQueue_env_0 init_env).c (Short (implode (HOL.lit "Queue"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [is_empty]
    apply Eval_NUM_EQ
    · exact Eval_Var_Short _ _ hi _ _ (by cases (merge_env BankersQueue_env_0 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])
    · exact Eval_Val_NUM _ 0

/- HOL4: [PRECONDITION (head_side v)]
  ⊢ (Eq (BANKERSQUEUE_QUEUE_TYPE a) v ⟶ a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v : queue α) (h : PRECONDITION (head_side v)) :
    Arrow (ml_translator.Eq (BANKERSQUEUE_QUEUE_TYPE a) v) a head head_v := by
  unfold head_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  obtain ⟨l,m,xs,x,n,rfl⟩ := h.1
  rw [BANKERSQUEUE_QUEUE_TYPE] at hu
  obtain ⟨i,j,k,z,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Queue") 6 0)) [i,j,k,z])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env BankersQueue_env_3 init_env).c (Short (mlit "Queue")) =
      some (4, TypeStamp (mlit "Queue") 6 0) := by
    unfold merge_env BankersQueue_env_3 BankersQueue_env_2 BankersQueue_env_1 BankersQueue_env_0 BankersQueue_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env BankersQueue_env_3 init_env).c (Short (implode (HOL.lit "Queue"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    have nilLook : nsLookup (merge_env BankersQueue_env_3 init_env).c (Short (mlit "[]")) =
        some (0,TypeStamp (mlit "[]") 1 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have consLook : nsLookup (merge_env BankersQueue_env_3 init_env).c (Short (mlit "::")) =
        some (2,TypeStamp (mlit "::") 1 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at nilLook consLook
    apply Aux.M5PartA.matEval (P := fun y => y = j)
    · apply Eval_Var_Short (fun y => y = j) j rfl
      cases (merge_env BankersQueue_env_3 init_env).v
      simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit]
    rintro _ rfl t
    rw [LIST_TYPE] at hj
    obtain ⟨u,v,rfl,hu,hv⟩ := hj
    all_goals
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          nilLook,consLook,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        exact Eval_Var_Short _ _ hu _ _ (by cases (merge_env BankersQueue_env_3 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: BANKERSQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : BANKERSQUEUE_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

/- HOL4: (BANKERSQUEUE_QUEUE_TYPE a ⟶ BANKERSQUEUE_QUEUE_TYPE a) checkf checkf_v -/
theorem checkf_v_thm (a : α → v → Prop) :
    Arrow (BANKERSQUEUE_QUEUE_TYPE a) (BANKERSQUEUE_QUEUE_TYPE a) checkf checkf_v := by
  exact Aux.M7PartD.checkFront a

end BankersQueue

