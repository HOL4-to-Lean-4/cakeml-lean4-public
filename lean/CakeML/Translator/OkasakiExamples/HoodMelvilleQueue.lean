-- Translation of CakeML `translator/okasaki-examples/HoodMelvilleQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Aux.M7PartB.Lists
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace HoodMelvilleQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype:
  status =
     Idle
   | Reversing num ('a list) ('a list) ('a list) ('a list)
   | Appending num ('a list) ('a list)
   | Finished ('a list) -/
inductive status (α : Type) where
  | Idle : status α
  | Reversing : (Nat) → (List α) → (List α) → (List α) → (List α) → status α
  | Appending : (Nat) → (List α) → (List α) → status α
  | Finished : (List α) → status α
instance {α : Type} : Nonempty (status α) := ⟨.Idle⟩
export status (Idle Reversing Appending Finished)
/- HOL4: (∀v f f0 f1. status_CASE Idle v f f0 f1 = v) ∧
  (∀a0 a1 a2 a3 a4 v f f0 f1. status_CASE (Reversing a0 a1 a2 a3 a4) v f f0 f1 = f a0 a1 a2 a3 a4) ∧
  (∀a0 a1 a2 v f f0 f1. status_CASE (Appending a0 a1 a2) v f f0 f1 = f0 a0 a1 a2) ∧
  ∀a0 v f f0 f1. status_CASE (Finished a0) v f f0 f1 = f1 a0 -/
def status_CASE {α ρ : Type} : status α → (ρ) → ((Nat) → (List α) → (List α) → (List α) → (List α) → ρ) → ((Nat) → (List α) → (List α) → ρ) → ((List α) → ρ) → ρ
  | .Idle, v, f, f0, f1 => v
  | .Reversing a0 a1 a2 a3 a4, v, f, f0, f1 => f a0 a1 a2 a3 a4
  | .Appending a0 a1 a2, v, f, f0, f1 => f0 a0 a1 a2
  | .Finished a0, v, f, f0, f1 => f1 a0
/- HOL4: (∀f0. status_size f0 Idle = 0) ∧
  (∀f0 a0 a1 a2 a3 a4.
     status_size f0 (Reversing a0 a1 a2 a3 a4) =
     1 + a0 + list_size f0 a1 + list_size f0 a2 + list_size f0 a3 + list_size f0 a4) ∧
  (∀f0 a0 a1 a2. status_size f0 (Appending a0 a1 a2) = 1 + a0 + list_size f0 a1 + list_size f0 a2) ∧
  ∀f0 a0. status_size f0 (Finished a0) = 1 + list_size f0 a0 -/
def status_size  {α : Type} (f0 : α → Nat) : status α → Nat
  | .Idle => 0
  | .Reversing a0 a1 a2 a3 a4 => ((((1 + a0) + (HOL.list_size f0 a1)) + (HOL.list_size f0 a2)) + (HOL.list_size f0 a3)) + (HOL.list_size f0 a4)
  | .Appending a0 a1 a2 => ((1 + a0) + (HOL.list_size f0 a1)) + (HOL.list_size f0 a2)
  | .Finished a0 => 1 + (HOL.list_size f0 a0)
/- HOL4: statusMAP f Idle = Idle ∧
  statusMAP f (Reversing a0 a1 a2 a3 a4) = Reversing a0 (MAP f a1) (MAP f a2) (MAP f a3) (MAP f a4) ∧
  statusMAP f (Appending a0 a1 a2) = Appending a0 (MAP f a1) (MAP f a2) ∧
  statusMAP f (Finished a0) = Finished (MAP f a0) -/
def statusMAP {α β : Type} (f : α → β) : status α → status β
  | .Idle => Idle
  | .Reversing a0 a1 a2 a3 a4 => Reversing a0 (MAP f a1) (MAP f a2) (MAP f a3) (MAP f a4)
  | .Appending a0 a1 a2 => Appending a0 (MAP f a1) (MAP f a2)
  | .Finished a0 => Finished (MAP f a0)
/- HOL4: statusSET Idle = ∅ ∧ statusSET (Reversing a0 a1 a2 a3 a4) = set a1 ∪ (set a2 ∪ (set a3 ∪ set a4)) ∧
  statusSET (Appending a0 a1 a2) = set a1 ∪ set a2 ∧ statusSET (Finished a0) = set a0 -/
def statusSET {α : Type} : status α → set α
  | .Idle => EMPTY
  | .Reversing a0 a1 a2 a3 a4 => UNION (LIST_TO_SET a1) (UNION (LIST_TO_SET a2) (UNION (LIST_TO_SET a3) (LIST_TO_SET a4)))
  | .Appending a0 a1 a2 => UNION (LIST_TO_SET a1) (LIST_TO_SET a2)
  | .Finished a0 => LIST_TO_SET a0
/- HOL4: statusREL = (λR x y. ∃z. (∀p. p ∈ statusSET z ⇒ R (FST p) (SND p)) ∧ statusMAP FST z = x ∧ statusMAP SND z = y) -/
def statusREL {α β : Type} (R : α → β → Prop) (x : status α) (y : status β) : Prop :=
  ∃ z : status (α × β), (∀ p, p ∈ statusSET z → R p.1 p.2) ∧ statusMAP Prod.fst z = x ∧ statusMAP Prod.snd z = y
def Aux.status_from {α : Type} : Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α)) → status α
  | .inl () => .Idle 
  | .inr (.inl (x0, x1, x2, x3, x4)) => .Reversing x0 x1 x2 x3 x4
  | .inr (.inr (.inl (x0, x1, x2))) => .Appending x0 x1 x2
  | .inr (.inr (.inr (x0))) => .Finished x0
def Aux.status_to {α : Type} : status α → Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α))
  | .Idle  => .inl ()
  | .Reversing x0 x1 x2 x3 x4 => .inr (.inl (x0, x1, x2, x3, x4))
  | .Appending x0 x1 x2 => .inr (.inr (.inl (x0, x1, x2)))
  | .Finished x0 => .inr (.inr (.inr (x0)))
def Aux.status_layerSET {α : Type} : Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α)) → set α
  | .inl () => EMPTY
  | .inr (.inl (x0, x1, x2, x3, x4)) => (UNION (UNION (UNION (LIST_TO_SET x1) (LIST_TO_SET x2)) (LIST_TO_SET x3)) (LIST_TO_SET x4))
  | .inr (.inr (.inl (x0, x1, x2))) => (UNION (LIST_TO_SET x1) (LIST_TO_SET x2))
  | .inr (.inr (.inr (x0))) => (LIST_TO_SET x0)
/- HOL4: (∀a. status_ABS (status_REP a) = a) ∧ ∀r. (λx. T) r ⇔ status_REP (status_ABS r) = r -/
/- HOL4: ∀f. statusMAP f =
      status_ABS ∘ SUM_MAP I (SUM_MAP (I ## MAP f ## MAP f ## MAP f ## MAP f) (SUM_MAP (I ## MAP f ## MAP f) (MAP f))) ∘
      status_REP -/
/- HOL4: statusSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S
          ($UNION ∘
           BIMG
             (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                (BIMG
                   (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
                      (BIMG
                         (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
                            (BIMG (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND)) ∘
                       setSND)) ∘ setSND)) ∘ setL)
          (BIMG
             (S
                ($UNION ∘
                 BIMG
                   (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                      (BIMG (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND)) ∘
                 setL) (BIMG (BIMG $= ∘ set) ∘ setR)) ∘ setR)) ∘ setR) ∘ status_REP -/
structure Aux.statusFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α))) (status α)
  natural : ∀ {α β : Type} (f : α → β) (x : status α),
    statusMAP f x = (bij β).abs ((Sum.map _root_.id (Sum.map (Prod.map _root_.id (Prod.map (List.map f) (Prod.map (List.map f) (Prod.map (List.map f) (List.map f))))) (Sum.map (Prod.map _root_.id (Prod.map (List.map f) (List.map f))) (List.map f)))) ((bij α).rep x))
  support : ∀ {α : Type} (x : status α), statusSET x = Aux.status_layerSET ((bij α).rep x)
def Aux.status_family : Aux.statusFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.status_from, Aux.status_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by
    intro α x
    cases x <;> first
      | rfl
      | (funext y; simp [Aux.status_to, statusSET, Aux.status_layerSET, UNION, INSERT, EMPTY, or_assoc])⟩⟩
/- HOL4: (∀a. status_ABS (status_REP a) = a) ∧ ∀r. (λx. T) r ⇔ status_REP (status_ABS r) = r -/
def status_ABS {α : Type} : Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α)) → status α := (Aux.status_family.bij α).abs
/- HOL4: (∀a. status_ABS (status_REP a) = a) ∧ ∀r. (λx. T) r ⇔ status_REP (status_ABS r) = r -/
def status_REP {α : Type} : status α → Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α)) := (Aux.status_family.bij α).rep
/- HOL4: status_CONS = status_ABS -/
def status_CONS {α : Type} : Unit ⊕ ((Nat) × (List α) × (List α) × (List α) × (List α)) ⊕ ((Nat) × (List α) × (List α)) ⊕ ((List α)) → status α := status_ABS
/- HOL4: Datatype:
  queue = QUEUE num ('a list) ('a status) num ('a list) -/
inductive queue (α : Type) where
  | QUEUE : (Nat) → (List α) → (status α) → (Nat) → (List α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.QUEUE Classical.ofNonempty [] Classical.ofNonempty Classical.ofNonempty []⟩
export queue (QUEUE)
/- HOL4: ∀a0 a1 a2 a3 a4 f. queue_CASE (QUEUE a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def queue_CASE {α ρ : Type} : queue α → ((Nat) → (List α) → (status α) → (Nat) → (List α) → ρ) → ρ
  | .QUEUE a0 a1 a2 a3 a4, f => f a0 a1 a2 a3 a4
/- HOL4: ∀f0 a0 a1 a2 a3 a4.
    queue_size f0 (QUEUE a0 a1 a2 a3 a4) = 1 + a0 + list_size f0 a1 + status_size f0 a2 + a3 + list_size f0 a4 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .QUEUE a0 a1 a2 a3 a4 => ((((1 + a0) + (HOL.list_size f0 a1)) + (status_size f0 a2)) + a3) + (HOL.list_size f0 a4)
/- HOL4: queueMAP f (QUEUE a0 a1 a2 a3 a4) = QUEUE a0 (MAP f a1) (statusMAP f a2) a3 (MAP f a4) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .QUEUE a0 a1 a2 a3 a4 => QUEUE a0 (MAP f a1) (statusMAP f a2) a3 (MAP f a4)
/- HOL4: queueSET (QUEUE a0 a1 a2 a3 a4) = set a1 ∪ (statusSET a2 ∪ set a4) -/
def queueSET {α : Type} : queue α → set α
  | .QUEUE a0 a1 a2 a3 a4 => UNION (LIST_TO_SET a1) (UNION (statusSET a2) (LIST_TO_SET a4))
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((Nat) × (List α) × (status α) × (Nat) × (List α)) → queue α
  | (x0, x1, x2, x3, x4) => .QUEUE x0 x1 x2 x3 x4
def Aux.queue_to {α : Type} : queue α → ((Nat) × (List α) × (status α) × (Nat) × (List α))
  | .QUEUE x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
def Aux.queue_layerSET {α : Type} : ((Nat) × (List α) × (status α) × (Nat) × (List α)) → set α
  | (x0, x1, x2, x3, x4) => (UNION (UNION (LIST_TO_SET x1) (statusSET x2)) (LIST_TO_SET x4))
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
/- HOL4: ∀f. queueMAP f = queue_ABS ∘ (I ## MAP f ## statusMAP f ## I ## MAP f) ∘ queue_REP -/
/- HOL4: queueSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setFST)
    (BIMG
       (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setFST)
          (BIMG
             (S ($UNION ∘ BIMG (BIMG $= ∘ statusSET) ∘ setFST)
                (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND)) ∘ setSND)) ∘ setSND) ∘
  queue_REP -/
structure Aux.queueFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((Nat) × (List α) × (status α) × (Nat) × (List α))) (queue α)
  natural : ∀ {α β : Type} (f : α → β) (x : queue α),
    queueMAP f x = (bij β).abs ((Prod.map _root_.id (Prod.map (List.map f) (Prod.map (statusMAP f) (Prod.map _root_.id (List.map f))))) ((bij α).rep x))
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
def queue_ABS {α : Type} : ((Nat) × (List α) × (status α) × (Nat) × (List α)) → queue α := (Aux.queue_family.bij α).abs
/- HOL4: (∀a. queue_ABS (queue_REP a) = a) ∧ ∀r. (λx. T) r ⇔ queue_REP (queue_ABS r) = r -/
def queue_REP {α : Type} : queue α → ((Nat) × (List α) × (status α) × (Nat) × (List α)) := (Aux.queue_family.bij α).rep
/- HOL4: queue_CONS = queue_ABS -/
def queue_CONS {α : Type} : ((Nat) × (List α) × (status α) × (Nat) × (List α)) → queue α := queue_ABS

/- HOL4: ∀s. exec s =
      case s of
        Idle => Idle
      | Reversing ok v10 f' [] r' => Reversing ok v10 f' [] r'
      | Reversing ok [] f' [y] r' => Appending ok f' (y::r')
      | Reversing ok [] f' (y::v28::v29) r' => Reversing ok [] f' (y::v28::v29) r'
      | Reversing ok (x::f) f' (y::r) r' => Reversing (ok + 1) f (x::f') r (y::r')
      | Appending 0 [] v16 => Finished v16
      | Appending (SUC v37) [] v16 => Appending (SUC v37) [] v16
      | Appending 0 (v34::v35) v16 => Finished v16
      | Appending (SUC v40) (v34::v35) v16 => Appending (SUC v40 − 1) v35 (v34::v16)
      | Finished v17 => Finished v17 -/
def exec (s : status α) : status α :=
  match s with | .Idle => Idle | .Reversing ok v10 f' [] r' => Reversing ok v10 f' [] r' | .Reversing ok [] f' [y] r' => Appending ok f' (y :: r') | .Reversing ok [] f' (y :: (v28 :: v29)) r' => Reversing ok [] f' (y :: (v28 :: v29)) r' | .Reversing ok (x :: f) f' (y :: r) r' => Reversing (ok + 1) f (x :: f') r (y :: r') | .Appending 0 [] v16 => Finished v16 | .Appending (v37 + 1) [] v16 => Appending (v37 + 1) [] v16 | .Appending 0 (v34 :: v35) v16 => Finished v16 | .Appending (v40 + 1) (v34 :: v35) v16 => Appending ((v40 + 1) - 1) v35 (v34 :: v16) | .Finished v17 => Finished v17 
/- HOL4: ∀s. invalidate s =
      case s of
        Idle => Idle
      | Reversing ok f f' r r' => Reversing (ok − 1) f f' r r'
      | Appending 0 f'' [] => Appending (0 − 1) f'' []
      | Appending 0 f'' (x::r'') => Finished r''
      | Appending (SUC v20) f'' v16 => Appending (SUC v20 − 1) f'' v16
      | Finished v17 => Finished v17 -/
def invalidate (s : status α) : status α :=
  match s with | .Idle => Idle | .Reversing ok f f' r r' => Reversing (ok - 1) f f' r r' | .Appending 0 f'' [] => Appending (0 - 1) f'' [] | .Appending 0 f'' (x :: r'') => Finished r'' | .Appending (v20 + 1) f'' v16 => Appending ((v20 + 1) - 1) f'' v16 | .Finished v17 => Finished v17 
/- HOL4: ∀lenf f state lenr r.
    exec2 (QUEUE lenf f state lenr r) =
    case exec (exec state) of
      Idle => QUEUE lenf f Idle lenr r
    | Reversing v9 v10 v11 v12 v13 => QUEUE lenf f (Reversing v9 v10 v11 v12 v13) lenr r
    | Appending v14 v15 v16 => QUEUE lenf f (Appending v14 v15 v16) lenr r
    | Finished newf => QUEUE lenf newf Idle lenr r -/
def exec2 : queue α → queue α
  | .QUEUE lenf f state lenr r => match exec (exec state) with | .Idle => QUEUE lenf f Idle lenr r | .Reversing v9 v10 v11 v12 v13 => QUEUE lenf f (Reversing v9 v10 v11 v12 v13) lenr r | .Appending v14 v15 v16 => QUEUE lenf f (Appending v14 v15 v16) lenr r | .Finished newf => QUEUE lenf newf Idle lenr r 
/- HOL4: ∀lenf f state lenr r.
    check (QUEUE lenf f state lenr r) =
    if lenr ≤ lenf then exec2 (QUEUE lenf f state lenr r)
    else (let newstate = Reversing 0 f [] r [] in exec2 (QUEUE (lenf + lenr) f newstate 0 [])) -/
def check : queue α → queue α
  | .QUEUE lenf f state lenr r => if lenr ≤ lenf then exec2 (QUEUE lenf f state lenr r) else let newstate := Reversing 0 f [] r []; exec2 (QUEUE (lenf + lenr) f newstate 0 [])
/- HOL4: empty = QUEUE 0 [] Idle 0 [] -/
def empty : queue α :=
  QUEUE 0 [] Idle 0 []
/- HOL4: ∀lenf v0 v1 v2 v3. is_empty lenf v0 v1 v2 v3 ⇔ lenf = 0 -/
def is_empty (lenf : Nat) (v0 : α) (v1 : β) (v2 : γ) (v3 : δ) : Prop :=
  lenf = 0
/- HOL4: ∀lenf f state lenr r x. snoc (QUEUE lenf f state lenr r) x = check (QUEUE lenf f state (lenr + 1) (x::r)) -/
def snoc : queue α → α → queue α
  | .QUEUE lenf f state lenr r, x => check (QUEUE lenf f state (lenr + 1) (x :: r))
/- HOL4: head = WFREC (@R. WF R) (λhead a. case a of QUEUE v0 [] v2 v3 v4 => ARB | QUEUE v0 (x::v1) v2 v3 v4 => I x) -/
/- HOL4: head (QUEUE v0 (x::v1) v2 v3 v4) = x -/
def head [Nonempty α] : queue α → α
  | .QUEUE v0 (x :: v1) v2 v3 v4 => x
  | _ => ARB
/- HOL4: tail =
  WFREC (@R. WF R)
    (λtail a.
       case a of
         QUEUE lenf [] state lenr r => ARB
       | QUEUE lenf (x::f) state lenr r => I (check (QUEUE (lenf − 1) f (invalidate state) lenr r))) -/
/- HOL4: tail (QUEUE lenf (x::f) state lenr r) = check (QUEUE (lenf − 1) f (invalidate state) lenr r) -/
def tail : queue α → queue α
  | .QUEUE lenf (x :: f) state lenr r => check (QUEUE (lenf - 1) f (invalidate state) lenr r)
  | _ => ARB
/- HOL4: ∀v12.
    invalidate_side v12 ⇔
    ∀v5 v4 v3 v2 v1 v10 v9 v8.
      (v12 = Reversing v5 v4 v3 v2 v1 ⇒ 1 ≤ v5) ∧ (v12 = Appending v10 v9 v8 ⇒ v10 = 0 ⇒ v8 ≠ []) -/
def invalidate_side (v12 : status α) : Prop :=
  ∀ v5 v4 v3 v2 v1 v10 v9 v8, ((v12 = (Reversing v5 v4 v3 v2 v1)) → (1 ≤ v5)) ∧ ((v12 = (Appending v10 v9 v8)) → ((v10 = 0) → (v8 ≠ [])))
/- HOL4: ∀v. head_side v ⇔ (∃v4 v3 v2 v1 x v0. v = QUEUE v0 (x::v1) v2 v3 v4) ∧ ∀v7 v5 v4 v3. v ≠ QUEUE v7 [] v5 v4 v3 -/
def head_side (v : queue α) : Prop :=
  (∃ v4 v3 v2 v1 x v0, v = (QUEUE v0 (x :: v1) v2 v3 v4)) ∧ (∀ v7 v5 v4 v3, v ≠ (QUEUE v7 [] v5 v4 v3))
/- HOL4: ∀v. tail_side v ⇔
      (∃r lenr state f x lenf. v = QUEUE lenf (x::f) state lenr r) ∧
      ∀v7 v6 v5 v4 v3. v = QUEUE v7 v6 v5 v4 v3 ⇒ ∀v2 v1. v6 ≠ [] ∧ (v6 = v2::v1 ⇒ 1 ≤ v7 ∧ invalidate_side v5) -/
def tail_side (v : queue α) : Prop :=
  (∃ r lenr state f x lenf, v = (QUEUE lenf (x :: f) state lenr r)) ∧ (∀ v7 v6 v5 v4 v3, (v = (QUEUE v7 v6 v5 v4 v3)) → (∀ v2 v1, (v6 ≠ []) ∧ ((v6 = (v2 :: v1)) → ((1 ≤ v7) ∧ (invalidate_side v5)))))

/- HOL4: (∀t_'a_v. HOODMELVILLEQUEUE_STATUS_v t_'a_v Idle = Conv (SOME (TypeStamp «Idle» 6 0)) []) ∧
  (∀t_'a_v n l l0 l1 l2.
     HOODMELVILLEQUEUE_STATUS_v t_'a_v (Reversing n l l0 l1 l2) =
     Conv (SOME (TypeStamp «Reversing» 6 1))
       [NUM_v n; LIST_v t_'a_v l; LIST_v t_'a_v l0; LIST_v t_'a_v l1; LIST_v t_'a_v l2]) ∧
  (∀t_'a_v n l l0.
     HOODMELVILLEQUEUE_STATUS_v t_'a_v (Appending n l l0) =
     Conv (SOME (TypeStamp «Appending» 6 2)) [NUM_v n; LIST_v t_'a_v l; LIST_v t_'a_v l0]) ∧
  ∀t_'a_v l. HOODMELVILLEQUEUE_STATUS_v t_'a_v (Finished l) = Conv (SOME (TypeStamp «Finished» 6 3)) [LIST_v t_'a_v l] -/
def HOODMELVILLEQUEUE_STATUS_v (t_'a_v : α → v) : status α → v
  | .Idle => Conv (some (TypeStamp (mlit "Idle") 6 0)) []
  | .Reversing n l l0 l1 l2 => Conv (some (TypeStamp (mlit "Reversing") 6 1)) [NUM_v n, LIST_v t_'a_v l, LIST_v t_'a_v l0, LIST_v t_'a_v l1, LIST_v t_'a_v l2]
  | .Appending n l l0 => Conv (some (TypeStamp (mlit "Appending") 6 2)) [NUM_v n, LIST_v t_'a_v l, LIST_v t_'a_v l0]
  | .Finished l => Conv (some (TypeStamp (mlit "Finished") 6 3)) [LIST_v t_'a_v l]
/- HOL4: (∀a v. HOODMELVILLEQUEUE_STATUS_TYPE a Idle v ⇔ v = Conv (SOME (TypeStamp «Idle» 6 0)) []) ∧
  (∀a x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_ v.
     HOODMELVILLEQUEUE_STATUS_TYPE a (Reversing x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4 v3_5.
       v = Conv (SOME (TypeStamp «Reversing» 6 1)) [v3_1; v3_2; v3_3; v3_4; v3_5] ∧ NUM x_5_x2_1_ v3_1 ∧
       LIST_TYPE a x_4_x2_2_ v3_2 ∧ LIST_TYPE a x_3_x2_3_ v3_3 ∧ LIST_TYPE a x_2_x2_4_ v3_4 ∧ LIST_TYPE a x_1_x2_5_ v3_5) ∧
  (∀a x_8_x3_1_ x_7_x3_2_ x_6_x3_3_ v.
     HOODMELVILLEQUEUE_STATUS_TYPE a (Appending x_8_x3_1_ x_7_x3_2_ x_6_x3_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Appending» 6 2)) [v2_1; v2_2; v2_3] ∧ NUM x_8_x3_1_ v2_1 ∧
       LIST_TYPE a x_7_x3_2_ v2_2 ∧ LIST_TYPE a x_6_x3_3_ v2_3) ∧
  ∀a x_9_x4_1_ v.
    HOODMELVILLEQUEUE_STATUS_TYPE a (Finished x_9_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Finished» 6 3)) [v1_1] ∧ LIST_TYPE a x_9_x4_1_ v1_1 -/
def HOODMELVILLEQUEUE_STATUS_TYPE (a : α → v → Prop) : status α → v → Prop
  | .Idle, v => v = (Conv (some (TypeStamp (mlit "Idle") 6 0)) [])
  | .Reversing x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ x_1_x2_5_, v => ∃ v3_1 v3_2 v3_3 v3_4 v3_5, (v = (Conv (some (TypeStamp (mlit "Reversing") 6 1)) [v3_1, v3_2, v3_3, v3_4, v3_5])) ∧ ((NUM x_5_x2_1_ v3_1) ∧ ((LIST_TYPE a x_4_x2_2_ v3_2) ∧ ((LIST_TYPE a x_3_x2_3_ v3_3) ∧ ((LIST_TYPE a x_2_x2_4_ v3_4) ∧ (LIST_TYPE a x_1_x2_5_ v3_5)))))
  | .Appending x_8_x3_1_ x_7_x3_2_ x_6_x3_3_, v => ∃ v2_1 v2_2 v2_3, (v = (Conv (some (TypeStamp (mlit "Appending") 6 2)) [v2_1, v2_2, v2_3])) ∧ ((NUM x_8_x3_1_ v2_1) ∧ ((LIST_TYPE a x_7_x3_2_ v2_2) ∧ (LIST_TYPE a x_6_x3_3_ v2_3)))
  | .Finished x_9_x4_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Finished") 6 3)) [v1_1])) ∧ (LIST_TYPE a x_9_x4_1_ v1_1)
/- HOL4: ∀t_'a_v n l s n0 l0.
    HOODMELVILLEQUEUE_QUEUE_v t_'a_v (QUEUE n l s n0 l0) =
    Conv (SOME (TypeStamp «Queue» 7 0))
      [NUM_v n; LIST_v t_'a_v l; HOODMELVILLEQUEUE_STATUS_v t_'a_v s; NUM_v n0; LIST_v t_'a_v l0] -/
def HOODMELVILLEQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .QUEUE n l s n0 l0 => Conv (some (TypeStamp (mlit "Queue") 7 0)) [NUM_v n, LIST_v t_'a_v l, HOODMELVILLEQUEUE_STATUS_v t_'a_v s, NUM_v n0, LIST_v t_'a_v l0]
/- HOL4: ∀a x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    HOODMELVILLEQUEUE_QUEUE_TYPE a (QUEUE x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Queue» 7 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ NUM x_5_x1_1_ v1_1 ∧
      LIST_TYPE a x_4_x1_2_ v1_2 ∧ HOODMELVILLEQUEUE_STATUS_TYPE a x_3_x1_3_ v1_3 ∧ NUM x_2_x1_4_ v1_4 ∧
      LIST_TYPE a x_1_x1_5_ v1_5 -/
def HOODMELVILLEQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .QUEUE x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_, v => ∃ v1_1 v1_2 v1_3 v1_4 v1_5, (v = (Conv (some (TypeStamp (mlit "Queue") 7 0)) [v1_1, v1_2, v1_3, v1_4, v1_5])) ∧ ((NUM x_5_x1_1_ v1_1) ∧ ((LIST_TYPE a x_4_x1_2_ v1_2) ∧ ((HOODMELVILLEQUEUE_STATUS_TYPE a x_3_x1_3_ v1_3) ∧ ((NUM x_2_x1_4_ v1_4) ∧ (LIST_TYPE a x_1_x1_5_ v1_5)))))
/- HOL4: empty_v, specified by the saved theorem HOODMELVILLEQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := HOODMELVILLEQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: HoodMelvilleQueue_env =
  write_cons «Finished» (1,TypeStamp «Finished» 6 3)
    (write_cons «Appending» (3,TypeStamp «Appending» 6 2)
       (write_cons «Reversing» (5,TypeStamp «Reversing» 6 1)
          (write_cons «Idle» (0,TypeStamp «Idle» 6 0) ListProg_env_81))) -/
def HoodMelvilleQueue_env : sem_env v :=
  write_cons (mlit "Finished") (1, TypeStamp (mlit "Finished") 6 3) (write_cons (mlit "Appending") (3, TypeStamp (mlit "Appending") 6 2) (write_cons (mlit "Reversing") (5, TypeStamp (mlit "Reversing") 6 1) (write_cons (mlit "Idle") (0, TypeStamp (mlit "Idle") 6 0) ListProg_env_81)))
/- HOL4: exec_v =
  Closure (merge_env HoodMelvilleQueue_env init_env) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Short «Idle»)) [],Con (SOME (Short «Idle»)) []);
        (Pcon (SOME (Short «Reversing»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Reversing»))
               [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Con (SOME (Short «[]»)) []; Var (Short «v7»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Con (SOME (Short «Appending»))
                       [Var (Short «v11»); Var (Short «v9»);
                        Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v7»)]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Reversing»))
                       [Var (Short «v11»); Con (SOME (Short «[]»)) []; Var (Short «v9»);
                        Con (SOME (Short «::»))
                          [Var (Short «v6»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]];
                        Var (Short «v7»)])]);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Con (SOME (Short «Reversing»))
                   [App (Arith Add IntT) [Var (Short «v11»); Lit (IntLit 1)]; Var (Short «v3»);
                    Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v9»)]; Var (Short «v5»);
                    Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v7»)]])])]);
        (Pcon (SOME (Short «Appending»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
         Mat (Var (Short «v15»))
           [(Pcon (SOME (Short «[]»)) [],
             If (App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)])
               (Con (SOME (Short «Finished»)) [Var (Short «v14»)])
               (Con (SOME (Short «Appending»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []; Var (Short «v14»)]));
            (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
             If (App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)])
               (Con (SOME (Short «Finished»)) [Var (Short «v14»)])
               (Con (SOME (Short «Appending»))
                  [App (Arith Sub IntT) [Var (Short «v16»); Lit (IntLit 1)]; Var (Short «v12»);
                   Con (SOME (Short «::»)) [Var (Short «v13»); Var (Short «v14»)]]))]);
        (Pcon (SOME (Short «Finished»)) [Pvar «v17»],Con (SOME (Short «Finished»)) [Var (Short «v17»)])]) -/
def exec_v : v :=
  Closure (merge_env HoodMelvilleQueue_env init_env) (mlit "v18") (ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon (some (Short (mlit "Idle"))) [], ast.Con (some (Short (mlit "Idle"))) []), (ast.Pcon (some (Short (mlit "Reversing"))) [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Reversing"))) [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Appending"))) [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))]]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Reversing"))) [ast.Var (Short (mlit "v11")), ast.Con (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v7"))])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Reversing"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v11")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v7"))]])])]), (ast.Pcon (some (Short (mlit "Appending"))) [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15"), ast.Pvar (mlit "v14")], ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v16")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Finished"))) [ast.Var (Short (mlit "v14"))]) (ast.Con (some (Short (mlit "Appending"))) [ast.Var (Short (mlit "v16")), ast.Con (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v14"))])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v16")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Finished"))) [ast.Var (Short (mlit "v14"))]) (ast.Con (some (Short (mlit "Appending"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v16")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v12")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v14"))]]))]), (ast.Pcon (some (Short (mlit "Finished"))) [ast.Pvar (mlit "v17")], ast.Con (some (Short (mlit "Finished"))) [ast.Var (Short (mlit "v17"))])])
/- HOL4: HoodMelvilleQueue_env_0 = write «exec» exec_v HoodMelvilleQueue_env -/
def HoodMelvilleQueue_env_0 : sem_env v :=
  write (mlit "exec") exec_v HoodMelvilleQueue_env
/- HOL4: invalidate_v =
  Closure (merge_env HoodMelvilleQueue_env_0 init_env) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Idle»)) [],Con (SOME (Short «Idle»)) []);
        (Pcon (SOME (Short «Reversing»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Reversing»))
           [App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)]; Var (Short «v4»); Var (Short «v3»);
            Var (Short «v2»); Var (Short «v1»)]);
        (Pcon (SOME (Short «Appending»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
         If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                Con (SOME (Short «Appending»))
                  [App (Arith Sub IntT) [Lit (IntLit 0); Lit (IntLit 1)]; Var (Short «v9»); Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «Finished»)) [Var (Short «v6»)])])
           (Con (SOME (Short «Appending»))
              [App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)]; Var (Short «v9»); Var (Short «v8»)]));
        (Pcon (SOME (Short «Finished»)) [Pvar «v11»],Con (SOME (Short «Finished»)) [Var (Short «v11»)])]) -/
def invalidate_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_0 init_env) (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Idle"))) [], ast.Con (some (Short (mlit "Idle"))) []), (ast.Pcon (some (Short (mlit "Reversing"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Reversing"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Appending"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.IntLit 0)]) (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Appending"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Finished"))) [ast.Var (Short (mlit "v6"))])]) (ast.Con (some (Short (mlit "Appending"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v10")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8"))])), (ast.Pcon (some (Short (mlit "Finished"))) [ast.Pvar (mlit "v11")], ast.Con (some (Short (mlit "Finished"))) [ast.Var (Short (mlit "v11"))])])
/- HOL4: HoodMelvilleQueue_env_1 = write «invalidate» invalidate_v HoodMelvilleQueue_env_0 -/
def HoodMelvilleQueue_env_1 : sem_env v :=
  write (mlit "invalidate") invalidate_v HoodMelvilleQueue_env_0
/- HOL4: HoodMelvilleQueue_env_2 = write_cons «Queue» (5,TypeStamp «Queue» 7 0) HoodMelvilleQueue_env_1 -/
def HoodMelvilleQueue_env_2 : sem_env v :=
  write_cons (mlit "Queue") (5, TypeStamp (mlit "Queue") 7 0) HoodMelvilleQueue_env_1
/- HOL4: exec2_v =
  Closure (merge_env HoodMelvilleQueue_env_2 init_env) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
         Mat (App Opapp [Var (Short «exec»); App Opapp [Var (Short «exec»); Var (Short «v12»)]])
           [(Pcon (SOME (Short «Idle»)) [],
             Con (SOME (Short «Queue»))
               [Var (Short «v14»); Var (Short «v13»); Con (SOME (Short «Idle»)) []; Var (Short «v11»);
                Var (Short «v10»)]);
            (Pcon (SOME (Short «Reversing»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Queue»))
               [Var (Short «v14»); Var (Short «v13»);
                Con (SOME (Short «Reversing»))
                  [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)];
                Var (Short «v11»); Var (Short «v10»)]);
            (Pcon (SOME (Short «Appending»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
             Con (SOME (Short «Queue»))
               [Var (Short «v14»); Var (Short «v13»);
                Con (SOME (Short «Appending»)) [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)];
                Var (Short «v11»); Var (Short «v10»)]);
            (Pcon (SOME (Short «Finished»)) [Pvar «v9»],
             Con (SOME (Short «Queue»))
               [Var (Short «v14»); Var (Short «v9»); Con (SOME (Short «Idle»)) []; Var (Short «v11»); Var (Short «v10»)])])]) -/
def exec2_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_2 init_env) (mlit "v15") (ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "exec")), ast.App ast.Opapp [ast.Var (Short (mlit "exec")), ast.Var (Short (mlit "v12"))]]) [(ast.Pcon (some (Short (mlit "Idle"))) [], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Idle"))) [], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Reversing"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Reversing"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Appending"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v13")), ast.Con (some (Short (mlit "Appending"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Finished"))) [ast.Pvar (mlit "v9")], ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v14")), ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "Idle"))) [], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))])])])
/- HOL4: HoodMelvilleQueue_env_3 = write «exec2» exec2_v HoodMelvilleQueue_env_2 -/
def HoodMelvilleQueue_env_3 : sem_env v :=
  write (mlit "exec2") exec2_v HoodMelvilleQueue_env_2
/- HOL4: check_v =
  Closure (merge_env HoodMelvilleQueue_env_3 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»],
         If (App (Test (Compare Leq) IntT) [Var (Short «v3»); Var (Short «v6»)])
           (App Opapp
              [Var (Short «exec2»);
               Con (SOME (Short «Queue»))
                 [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]])
           (Let (SOME «v1»)
              (Con (SOME (Short «Reversing»))
                 [Lit (IntLit 0); Var (Short «v5»); Con (SOME (Short «[]»)) []; Var (Short «v2»);
                  Con (SOME (Short «[]»)) []])
              (App Opapp
                 [Var (Short «exec2»);
                  Con (SOME (Short «Queue»))
                    [App (Arith Add IntT) [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v5»); Var (Short «v1»);
                     Lit (IntLit 0); Con (SOME (Short «[]»)) []]])))]) -/
def check_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_3 init_env) (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.If (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v6"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "exec2")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]]) (ast.Let (some (mlit "v1")) (ast.Con (some (Short (mlit "Reversing"))) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]) (ast.App ast.Opapp [ast.Var (Short (mlit "exec2")), ast.Con (some (Short (mlit "Queue"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0), ast.Con (some (Short (mlit "[]"))) []]])))])
/- HOL4: HoodMelvilleQueue_env_4 = write «check» check_v HoodMelvilleQueue_env_3 -/
def HoodMelvilleQueue_env_4 : sem_env v :=
  write (mlit "check") check_v HoodMelvilleQueue_env_3
/- HOL4: HoodMelvilleQueue_env_5 = write «empty» empty_v HoodMelvilleQueue_env_4 -/
def HoodMelvilleQueue_env_5 : sem_env v :=
  write (mlit "empty") empty_v HoodMelvilleQueue_env_4
/- HOL4: is_empty_v =
  Closure (merge_env HoodMelvilleQueue_env_5 init_env) «v1»
    (Fun «v2» (Fun «v3» (Fun «v4» (Fun «v5» (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]))))) -/
def is_empty_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])))))
/- HOL4: HoodMelvilleQueue_env_6 = write «is_empty» is_empty_v HoodMelvilleQueue_env_5 -/
def HoodMelvilleQueue_env_6 : sem_env v :=
  write (mlit "is_empty") is_empty_v HoodMelvilleQueue_env_5
/- HOL4: snoc_1_v =
  Closure (merge_env HoodMelvilleQueue_env_6 init_env) «v6»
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
  Closure (merge_env HoodMelvilleQueue_env_6 init_env) (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "check")), ast.Con (some (Short (mlit "Queue"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v1"))]]])]))
/- HOL4: HoodMelvilleQueue_env_7 = write «snoc_1» snoc_1_v HoodMelvilleQueue_env_6 -/
def HoodMelvilleQueue_env_7 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v HoodMelvilleQueue_env_6
/- HOL4: head_v =
  Closure (merge_env HoodMelvilleQueue_env_7 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))])]) -/
def head_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_7 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])])
/- HOL4: HoodMelvilleQueue_env_8 = write «head» head_v HoodMelvilleQueue_env_7 -/
def HoodMelvilleQueue_env_8 : sem_env v :=
  write (mlit "head") head_v HoodMelvilleQueue_env_7
/- HOL4: tail_v =
  Closure (merge_env HoodMelvilleQueue_env_8 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Queue»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «check»);
                Con (SOME (Short «Queue»))
                  [App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)]; Var (Short «v1»);
                   App Opapp [Var (Short «invalidate»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»)]])])]) -/
def tail_v : v :=
  Closure (merge_env HoodMelvilleQueue_env_8 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Queue"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "check")), ast.Con (some (Short (mlit "Queue"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1")), ast.App ast.Opapp [ast.Var (Short (mlit "invalidate")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]])])])
/- HOL4: HoodMelvilleQueue_env_9 = write «tail» tail_v HoodMelvilleQueue_env_8 -/
def HoodMelvilleQueue_env_9 : sem_env v :=
  write (mlit "tail") tail_v HoodMelvilleQueue_env_8
/- HOL4: ∀ffi po.
    HoodMelvilleQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def HoodMelvilleQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    HoodMelvilleQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def HoodMelvilleQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    HoodMelvilleQueue_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def HoodMelvilleQueue_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_tail_code : ast.exp
  temp_snoc_1_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_invalidate_code : ast.exp
  temp_head_code : ast.exp
  temp_exec_code : ast.exp
  temp_exec2_code : ast.exp
  temp_empty_code : ast.exp
  temp_check_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: HoodMelvilleQueue$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: HoodMelvilleQueue$@temp____snoc_1_code____ : exp -/
def temp_snoc_1_code : ast.exp := temporaryCode.temp_snoc_1_code
/- HOL4: HoodMelvilleQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: HoodMelvilleQueue$@temp____invalidate_code____ : exp -/
def temp_invalidate_code : ast.exp := temporaryCode.temp_invalidate_code
/- HOL4: HoodMelvilleQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: HoodMelvilleQueue$@temp____exec_code____ : exp -/
def temp_exec_code : ast.exp := temporaryCode.temp_exec_code
/- HOL4: HoodMelvilleQueue$@temp____exec2_code____ : exp -/
def temp_exec2_code : ast.exp := temporaryCode.temp_exec2_code
/- HOL4: HoodMelvilleQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: HoodMelvilleQueue$@temp____check_code____ : exp -/
def temp_check_code : ast.exp := temporaryCode.temp_check_code

end HoodMelvilleQueue

namespace Aux.M7PartB
open HoodMelvilleQueue HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type} (a : α → v → Prop)

theorem hoodInvalidate (z : status α) (side : invalidate_side z) :
    Arrow (ml_translator.Eq (HOODMELVILLEQUEUE_STATUS_TYPE a) z)
      (HOODMELVILLEQUEUE_STATUS_TYPE a) invalidate invalidate_v := by
  apply closure
  rintro _ w ⟨rfl,hw⟩
  have hl0 : nsLookup (merge_env HoodMelvilleQueue_env_0 init_env).c (Short (mlit "Idle")) =
      some (0, TypeStamp (mlit "Idle") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl1 : nsLookup (merge_env HoodMelvilleQueue_env_0 init_env).c (Short (mlit "Reversing")) =
      some (5, TypeStamp (mlit "Reversing") 6 1) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl2 : nsLookup (merge_env HoodMelvilleQueue_env_0 init_env).c (Short (mlit "Appending")) =
      some (3, TypeStamp (mlit "Appending") 6 2) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl3 : nsLookup (merge_env HoodMelvilleQueue_env_0 init_env).c (Short (mlit "Finished")) =
      some (1, TypeStamp (mlit "Finished") 6 3) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  cases z
  case' Finished l => obtain ⟨i,rfl,hi⟩ := hw
  case' Appending n f r => obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hw
  case' Reversing n l f r t => obtain ⟨i,j,k,b,d,rfl,hi,hj,hk,hb,hd⟩ := hw
  case' Idle =>
    rw [HOODMELVILLEQUEUE_STATUS_TYPE] at hw
    subst w
  all_goals
    apply casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
    apply Exists.intro
    apply Exists.intro
    constructor
    · intro clk
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        litEq, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
      rfl
  · refine con0 (t := TypeStamp (mlit "Idle") 6 0) ?_ rfl
    exact hl0
  · have le := (side n l f r t 0 [] []).1 rfl
    refine con5 (Eval_NUM_SUB _ _ _ 1 n (readVar hi ?_) (Eval_Val_NUM _ 1) le)
      (readVar hj ?_) (readVar hk ?_) (readVar hb ?_) (readVar hd ?_) hl1 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hi ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro he
      subst n
      have hne := (side 0 [] [] [] [] 0 f r).2 rfl rfl
      cases r with
      | nil => exact False.elim (hne rfl)
      | cons x xs =>
        obtain ⟨u,v,rfl,hu,hv⟩ := hk
        refine consCase (x := u) (xs := v) ?_ ?_ (by apply litNe; decide) ?_ (con1 (readVar hv ?_) hl3 (fun _ g => ⟨_,rfl,g⟩))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro he
      cases n with
      | zero => exact False.elim (he rfl)
      | succ n =>
        refine con3 (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hi ?_) (Eval_Val_NUM _ 1)
          (by unfold PRECONDITION; omega)) (readVar hj ?_) (readVar hk ?_) hl2 (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine con1 (readVar hi ?_) hl3 (fun _ g => ⟨_,rfl,g⟩)
    repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem hoodStep : Arrow (HOODMELVILLEQUEUE_STATUS_TYPE a)
    (HOODMELVILLEQUEUE_STATUS_TYPE a) exec exec_v := by
  apply closure
  intro z w hw
  have hl0 : nsLookup (merge_env HoodMelvilleQueue_env init_env).c (Short (mlit "Idle")) =
      some (0, TypeStamp (mlit "Idle") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl1 : nsLookup (merge_env HoodMelvilleQueue_env init_env).c (Short (mlit "Reversing")) =
      some (5, TypeStamp (mlit "Reversing") 6 1) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl2 : nsLookup (merge_env HoodMelvilleQueue_env init_env).c (Short (mlit "Appending")) =
      some (3, TypeStamp (mlit "Appending") 6 2) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl3 : nsLookup (merge_env HoodMelvilleQueue_env init_env).c (Short (mlit "Finished")) =
      some (1, TypeStamp (mlit "Finished") 6 3) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  cases z
  case' Finished l => obtain ⟨i,rfl,hi⟩ := hw
  case' Appending n f r => obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hw
  case' Reversing n l f r t => obtain ⟨i,j,k,b,d,rfl,hi,hj,hk,hb,hd⟩ := hw
  case' Idle =>
    rw [HOODMELVILLEQUEUE_STATUS_TYPE] at hw
    subst w
  all_goals
    apply casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
    apply Exists.intro
    apply Exists.intro
    constructor
    · intro clk
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        litEq, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
      rfl
  · refine con0 (t := TypeStamp (mlit "Idle") 6 0) ?_ rfl
    exact hl0
  · cases r with
    | nil =>
      rw [LIST_TYPE] at hb
      subst b
      refine nilCase ?_ ?_ ?_ (con5 (readVar hi ?_) (readVar hj ?_) (readVar hk ?_)
        (nilList a ?_) (readVar hd ?_) hl1 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | cons y ys =>
      obtain ⟨u,v,rfl,hu,hv⟩ := hb
      refine consCase (x := u) (xs := v) ?_ ?_ (by apply litNe; decide) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      cases l with
      | nil =>
        rw [LIST_TYPE] at hj
        subst j
        refine nilCase ?_ ?_ ?_ ?_
        all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
        cases ys with
        | nil =>
          rw [LIST_TYPE] at hv
          subst v
          refine nilCase ?_ ?_ ?_ (con3 (readVar hi ?_) (readVar hk ?_)
            (consList (readVar hu ?_) (readVar hd ?_) ?_) hl2 (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
        | cons y' ys' =>
          obtain ⟨p,q,rfl,hp,hq⟩ := hv
          refine consCase (x := p) (xs := q) ?_ ?_ (by apply litNe; decide) ?_
            (con5 (readVar hi ?_) (nilList a ?_) (readVar hk ?_)
              (consList (readVar hu ?_) (consList (readVar hp ?_) (readVar hq ?_) ?_) ?_)
              (readVar hd ?_) hl1 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      | cons x xs =>
        obtain ⟨p,q,rfl,hp,hq⟩ := hj
        simp only [exec]
        refine consCase (x := p) (xs := q) ?_ ?_ (by apply litNe; decide) ?_
          (con5 (Eval_NUM_ADD _ _ _ n 1 (readVar hi ?_) (Eval_Val_NUM _ 1))
            (readVar hq ?_) (consList (readVar hp ?_) (readVar hk ?_) ?_) (readVar hv ?_)
            (consList (readVar hu ?_) (readVar hd ?_) ?_) hl1 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · cases f with
    | nil =>
      rw [LIST_TYPE] at hj
      subst j
      refine nilCase ?_ ?_ ?_ (Aux.M5PartA.ifBool
        (Eval_NUM_EQ _ _ _ n 0 (readVar hi ?_) (Eval_Val_NUM _ 0)) ?_ ?_)
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro he
        subst n
        refine con1 (readVar hk ?_) hl3 (fun _ g => ⟨_,rfl,g⟩)
        repeat (first | apply hit | apply skip; · apply litNe; decide)
      · intro he
        cases n with
        | zero => exact False.elim (he rfl)
        | succ n =>
          refine con3 (readVar hi ?_) (nilList a ?_) (readVar hk ?_) hl2 (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | cons x xs =>
      obtain ⟨u,v,rfl,hu,hv⟩ := hj
      refine consCase (x := u) (xs := v) ?_ ?_ (by apply litNe; decide) ?_ (Aux.M5PartA.ifBool
        (Eval_NUM_EQ _ _ _ n 0 (readVar hi ?_) (Eval_Val_NUM _ 0)) ?_ ?_)
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro he
        subst n
        refine con1 (readVar hk ?_) hl3 (fun _ g => ⟨_,rfl,g⟩)
        repeat (first | apply hit | apply skip; · apply litNe; decide)
      · intro he
        cases n with
        | zero => exact False.elim (he rfl)
        | succ n =>
          refine con3 (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hi ?_) (Eval_Val_NUM _ 1)
            (by unfold PRECONDITION; omega)) (readVar hv ?_)
            (consList (readVar hu ?_) (readVar hk ?_) ?_) hl2 (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine con1 (readVar hi ?_) hl3 (fun _ g => ⟨_,rfl,g⟩)
    repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem hoodTwice : Arrow (HOODMELVILLEQUEUE_QUEUE_TYPE a) (HOODMELVILLEQUEUE_QUEUE_TYPE a) exec2 exec2_v := by
  apply closure
  rintro ⟨n,f,z,m,r⟩ v hw
  have hl0 : nsLookup (merge_env HoodMelvilleQueue_env_2 init_env).c (Short (mlit "Idle")) =
      some (0, TypeStamp (mlit "Idle") 6 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl1 : nsLookup (merge_env HoodMelvilleQueue_env_2 init_env).c (Short (mlit "Reversing")) =
      some (5, TypeStamp (mlit "Reversing") 6 1) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl2 : nsLookup (merge_env HoodMelvilleQueue_env_2 init_env).c (Short (mlit "Appending")) =
      some (3, TypeStamp (mlit "Appending") 6 2) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have hl3 : nsLookup (merge_env HoodMelvilleQueue_env_2 init_env).c (Short (mlit "Finished")) =
      some (1, TypeStamp (mlit "Finished") 6 3) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  have h0 : nsLookup (merge_env HoodMelvilleQueue_env_2 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 7 0) := by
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
  rw [exec2]
  apply Aux.M5PartA.matEval (Eval_Arrow _ _ exec _ _ _ (exec z)
    (readVar (hoodStep a) (by repeat (first | apply hit | apply skip; · apply litNe; decide)))
    (Eval_Arrow _ _ exec _ _ _ z (readVar (hoodStep a) (by repeat (first | apply hit | apply skip; · apply litNe; decide)))
      (readVar hu (by repeat (first | apply hit | apply skip; · apply litNe; decide)))))
  intro w hw st'
  generalize exec (exec z) = z' at hw ⊢
  cases z'
  case' Finished l => obtain ⟨i,rfl,hi⟩ := hw
  case' Appending n' f' r' => obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hw
  case' Reversing n' l f' r' t' => obtain ⟨i,j,k,b,d,rfl,hi,hj,hk,hb,hd⟩ := hw
  case' Idle =>
    rw [HOODMELVILLEQUEUE_STATUS_TYPE] at hw
    subst w
  all_goals
    apply And.intro
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
    apply Exists.intro
    apply Exists.intro
    constructor
    case right =>
      intro clk
      simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        litEq, pmatch, pmatch_list, write, hl0, hl1, hl2, hl3, same_type, same_ctor, LENGTH]
      rfl
  · refine con5 (readVar hp ?_) (readVar hq ?_)
      (con0 (Q := HOODMELVILLEQUEUE_STATUS_TYPE a Idle) (t := TypeStamp (mlit "Idle") 6 0) ?_ rfl)
      (readVar hs ?_) (readVar ht ?_) (t := TypeStamp (mlit "Queue") 7 0) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine con5 (readVar hp ?_) (readVar hq ?_)
      (con5 (readVar hi ?_) (readVar hj ?_) (readVar hk ?_) (readVar hb ?_) (readVar hd ?_)
        (Q := HOODMELVILLEQUEUE_STATUS_TYPE a (Reversing n' l f' r' t')) (t := TypeStamp (mlit "Reversing") 6 1) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
      (readVar hs ?_) (readVar ht ?_) (t := TypeStamp (mlit "Queue") 7 0) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine con5 (readVar hp ?_) (readVar hq ?_)
      (con3 (readVar hi ?_) (readVar hj ?_) (readVar hk ?_)
        (Q := HOODMELVILLEQUEUE_STATUS_TYPE a (Appending n' f' r')) (t := TypeStamp (mlit "Appending") 6 2) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
      (readVar hs ?_) (readVar ht ?_) (t := TypeStamp (mlit "Queue") 7 0) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · refine con5 (readVar hp ?_) (readVar hi ?_)
      (con0 (Q := HOODMELVILLEQUEUE_STATUS_TYPE a Idle) (t := TypeStamp (mlit "Idle") 6 0) ?_ rfl)
      (readVar hs ?_) (readVar ht ?_) (t := TypeStamp (mlit "Queue") 7 0) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem hoodCheck : Arrow (HOODMELVILLEQUEUE_QUEUE_TYPE a) (HOODMELVILLEQUEUE_QUEUE_TYPE a) check check_v := by
  apply closure
  rintro ⟨n,f,z,m,r⟩ v hw
  have h0 : nsLookup (merge_env HoodMelvilleQueue_env_3 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 7 0) := by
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
  refine Aux.M5PartA.ifBool (Eval_NUM_LESS_EQ _ _ _ m n (readVar hs ?_) (readVar hp ?_)) ?_ ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  · intro he
    rw [if_pos he]
    refine Eval_Arrow _ _ exec2 _ _ _ (QUEUE n f z m r) (readVar (hoodTwice a) ?_)
      (con5 (readVar hp ?_) (readVar hq ?_) (readVar hu ?_) (readVar hs ?_) (readVar ht ?_)
        h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · intro he
    rw [if_neg he]
    refine Eval_Let (HOODMELVILLEQUEUE_STATUS_TYPE a) (HOODMELVILLEQUEUE_QUEUE_TYPE a)
      (fun g => exec2 (QUEUE (n+m) f g 0 [])) _ _ _ _ (Reversing 0 f [] r [])
      ⟨con5 (Eval_Val_NUM _ 0) (readVar hq ?_) (nilList a ?_) (readVar ht ?_) (nilList a ?_)
        (t := TypeStamp (mlit "Reversing") 6 1) ?_ (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩), ?_⟩
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro w hw
    refine Eval_Arrow _ _ exec2 _ _ _ (QUEUE (n+m) f (Reversing 0 f [] r []) 0 [])
      (readVar (hoodTwice a) ?_)
      (con5 (Eval_NUM_ADD _ _ _ n m (readVar hp ?_) (readVar hs ?_)) (readVar hq ?_)
        (readVar hw ?_) (Eval_Val_NUM _ 0) (nilList a ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace HoodMelvilleQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: PRECONDITION (tail_side v) ⊢
  (Eq (HOODMELVILLEQUEUE_QUEUE_TYPE a) v ⟶ HOODMELVILLEQUEUE_QUEUE_TYPE a) tail tail_v -/
theorem tail_v_thm {α : Type} (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (tail_side v0) →
    Arrow (ml_translator.Eq (HOODMELVILLEQUEUE_QUEUE_TYPE a) v0) (HOODMELVILLEQUEUE_QUEUE_TYPE a)
      tail tail_v := by
  rintro ⟨⟨r,m,z,f,x,n,rfl⟩,side⟩
  obtain ⟨hle,hz⟩ := (side _ _ _ _ _ rfl x f).2 rfl
  apply closure
  rintro _ v ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env HoodMelvilleQueue_env_8 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 7 0) := by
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
  obtain ⟨b,d,rfl,hb,hd⟩ := hq
  rw [tail]
  refine consCase (x := b) (xs := d) ?_ ?_ (by apply litNe; decide) ?_
    (Eval_Arrow _ _ check _ _ _ (QUEUE (n-1) f (invalidate z) m r) (readVar (hoodCheck a) ?_)
      (con5 (Eval_NUM_SUB _ _ _ 1 n (readVar hp ?_) (Eval_Val_NUM _ 1) hle) (readVar hd ?_)
        (Eval_Arrow _ _ invalidate _ _ _ z (readVar (hoodInvalidate a z hz) ?_)
          (Eval_Eq _ _ _ z (readVar hu ?_))) (readVar hs ?_) (readVar ht ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩)))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (HOODMELVILLEQUEUE_QUEUE_TYPE a ⟶ a ⟶ HOODMELVILLEQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (HOODMELVILLEQUEUE_QUEUE_TYPE a) (Arrow a (HOODMELVILLEQUEUE_QUEUE_TYPE a))
      snoc snoc_1_v := by
  apply closure
  rintro ⟨n,f,z,m,r⟩ v hw
  apply Eval_Fun
  intro b x hb
  have h0 : nsLookup (merge_env HoodMelvilleQueue_env_6 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 7 0) := by
    repeat (first | apply hit | apply skip; · apply litNe; decide)
  obtain ⟨p,q,u,s,t,rfl,hp,hq,hu,hs,ht⟩ := hw
  refine nested (w := Conv (some (TypeStamp (mlit "Queue") 7 0)) [p,q,u,s,t]) (readVar rfl (by repeat (first | apply hit | apply skip; · apply litNe; decide))) ?_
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
  refine Eval_Arrow _ _ check _ _ _ (QUEUE n f z (m+1) (x::r)) (readVar (hoodCheck a) ?_)
    (con5 (readVar hp ?_) (readVar hq ?_) (readVar hu ?_)
      (Eval_NUM_ADD _ _ _ m 1 (readVar hs ?_) (Eval_Val_NUM _ 1))
      (consList (readVar hb ?_) (readVar ht ?_) ?_) h0 (by exact fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨_,_,_,_,_,rfl,h1,h2,h3,h4,h5⟩))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (NUM ⟶ a ⟶ b ⟶ c ⟶ d ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm {α β γ δ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (d : δ → v → Prop) :
    Arrow NUM (Arrow a (Arrow b (Arrow c (Arrow d BOOL)))) is_empty is_empty_v := by
  apply Aux.M7PartB.closure
  intro n u hn
  apply Eval_Fun
  intro w x hx
  apply Eval_Fun
  intro y z hz
  apply Eval_Fun
  intro l m hm
  apply Eval_Fun
  intro j k hk
  refine Eval_NUM_EQ _ _ _ n 0 (Aux.M7PartB.readVar hn ?_) (Eval_Val_NUM _ 0)
  repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (invalidate_side v12) ⊢
  (Eq (HOODMELVILLEQUEUE_STATUS_TYPE a) v12 ⟶ HOODMELVILLEQUEUE_STATUS_TYPE a) invalidate invalidate_v -/
theorem invalidate_v_thm {α : Type} (a : α → v → Prop) (v12 : status α) :
    PRECONDITION (invalidate_side v12) →
    Arrow (ml_translator.Eq (HOODMELVILLEQUEUE_STATUS_TYPE a) v12) (HOODMELVILLEQUEUE_STATUS_TYPE a)
      invalidate invalidate_v := by
  exact hoodInvalidate a v12

/- HOL4: PRECONDITION (head_side v) ⊢
  (Eq (HOODMELVILLEQUEUE_QUEUE_TYPE a) v ⟶ a) head head_v -/
theorem head_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (head_side v0) →
    Arrow (ml_translator.Eq (HOODMELVILLEQUEUE_QUEUE_TYPE a) v0) a head head_v := by
  rintro ⟨⟨_,_,_,_,_,_,rfl⟩,_⟩
  apply Aux.M7PartB.closure
  rintro _ w ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env HoodMelvilleQueue_env_7 init_env).c (Short (mlit "Queue")) =
      some (5, TypeStamp (mlit "Queue") 7 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  obtain ⟨p,q,r,s,t,rfl,_,hl,_⟩ := hw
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

/- HOL4: (HOODMELVILLEQUEUE_STATUS_TYPE a ⟶ HOODMELVILLEQUEUE_STATUS_TYPE a) exec exec_v -/
theorem exec_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (HOODMELVILLEQUEUE_STATUS_TYPE a) (HOODMELVILLEQUEUE_STATUS_TYPE a) exec exec_v := by
  exact hoodStep a

/- HOL4: (HOODMELVILLEQUEUE_QUEUE_TYPE a ⟶ HOODMELVILLEQUEUE_QUEUE_TYPE a) exec2 exec2_v -/
theorem exec2_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (HOODMELVILLEQUEUE_QUEUE_TYPE a) (HOODMELVILLEQUEUE_QUEUE_TYPE a) exec2 exec2_v := by
  exact hoodTwice a

/- HOL4: HOODMELVILLEQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm {α : Type} (a : α → v → Prop) :
    HOODMELVILLEQUEUE_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/- HOL4: (HOODMELVILLEQUEUE_QUEUE_TYPE a ⟶ HOODMELVILLEQUEUE_QUEUE_TYPE a) check check_v -/
theorem check_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (HOODMELVILLEQUEUE_QUEUE_TYPE a) (HOODMELVILLEQUEUE_QUEUE_TYPE a) check check_v := by
  exact hoodCheck a

end HoodMelvilleQueue

