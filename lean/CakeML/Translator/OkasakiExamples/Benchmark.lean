-- Translation of CakeML `translator/okasaki-examples/benchmarkScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Prelude.BagExtra
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace benchmark
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  times = Once 'a | Twice times times -/
inductive times (α : Type) where
  | Once : α → times α
  | Twice : (times α) → (times α) → times α
instance {α : Type} [Nonempty α] : Nonempty (times α) := ⟨.Once Classical.ofNonempty⟩
export times (Once Twice)
/- HOL4: (∀a0 f f0. times_CASE (Once a0) f f0 = f a0) ∧ ∀a0 a1 f f0. times_CASE (Twice a0 a1) f f0 = f0 a0 a1 -/
def times_CASE {α ρ : Type} : times α → (α → ρ) → ((times α) → (times α) → ρ) → ρ
  | .Once a0, f, f0 => f a0
  | .Twice a0 a1, f, f0 => f0 a0 a1
/- HOL4: (∀f0 a0. times_size f0 (Once a0) = 1 + f0 a0) ∧
  ∀f0 a0 a1. times_size f0 (Twice a0 a1) = 1 + times_size f0 a0 + times_size f0 a1 -/
def times_size  {α : Type} (f0 : α → Nat) : times α → Nat
  | .Once a0 => 1 + (f0 a0)
  | .Twice a0 a1 => (1 + (times_size f0 a0)) + (times_size f0 a1)
/- HOL4: timesMAP f (Once a0) = Once (f a0) ∧ timesMAP f (Twice a0 a1) = Twice (timesMAP f a0) (timesMAP f a1) -/
def timesMAP {α β : Type} (f : α → β) : times α → times β
  | .Once a0 => Once (f a0)
  | .Twice a0 a1 => Twice (timesMAP f a0) (timesMAP f a1)
/- HOL4: timesSET (Once a0) = {a0} ∧ timesSET (Twice a0 a1) = timesSET a0 ∪ timesSET a1 -/
def timesSET {α : Type} : times α → set α
  | .Once a0 => INSERT a0 EMPTY
  | .Twice a0 a1 => UNION (timesSET a0) (timesSET a1)
/- HOL4: timesREL = (λR x y. ∃z. (∀p. p ∈ timesSET z ⇒ R (FST p) (SND p)) ∧ timesMAP FST z = x ∧ timesMAP SND z = y) -/
def timesREL {α β : Type} (R : α → β → Prop) (x : times α) (y : times β) : Prop :=
  ∃ z : times (α × β), (∀ p, p ∈ timesSET z → R p.1 p.2) ∧ timesMAP Prod.fst z = x ∧ timesMAP Prod.snd z = y
def Aux.times_from {α : Type} : (α) ⊕ ((times α) × (times α)) → times α
  | .inl x0 => .Once x0
  | .inr ((x0, x1)) => .Twice x0 x1
def Aux.times_layerSET {α : Type} : (α) ⊕ ((times α) × (times α)) → set α
  | .inl x0 => (INSERT x0 EMPTY)
  | .inr ((x0, x1)) => (UNION (timesSET x0) (timesSET x1))
/- HOL4: ∀f af. timesMAP f (times_CONS af) = times_CONS (SUM_MAP f (timesMAP f ## timesMAP f) af) -/
/- HOL4: ∀af.
    timesSET (times_CONS af) =
    S ($UNION ∘ BIMG $= ∘ setL) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setR) af ∪
    BIGUNION
      (IMAGE timesSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setR) af)) -/
structure Aux.timesLayer where
  pack : {α : Type} → (α) ⊕ ((times α) × (times α)) → times α
  natural : ∀ {α β : Type} (f : α → β) (x : (α) ⊕ ((times α) × (times α))),
    timesMAP f (pack x) = pack ((Sum.map f (Prod.map (timesMAP f) (timesMAP f))) x)
  support : ∀ {α : Type} (x : (α) ⊕ ((times α) × (times α))), timesSET (pack x) = Aux.times_layerSET x
def Aux.times_layer : Aux.timesLayer :=
  Classical.choice ⟨⟨Aux.times_from, by
    intro α β f x
    rcases x with x0 | ⟨x0, x1⟩ <;> simp [Aux.times_from, timesMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with x0 | ⟨x0, x1⟩ <;> (funext y; simp [Aux.times_from, timesSET, Aux.times_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. timesMAP f (times_CONS af) = times_CONS (SUM_MAP f (timesMAP f ## timesMAP f) af) -/
def times_CONS {α : Type} : (α) ⊕ ((times α) × (times α)) → times α := Aux.times_layer.pack
/- HOL4: Datatype:
  digit = Zero | One ('a times) | Two ('a times) ('a times) -/
inductive digit (α : Type) where
  | Zero : digit α
  | One : (times α) → digit α
  | Two : (times α) → (times α) → digit α
instance {α : Type} : Nonempty (digit α) := ⟨.Zero⟩
export digit (Zero One Two)
/- HOL4: (∀v f f0. digit_CASE Zero v f f0 = v) ∧ (∀a0 v f f0. digit_CASE (One a0) v f f0 = f a0) ∧
  ∀a0 a1 v f f0. digit_CASE (Two a0 a1) v f f0 = f0 a0 a1 -/
def digit_CASE {α ρ : Type} : digit α → (ρ) → ((times α) → ρ) → ((times α) → (times α) → ρ) → ρ
  | .Zero, v, f, f0 => v
  | .One a0, v, f, f0 => f a0
  | .Two a0 a1, v, f, f0 => f0 a0 a1
/- HOL4: (∀f0. digit_size f0 Zero = 0) ∧ (∀f0 a0. digit_size f0 (One a0) = 1 + times_size f0 a0) ∧
  ∀f0 a0 a1. digit_size f0 (Two a0 a1) = 1 + times_size f0 a0 + times_size f0 a1 -/
def digit_size  {α : Type} (f0 : α → Nat) : digit α → Nat
  | .Zero => 0
  | .One a0 => 1 + (times_size f0 a0)
  | .Two a0 a1 => (1 + (times_size f0 a0)) + (times_size f0 a1)
/- HOL4: digitMAP f Zero = Zero ∧ digitMAP f (One a0) = One (timesMAP f a0) ∧
  digitMAP f (Two a0 a1) = Two (timesMAP f a0) (timesMAP f a1) -/
def digitMAP {α β : Type} (f : α → β) : digit α → digit β
  | .Zero => Zero
  | .One a0 => One (timesMAP f a0)
  | .Two a0 a1 => Two (timesMAP f a0) (timesMAP f a1)
/- HOL4: digitSET Zero = ∅ ∧ digitSET (One a0) = timesSET a0 ∧ digitSET (Two a0 a1) = timesSET a0 ∪ timesSET a1 -/
def digitSET {α : Type} : digit α → set α
  | .Zero => EMPTY
  | .One a0 => timesSET a0
  | .Two a0 a1 => UNION (timesSET a0) (timesSET a1)
/- HOL4: digitREL = (λR x y. ∃z. (∀p. p ∈ digitSET z ⇒ R (FST p) (SND p)) ∧ digitMAP FST z = x ∧ digitMAP SND z = y) -/
def digitREL {α β : Type} (R : α → β → Prop) (x : digit α) (y : digit β) : Prop :=
  ∃ z : digit (α × β), (∀ p, p ∈ digitSET z → R p.1 p.2) ∧ digitMAP Prod.fst z = x ∧ digitMAP Prod.snd z = y
def Aux.digit_from {α : Type} : Unit ⊕ ((times α)) ⊕ ((times α) × (times α)) → digit α
  | .inl () => .Zero 
  | .inr (.inl x0) => .One x0
  | .inr (.inr ((x0, x1))) => .Two x0 x1
def Aux.digit_to {α : Type} : digit α → Unit ⊕ ((times α)) ⊕ ((times α) × (times α))
  | .Zero  => .inl ()
  | .One x0 => .inr (.inl x0)
  | .Two x0 x1 => .inr (.inr ((x0, x1)))
def Aux.digit_layerSET {α : Type} : Unit ⊕ ((times α)) ⊕ ((times α) × (times α)) → set α
  | .inl () => EMPTY
  | .inr (.inl x0) => (timesSET x0)
  | .inr (.inr ((x0, x1))) => (UNION (timesSET x0) (timesSET x1))
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
/- HOL4: ∀f. digitMAP f = digit_ABS ∘ SUM_MAP I (SUM_MAP (timesMAP f) (timesMAP f ## timesMAP f)) ∘ digit_REP -/
/- HOL4: digitSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (BIMG $= ∘ timesSET) ∘ setL)
          (BIMG (S ($UNION ∘ BIMG (BIMG $= ∘ timesSET) ∘ setFST) (BIMG (BIMG $= ∘ timesSET) ∘ setSND)) ∘ setR)) ∘ setR) ∘
  digit_REP -/
structure Aux.digitFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (Unit ⊕ ((times α)) ⊕ ((times α) × (times α))) (digit α)
  natural : ∀ {α β : Type} (f : α → β) (x : digit α),
    digitMAP f x = (bij β).abs ((Sum.map _root_.id (Sum.map (timesMAP f) (Prod.map (timesMAP f) (timesMAP f)))) ((bij α).rep x))
  support : ∀ {α : Type} (x : digit α), digitSET x = Aux.digit_layerSET ((bij α).rep x)
def Aux.digit_family : Aux.digitFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.digit_from, Aux.digit_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by
    intro α x
    cases x <;> first
      | rfl
      | (funext y; simp [Aux.digit_to, digitSET, Aux.digit_layerSET, UNION, INSERT, EMPTY, or_assoc])⟩⟩
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
def digit_ABS {α : Type} : Unit ⊕ ((times α)) ⊕ ((times α) × (times α)) → digit α := (Aux.digit_family.bij α).abs
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
def digit_REP {α : Type} : digit α → Unit ⊕ ((times α)) ⊕ ((times α) × (times α)) := (Aux.digit_family.bij α).rep
/- HOL4: digit_CONS = digit_ABS -/
def digit_CONS {α : Type} : Unit ⊕ ((times α)) ⊕ ((times α) × (times α)) → digit α := digit_ABS
/- HOL4: Datatype:
  queue = Shallow ('a digit)
        | Deep ('a digit) queue ('a digit) -/
inductive queue (α : Type) where
  | Shallow : (digit α) → queue α
  | Deep : (digit α) → (queue α) → (digit α) → queue α
instance {α : Type} : Nonempty (queue α) := ⟨.Shallow Classical.ofNonempty⟩
export queue (Shallow Deep)
/- HOL4: (∀a0 f f0. queue_CASE (Shallow a0) f f0 = f a0) ∧ ∀a0 a1 a2 f f0. queue_CASE (Deep a0 a1 a2) f f0 = f0 a0 a1 a2 -/
def queue_CASE {α ρ : Type} : queue α → ((digit α) → ρ) → ((digit α) → (queue α) → (digit α) → ρ) → ρ
  | .Shallow a0, f, f0 => f a0
  | .Deep a0 a1 a2, f, f0 => f0 a0 a1 a2
/- HOL4: (∀f0 a0. queue_size f0 (Shallow a0) = 1 + digit_size f0 a0) ∧
  ∀f0 a0 a1 a2. queue_size f0 (Deep a0 a1 a2) = 1 + digit_size f0 a0 + queue_size f0 a1 + digit_size f0 a2 -/
def queue_size  {α : Type} (f0 : α → Nat) : queue α → Nat
  | .Shallow a0 => 1 + (digit_size f0 a0)
  | .Deep a0 a1 a2 => ((1 + (digit_size f0 a0)) + (queue_size f0 a1)) + (digit_size f0 a2)
/- HOL4: queueMAP f (Shallow a0) = Shallow (digitMAP f a0) ∧
  queueMAP f (Deep a0 a1 a2) = Deep (digitMAP f a0) (queueMAP f a1) (digitMAP f a2) -/
def queueMAP {α β : Type} (f : α → β) : queue α → queue β
  | .Shallow a0 => Shallow (digitMAP f a0)
  | .Deep a0 a1 a2 => Deep (digitMAP f a0) (queueMAP f a1) (digitMAP f a2)
/- HOL4: queueSET (Shallow a0) = digitSET a0 ∧ queueSET (Deep a0 a1 a2) = digitSET a0 ∪ digitSET a2 ∪ queueSET a1 -/
def queueSET {α : Type} : queue α → set α
  | .Shallow a0 => digitSET a0
  | .Deep a0 a1 a2 => UNION (UNION (digitSET a0) (digitSET a2)) (queueSET a1)
/- HOL4: queueREL = (λR x y. ∃z. (∀p. p ∈ queueSET z ⇒ R (FST p) (SND p)) ∧ queueMAP FST z = x ∧ queueMAP SND z = y) -/
def queueREL {α β : Type} (R : α → β → Prop) (x : queue α) (y : queue β) : Prop :=
  ∃ z : queue (α × β), (∀ p, p ∈ queueSET z → R p.1 p.2) ∧ queueMAP Prod.fst z = x ∧ queueMAP Prod.snd z = y
def Aux.queue_from {α : Type} : ((digit α)) ⊕ ((digit α) × (queue α) × (digit α)) → queue α
  | .inl x0 => .Shallow x0
  | .inr ((x0, x1, x2)) => .Deep x0 x1 x2
def Aux.queue_layerSET {α : Type} : ((digit α)) ⊕ ((digit α) × (queue α) × (digit α)) → set α
  | .inl x0 => (digitSET x0)
  | .inr ((x0, x1, x2)) => (UNION (UNION (digitSET x0) (queueSET x1)) (digitSET x2))
/- HOL4: ∀f af. queueMAP f (queue_CONS af) = queue_CONS (SUM_MAP (digitMAP f) (digitMAP f ## queueMAP f ## digitMAP f) af) -/
/- HOL4: ∀af.
    queueSET (queue_CONS af) =
    S ($UNION ∘ BIMG (BIMG $= ∘ digitSET) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (BIMG $= ∘ digitSET) ∘ setFST)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ digitSET) ∘ setSND)) ∘ setSND)) ∘ setR) af ∪
    BIGUNION
      (IMAGE queueSET
         (S ($UNION ∘ BIMG (BIMG (K ∅) ∘ digitSET) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (BIMG (K ∅) ∘ digitSET) ∘ setFST)
                  (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (BIMG (K ∅) ∘ digitSET) ∘ setSND)) ∘ setSND)) ∘ setR) af)) -/
structure Aux.queueLayer where
  pack : {α : Type} → ((digit α)) ⊕ ((digit α) × (queue α) × (digit α)) → queue α
  natural : ∀ {α β : Type} (f : α → β) (x : ((digit α)) ⊕ ((digit α) × (queue α) × (digit α))),
    queueMAP f (pack x) = pack ((Sum.map (digitMAP f) (Prod.map (digitMAP f) (Prod.map (queueMAP f) (digitMAP f)))) x)
  support : ∀ {α : Type} (x : ((digit α)) ⊕ ((digit α) × (queue α) × (digit α))), queueSET (pack x) = Aux.queue_layerSET x
def Aux.queue_layer : Aux.queueLayer :=
  Classical.choice ⟨⟨Aux.queue_from, by
    intro α β f x
    rcases x with x0 | ⟨x0, x1, x2⟩ <;> simp [Aux.queue_from, queueMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with x0 | ⟨x0, x1, x2⟩ <;> (funext y; simp [Aux.queue_from, queueSET, Aux.queue_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. queueMAP f (queue_CONS af) = queue_CONS (SUM_MAP (digitMAP f) (digitMAP f ## queueMAP f ## digitMAP f) af) -/
def queue_CONS {α : Type} : ((digit α)) ⊕ ((digit α) × (queue α) × (digit α)) → queue α := Aux.queue_layer.pack

/- HOL4: empty = Shallow Zero -/
def empty : queue α :=
  Shallow Zero
/- HOL4: (is_empty (Shallow Zero) ⇔ T) ∧ (is_empty (Shallow (One v8)) ⇔ F) ∧ (is_empty (Shallow (Two v9 v10)) ⇔ F) ∧
  (is_empty (Deep v1 v2 v3) ⇔ F) -/
def is_empty : queue α → Prop
  | .Shallow .Zero => True
  | .Shallow (.One v8) => False
  | .Shallow (.Two v9 v10) => False
  | .Deep v1 v2 v3 => False
private structure snoc_outside (α : Type) where
  fn : queue α → times α → queue α
/-- values of `snoc` at the arguments for which HOL4 saves no equation -/
private def snoc_out {α : Type} : snoc_outside α := Classical.choice ⟨⟨fun _ _ => empty⟩⟩
/- HOL4: (∀y. snoc (Shallow Zero) y = Shallow (One y)) ∧ (∀y x. snoc (Shallow (One x)) y = Deep (Two x y) empty Zero) ∧
  (∀y m f. snoc (Deep f m Zero) y = Deep f m (One y)) ∧
  ∀y x m f. snoc (Deep f m (One x)) y = Deep f (snoc m (Twice x y)) Zero -/
def snoc : queue α → times α → queue α
  | .Shallow .Zero, y => Shallow (One y)
  | .Shallow (.One x), y => Deep (Two x y) empty Zero
  | .Deep f m .Zero, y => Deep f m (One y)
  | .Deep f m (.One x), y => Deep f (snoc m (Twice x y)) Zero
  | q, y => snoc_out.fn q y
/- HOL4: head =
  WFREC (@R. WF R)
    (λhead a.
       case a of
         Shallow Zero => ARB
       | Shallow (One x) => I x
       | Shallow (Two v5 v6) => ARB
       | Deep Zero m r => ARB
       | Deep (One x') m r => I x'
       | Deep (Two x'' y) m r => I x'') -/
/- HOL4: head (Shallow (One x)) = x ∧ head (Deep (One x) m r) = x ∧ head (Deep (Two x y) m r) = x -/
def head [Nonempty α] : queue α → times α
  | .Shallow (.One x) => x
  | .Deep (.One x) m r => x
  | .Deep (.Two x y) m r => x
  | _ => ARB
/- HOL4: tail =
  WFREC (@R. WF R ∧ ∀r x q y z. ¬is_empty q ∧ head q = Twice y z ⇒ R q (Deep (One x) q r))
    (λtail a.
       case a of
         Shallow Zero => ARB
       | Shallow (One x) => I empty
       | Shallow (Two v6 v7) => ARB
       | Deep Zero m r => ARB
       | Deep (One x'') m r =>
         I (if is_empty m then Shallow r else (case head m of Once v => ARB | Twice y z => Deep (Two y z) (tail m) r))
       | Deep (Two x' y) m r => I (Deep (One y) m r)) -/
/- HOL4: (∀x. tail (Shallow (One x)) = empty) ∧ (∀y x r m. tail (Deep (Two x y) m r) = Deep (One y) m r) ∧
  ∀x r q.
    tail (Deep (One x) q r) =
    if is_empty q then Shallow r else case head q of Once v => ARB | Twice y z => Deep (Two y z) (tail q) r -/
def tail [Nonempty α] : queue α → queue α
  | .Shallow (.One x) => empty
  | .Deep (.Two x y) m r => Deep (One y) m r
  | .Deep (.One x) q r => if is_empty q then Shallow r else match head q with | .Once v => ARB | .Twice y z => Deep (Two y z) (tail q) r 
  | _ => ARB
/- HOL4: (∀q. use_queue 0 q = q) ∧ ∀n q. use_queue (SUC n) q = use_queue n (tail (snoc (snoc q (Once n)) (Once n))) -/
def use_queue : Nat → queue Nat → queue Nat
  | 0, q => q
  | n + 1, q => use_queue n (tail (snoc (snoc q (Once n)) (Once n)))
/- HOL4: run_queue = head (use_queue 1000 empty) -/
def run_queue : times Nat :=
  head (use_queue 1000 empty)

/- HOL4: Datatype:
  heap = Empty | Tree heap 'a heap -/
inductive heap (α : Type) where
  | Empty : heap α
  | Tree : (heap α) → α → (heap α) → heap α
instance {α : Type} : Nonempty (heap α) := ⟨.Empty⟩
export heap (Empty Tree)
/- HOL4: (∀v f. heap_CASE Empty v f = v) ∧ ∀a0 a1 a2 v f. heap_CASE (Tree a0 a1 a2) v f = f a0 a1 a2 -/
def heap_CASE {α ρ : Type} : heap α → (ρ) → ((heap α) → α → (heap α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2, v, f => f a0 a1 a2
/- HOL4: (∀f0. heap_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2. heap_size f0 (Tree a0 a1 a2) = 1 + heap_size f0 a0 + f0 a1 + heap_size f0 a2 -/
def heap_size  {α : Type} (f0 : α → Nat) : heap α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 => ((1 + (heap_size f0 a0)) + (f0 a1)) + (heap_size f0 a2)
/- HOL4: heapMAP f Empty = Empty ∧ heapMAP f (Tree a0 a1 a2) = Tree (heapMAP f a0) (f a1) (heapMAP f a2) -/
def heapMAP {α β : Type} (f : α → β) : heap α → heap β
  | .Empty => Empty
  | .Tree a0 a1 a2 => Tree (heapMAP f a0) (f a1) (heapMAP f a2)
/- HOL4: heapSET Empty = ∅ ∧ heapSET (Tree a0 a1 a2) = a1 INSERT heapSET a0 ∪ heapSET a2 -/
def heapSET {α : Type} : heap α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 => INSERT a1 (UNION (heapSET a0) (heapSET a2))
/- HOL4: heapREL = (λR x y. ∃z. (∀p. p ∈ heapSET z ⇒ R (FST p) (SND p)) ∧ heapMAP FST z = x ∧ heapMAP SND z = y) -/
def heapREL {α β : Type} (R : α → β → Prop) (x : heap α) (y : heap β) : Prop :=
  ∃ z : heap (α × β), (∀ p, p ∈ heapSET z → R p.1 p.2) ∧ heapMAP Prod.fst z = x ∧ heapMAP Prod.snd z = y
def Aux.heap_from {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → heap α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2)) => .Tree x0 x1 x2
def Aux.heap_layerSET {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2)) => (UNION (UNION (heapSET x0) (INSERT x1 EMPTY)) (heapSET x2))
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (heapMAP f ## f ## heapMAP f) af) -/
/- HOL4: ∀af.
    heapSET (heap_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
       setR) af ∪
    BIGUNION
      (IMAGE heapSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
             setR) af)) -/
structure Aux.heapLayer where
  pack : {α : Type} → Unit ⊕ ((heap α) × α × (heap α)) → heap α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((heap α) × α × (heap α))),
    heapMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map (heapMAP f) (Prod.map f (heapMAP f)))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((heap α) × α × (heap α))), heapSET (pack x) = Aux.heap_layerSET x
def Aux.heap_layer : Aux.heapLayer :=
  Classical.choice ⟨⟨Aux.heap_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> simp [Aux.heap_from, heapMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> (funext y; simp [Aux.heap_from, heapSET, Aux.heap_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (heapMAP f ## f ## heapMAP f) af) -/
def heap_CONS {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → heap α := Aux.heap_layer.pack

/- HOL4: heap_to_bag Empty = {||} ∧ ∀h1 x h2. heap_to_bag (Tree h1 x h2) = BAG_INSERT x (heap_to_bag h1 ⊎ heap_to_bag h2) -/
def heap_to_bag : heap α → bag α
  | .Empty => EMPTY_BAG
  | .Tree h1 x h2 => BAG_INSERT x (BAG_UNION (heap_to_bag h1) (heap_to_bag h2))
/- HOL4: (∀get_key leq. is_heap_ordered get_key leq Empty ⇔ T) ∧
  ∀get_key leq h1 x h2.
    is_heap_ordered get_key leq (Tree h1 x h2) ⇔
    is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 ∧
    BAG_EVERY (λy. leq (get_key y) (get_key x)) (heap_to_bag h1) ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h2) -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : heap α → Prop
  | .Empty => True
  | .Tree h1 x h2 => (is_heap_ordered get_key leq h1) ∧ ((is_heap_ordered get_key leq h2) ∧ ((BAG_EVERY (fun y => leq (get_key y) (get_key x)) (heap_to_bag h1)) ∧ (BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h2))))
/- HOL4: empty' = Empty -/
def empty' : heap α :=
  Empty
/- HOL4: (is_empty' Empty ⇔ T) ∧ (is_empty' (Tree v v1 v2) ⇔ F) -/
def is_empty' : heap α → Prop
  | .Empty => True
  | .Tree v v1 v2 => False
/- HOL4: (∀pivot leq get_key. partition get_key leq pivot Empty = (Empty,Empty)) ∧
  ∀x pivot leq get_key b a.
    partition get_key leq pivot (Tree a x b) =
    if leq (get_key x) (get_key pivot) then
      case b of
        Empty => (Tree a x b,Empty)
      | Tree b1 y b2 =>
        if leq (get_key y) (get_key pivot) then
          (let (small,big) = partition get_key leq pivot b2 in (Tree (Tree a x b1) y small,big))
        else (let (small,big) = partition get_key leq pivot b1 in (Tree a x small,Tree big y b2))
    else
      case a of
        Empty => (Empty,Tree a x b)
      | Tree a1 y a2 =>
        if leq (get_key y) (get_key pivot) then
          (let (small,big) = partition get_key leq pivot a2 in (Tree a1 y small,Tree big x b))
        else (let (small,big) = partition get_key leq pivot a1 in (small,Tree big y (Tree a2 x b))) -/
def partition (get_key : α → β) (leq : β → β → Prop) (pivot : α) : heap α → heap α × heap α
  | .Empty => (Empty, Empty)
  | .Tree a x b => if leq (get_key x) (get_key pivot) then match b with | .Empty => (Tree a x b, Empty) | .Tree b1 y b2 => (if leq (get_key y) (get_key pivot) then let (small, big) := partition get_key leq pivot b2; (Tree (Tree a x b1) y small, big) else let (small, big) := partition get_key leq pivot b1; (Tree a x small, Tree big y b2))  else match a with | .Empty => (Empty, Tree a x b) | .Tree a1 y a2 => (if leq (get_key y) (get_key pivot) then let (small, big) := partition get_key leq pivot a2; (Tree a1 y small, Tree big x b) else let (small, big) := partition get_key leq pivot a1; (small, Tree big y (Tree a2 x b))) 
termination_by h => sizeOf h
/- HOL4: ∀get_key leq x t. insert get_key leq x t = (let (a,b) = partition get_key leq x t in Tree a x b) -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (t : heap α) : heap α :=
  let (a, b) := partition get_key leq x t; Tree a x b

/-- `partition` keeps the number of nodes; needed for the termination of `merge` -/
theorem Aux.partition_size (get_key : α → β) (leq : β → β → Prop) (pivot : α) (h : heap α) :
    heap_size (fun _ => 0) (partition get_key leq pivot h).1 + heap_size (fun _ => 0) (partition get_key leq pivot h).2
      = heap_size (fun _ => 0) h := by
  fun_induction partition get_key leq pivot h <;> simp_all [heap_size] <;> omega
/- HOL4: (∀leq h2 get_key. merge get_key leq Empty h2 = h2) ∧
  ∀x leq h2 get_key b a.
    merge get_key leq (Tree a x b) h2 =
    (let (ta,tb) = partition get_key leq x h2 in Tree (merge get_key leq ta a) x (merge get_key leq tb b)) -/
def merge (get_key : α → β) (leq : β → β → Prop) : heap α → heap α → heap α
  | .Empty, h2 => h2
  | .Tree a x b, h2 =>
    match _h : partition get_key leq x h2 with
    | (ta, tb) => Tree (merge get_key leq ta a) x (merge get_key leq tb b)
termination_by h1 h2 => heap_size (fun _ => 0) h1 + heap_size (fun _ => 0) h2
decreasing_by
  all_goals
    have hp := Aux.partition_size get_key leq x h2
    rw [_h] at hp
    simp only [heap_size] at hp ⊢
    omega

/- HOL4: find_min =
  WFREC (@R. WF R ∧ ∀b x v5 v4 v3. R (Tree v3 v4 v5) (Tree (Tree v3 v4 v5) x b))
    (λfind_min a'.
       case a' of Empty => ARB | Tree Empty x b => I x | Tree (Tree v6 v7 v8) x b => I (find_min (Tree v6 v7 v8))) -/
/- HOL4: (∀x b. find_min (Tree Empty x b) = x) ∧ ∀x v5 v4 v3 b. find_min (Tree (Tree v3 v4 v5) x b) = find_min (Tree v3 v4 v5) -/
def find_min [Nonempty α] : heap α → α
  | .Tree .Empty x b => x
  | .Tree (.Tree v3 v4 v5) x b => find_min (Tree v3 v4 v5)
  | .Empty => ARB
/- HOL4: delete_min =
  WFREC (@R. WF R ∧ ∀c y b x v8 v7 v6. R (Tree v6 v7 v8) (Tree (Tree (Tree v6 v7 v8) x b) y c))
    (λdelete_min a'.
       case a' of
         Empty => ARB
       | Tree Empty x b => I b
       | Tree (Tree Empty x' b') x b => I (Tree b' x b)
       | Tree (Tree (Tree v9 v10 v11) x' b') x b => I (Tree (delete_min (Tree v9 v10 v11)) x' (Tree b' x b))) -/
/- HOL4: (∀x b. delete_min (Tree Empty x b) = b) ∧ (∀y x c b. delete_min (Tree (Tree Empty x b) y c) = Tree b y c) ∧
  ∀y x v8 v7 v6 c b. delete_min (Tree (Tree (Tree v6 v7 v8) x b) y c) = Tree (delete_min (Tree v6 v7 v8)) x (Tree b y c) -/
def delete_min : heap α → heap α
  | .Tree .Empty x b => b
  | .Tree (.Tree .Empty x b) y c => Tree b y c
  | .Tree (.Tree (.Tree v6 v7 v8) x b) y c => Tree (delete_min (Tree v6 v7 v8)) x (Tree b y c)
  | .Empty => ARB
/- HOL4: (∀h. use_heap 0 h = h) ∧
  ∀n h.
    use_heap (SUC n) h =
    use_heap n (insert (λx. x) (λx y. x < y) n (delete_min (insert (λx. x) (λx y. x < y) (n + 400000) h))) -/
def use_heap : Nat → heap Nat → heap Nat
  | 0, h => h
  | n + 1, h => use_heap n (insert (fun x => x) (fun x y => x < y) n (delete_min (insert (fun x => x) (fun x y => x < y) (n + 400000) h)))
/- HOL4: run_heap = find_min (use_heap 1000 empty') -/
def run_heap : Nat :=
  find_min (use_heap 1000 empty')

/- HOL4: ∀a0 a1.
    snoc_1_side a0 a1 ⇔
    (a0 = Shallow Zero ∨ (∃x. a0 = Shallow (One x)) ∨ (∃x2_m_ x1_f_. a0 = Deep x1_f_ x2_m_ Zero) ∨
     ∃x' x4_m_ x3_f_. a0 = Deep x3_f_ x4_m_ (One x')) ∧
    ∀x13_v4_ x12_v10_ x11_v9_ x10_v8_.
      (a0 = Shallow x13_v4_ ⇒ ∀x6_v3_ x5_v2_. x13_v4_ = Two x6_v3_ x5_v2_ ⇒ F) ∧
      (a0 = Deep x12_v10_ x11_v9_ x10_v8_ ⇒
       ∀x9_v5_ x8_v7_ x7_v6_.
         (x10_v8_ = One x9_v5_ ⇒ T ∧ snoc_1_side x11_v9_ (Twice x9_v5_ a1)) ∧ (x10_v8_ = Two x8_v7_ x7_v6_ ⇒ F)) -/
def snoc_1_side : queue α → times α → Prop
  | .Shallow .Zero, _ => True
  | .Shallow (.One _), _ => True
  | .Shallow (.Two _ _), _ => False
  | .Deep _ _ .Zero, _ => True
  | .Deep _ m (.One x), y => True ∧ snoc_1_side m (Twice x y)
  | .Deep _ _ (.Two _ _), _ => False
/- HOL4: ∀v. head_side v ⇔
      ((∃x. v = Shallow (One x)) ∨ (∃r m x'. v = Deep (One x') m r) ∨ ∃r m y x''. v = Deep (Two x'' y) m r) ∧
      ∀v4 v10 v9 v8. (v = Shallow v4 ⇒ ∀v3 v2. v4 ≠ Zero ∧ v4 ≠ Two v3 v2) ∧ (v = Deep v10 v9 v8 ⇒ v10 ≠ Zero) -/
def head_side (v : queue α) : Prop :=
  ((∃ x, v = (Shallow (One x))) ∨ ((∃ r m x', v = (Deep (One x') m r)) ∨ (∃ r m y x'', v = (Deep (Two x'' y) m r)))) ∧ (∀ v4 v10 v9 v8, ((v = (Shallow v4)) → (∀ v3 v2, (v4 ≠ Zero) ∧ (v4 ≠ (Two v3 v2)))) ∧ ((v = (Deep v10 v9 v8)) → (v10 ≠ Zero)))
/- HOL4: ∀a0.
    tail_side a0 ⇔
    ((∃x. a0 = Shallow (One x)) ∨ (∃x2_r_ x1_m_ x''. a0 = Deep (One x'') x1_m_ x2_r_) ∨
     ∃x5_r_ x4_m_ x3_y_ x'. a0 = Deep (Two x' x3_y_) x4_m_ x5_r_) ∧
    ∀x15_v4_ x14_v13_ x13_v12_ x12_v11_.
      (a0 = Shallow x15_v4_ ⇒ ∀x7_v3_ x6_v2_. (x15_v4_ = Zero ⇒ F) ∧ (x15_v4_ = Two x7_v3_ x6_v2_ ⇒ F)) ∧
      (a0 = Deep x14_v13_ x13_v12_ x12_v11_ ⇒
       ∀x11_v8_.
         (x14_v13_ = Zero ⇒ F) ∧
         (x14_v13_ = One x11_v8_ ⇒
          ¬is_empty x13_v12_ ⇒
          ∀x10_v5_ x9_v7_ x8_v6_.
            head_side x13_v12_ ∧ (head x13_v12_ = Once x10_v5_ ⇒ F) ∧
            (head x13_v12_ = Twice x9_v7_ x8_v6_ ⇒ T ∧ tail_side x13_v12_))) -/
def tail_side [Nonempty α] : queue α → Prop
  | .Shallow .Zero => False
  | .Shallow (.One _) => True
  | .Shallow (.Two _ _) => False
  | .Deep .Zero _ _ => False
  | .Deep (.One _) m _ => ¬ is_empty m → ∀ x10_v5_ x9_v7_ x8_v6_,
      head_side m ∧ (head m = Once x10_v5_ → False) ∧ (head m = Twice x9_v7_ x8_v6_ → True ∧ tail_side m)
  | .Deep (.Two _ _) _ _ => True
/- HOL4: ∀a0 a1.
    use_queue_side a0 a1 ⇔
    ∀x1_n_.
      a0 = SUC x1_n_ ⇒
      ((((T ∧ snoc_1_side (snoc a1 (Once (SUC x1_n_ − 1))) (Once (SUC x1_n_ − 1))) ∧
         snoc_1_side a1 (Once (SUC x1_n_ − 1))) ∧ 1 ≤ SUC x1_n_) ∧
       use_queue_side (SUC x1_n_ − 1) (tail (snoc (snoc a1 (Once (SUC x1_n_ − 1))) (Once (SUC x1_n_ − 1))))) ∧
      tail_side (snoc (snoc a1 (Once (SUC x1_n_ − 1))) (Once (SUC x1_n_ − 1))) -/
def use_queue_side : Nat → queue Nat → Prop
  | 0, _ => True
  | x1_n_ + 1, a1 =>
      ((((True ∧ snoc_1_side (snoc a1 (Once (x1_n_ + 1 - 1))) (Once (x1_n_ + 1 - 1))) ∧
         snoc_1_side a1 (Once (x1_n_ + 1 - 1))) ∧ 1 ≤ x1_n_ + 1) ∧
       use_queue_side x1_n_ (tail (snoc (snoc a1 (Once (x1_n_ + 1 - 1))) (Once (x1_n_ + 1 - 1))))) ∧
      tail_side (snoc (snoc a1 (Once (x1_n_ + 1 - 1))) (Once (x1_n_ + 1 - 1)))
/- HOL4: ∀a0.
    find_min_side a0 ⇔
    ((∃x1_b_ x. a0 = Tree Empty x x1_b_) ∨ ∃x5_b_ x x4_v5_ x3_v4_ x2_v3_. a0 = Tree (Tree x2_v3_ x3_v4_ x4_v5_) x x5_b_) ∧
    ∀x11_v6_ x10_v5_ x9_v4_.
      (a0 = Empty ⇒ F) ∧
      (a0 = Tree x11_v6_ x10_v5_ x9_v4_ ⇒
       ∀x8_v3_ x7_v2_ x6_v1_. x11_v6_ = Tree x8_v3_ x7_v2_ x6_v1_ ⇒ T ∧ find_min_side (Tree x8_v3_ x7_v2_ x6_v1_)) -/
def find_min_side : heap α → Prop
  | .Empty => False
  | .Tree .Empty _ _ => True
  | .Tree (.Tree v3 v4 v5) _ _ => True ∧ find_min_side (.Tree v3 v4 v5)
/- HOL4: ∀a0.
    delete_min_side a0 ⇔
    ((∃x1_b_ x. a0 = Tree Empty x x1_b_) ∨ (∃x3_b_ x x2_b'_ x'. a0 = Tree (Tree Empty x' x2_b'_) x x3_b_) ∨
     ∃x8_b_ x x7_b'_ x' x6_v8_ x5_v7_ x4_v6_. a0 = Tree (Tree (Tree x4_v6_ x5_v7_ x6_v8_) x' x7_b'_) x x8_b_) ∧
    ∀x17_v9_ x16_v8_ x15_v7_.
      (a0 = Empty ⇒ F) ∧
      (a0 = Tree x17_v9_ x16_v8_ x15_v7_ ⇒
       ∀x14_v6_ x13_v5_ x12_v4_.
         x17_v9_ = Tree x14_v6_ x13_v5_ x12_v4_ ⇒
         ∀x11_v3_ x10_v2_ x9_v1_.
           x14_v6_ = Tree x11_v3_ x10_v2_ x9_v1_ ⇒ T ∧ delete_min_side (Tree x11_v3_ x10_v2_ x9_v1_)) -/
def delete_min_side : heap α → Prop
  | .Empty => False
  | .Tree .Empty _ _ => True
  | .Tree (.Tree .Empty _ _) _ _ => True
  | .Tree (.Tree (.Tree v6 v7 v8) _ _) _ _ => True ∧ delete_min_side (.Tree v6 v7 v8)
/- HOL4: ∀a0 a1.
    use_heap_side a0 a1 ⇔
    ∀x8_n_.
      a0 = SUC x8_n_ ⇒
      ((T ∧ 1 ≤ SUC x8_n_) ∧
       use_heap_side (SUC x8_n_ − 1)
         (insert (λx5_v1_. x5_v1_) $< (SUC x8_n_ − 1)
            (delete_min (insert (λx6_v4_. x6_v4_) $< ((SUC x8_n_ − 1) + 400000) a1)))) ∧
      delete_min_side (insert (λx7_v4_. x7_v4_) $< ((SUC x8_n_ − 1) + 400000) a1) -/
def use_heap_side : Nat → heap Nat → Prop
  | 0, _ => True
  | x8_n_ + 1, a1 =>
      ((True ∧ 1 ≤ x8_n_ + 1) ∧
       use_heap_side x8_n_
         (insert (fun x5_v1_ => x5_v1_) (fun x y : Nat => x < y) (x8_n_ + 1 - 1)
            (delete_min (insert (fun x6_v4_ => x6_v4_) (fun x y : Nat => x < y) ((x8_n_ + 1 - 1) + 400000) a1)))) ∧
      delete_min_side (insert (fun x7_v4_ => x7_v4_) (fun x y : Nat => x < y) ((x8_n_ + 1 - 1) + 400000) a1)

/- HOL4: (∀t_'a_v a. BENCHMARK_TIMES_v t_'a_v (Once a) = Conv (SOME (TypeStamp «Once» 6 0)) [t_'a_v a]) ∧
  ∀t_'a_v t t0.
    BENCHMARK_TIMES_v t_'a_v (Twice t t0) =
    Conv (SOME (TypeStamp «Twice» 6 1)) [BENCHMARK_TIMES_v t_'a_v t; BENCHMARK_TIMES_v t_'a_v t0] -/
def BENCHMARK_TIMES_v (t_'a_v : α → v) : times α → v
  | .Once a => Conv (some (TypeStamp (mlit "Once") 6 0)) [t_'a_v a]
  | .Twice t t0 => Conv (some (TypeStamp (mlit "Twice") 6 1)) [BENCHMARK_TIMES_v t_'a_v t, BENCHMARK_TIMES_v t_'a_v t0]
/- HOL4: (∀a x_1_x1_1_ v.
     BENCHMARK_TIMES_TYPE a (Once x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Once» 6 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ v.
    BENCHMARK_TIMES_TYPE a (Twice x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Twice» 6 1)) [v1_1; v1_2] ∧ BENCHMARK_TIMES_TYPE a x_3_x2_1_ v1_1 ∧
      BENCHMARK_TIMES_TYPE a x_2_x2_2_ v1_2 -/
def BENCHMARK_TIMES_TYPE (a : α → v → Prop) : times α → v → Prop
  | .Once x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Once") 6 0)) [v2_1])) ∧ (a x_1_x1_1_ v2_1)
  | .Twice x_3_x2_1_ x_2_x2_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Twice") 6 1)) [v1_1, v1_2])) ∧ ((BENCHMARK_TIMES_TYPE a x_3_x2_1_ v1_1) ∧ (BENCHMARK_TIMES_TYPE a x_2_x2_2_ v1_2))
/- HOL4: (∀t_'a_v. BENCHMARK_DIGIT_v t_'a_v Zero = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  (∀t_'a_v t. BENCHMARK_DIGIT_v t_'a_v (One t) = Conv (SOME (TypeStamp «One» 7 1)) [BENCHMARK_TIMES_v t_'a_v t]) ∧
  ∀t_'a_v t t0.
    BENCHMARK_DIGIT_v t_'a_v (Two t t0) =
    Conv (SOME (TypeStamp «Two» 7 2)) [BENCHMARK_TIMES_v t_'a_v t; BENCHMARK_TIMES_v t_'a_v t0] -/
def BENCHMARK_DIGIT_v (t_'a_v : α → v) : digit α → v
  | .Zero => Conv (some (TypeStamp (mlit "Zero") 7 0)) []
  | .One t => Conv (some (TypeStamp (mlit "One") 7 1)) [BENCHMARK_TIMES_v t_'a_v t]
  | .Two t t0 => Conv (some (TypeStamp (mlit "Two") 7 2)) [BENCHMARK_TIMES_v t_'a_v t, BENCHMARK_TIMES_v t_'a_v t0]
/- HOL4: (∀a v. BENCHMARK_DIGIT_TYPE a Zero v ⇔ v = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  (∀a x_1_x2_1_ v.
     BENCHMARK_DIGIT_TYPE a (One x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «One» 7 1)) [v2_1] ∧ BENCHMARK_TIMES_TYPE a x_1_x2_1_ v2_1) ∧
  ∀a x_3_x3_1_ x_2_x3_2_ v.
    BENCHMARK_DIGIT_TYPE a (Two x_3_x3_1_ x_2_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Two» 7 2)) [v1_1; v1_2] ∧ BENCHMARK_TIMES_TYPE a x_3_x3_1_ v1_1 ∧
      BENCHMARK_TIMES_TYPE a x_2_x3_2_ v1_2 -/
def BENCHMARK_DIGIT_TYPE (a : α → v → Prop) : digit α → v → Prop
  | .Zero, v => v = (Conv (some (TypeStamp (mlit "Zero") 7 0)) [])
  | .One x_1_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "One") 7 1)) [v2_1])) ∧ (BENCHMARK_TIMES_TYPE a x_1_x2_1_ v2_1)
  | .Two x_3_x3_1_ x_2_x3_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Two") 7 2)) [v1_1, v1_2])) ∧ ((BENCHMARK_TIMES_TYPE a x_3_x3_1_ v1_1) ∧ (BENCHMARK_TIMES_TYPE a x_2_x3_2_ v1_2))
/- HOL4: (∀t_'a_v d. BENCHMARK_QUEUE_v t_'a_v (Shallow d) = Conv (SOME (TypeStamp «Shallow» 8 0)) [BENCHMARK_DIGIT_v t_'a_v d]) ∧
  ∀t_'a_v d0 q d.
    BENCHMARK_QUEUE_v t_'a_v (Deep d0 q d) =
    Conv (SOME (TypeStamp «Deep» 8 1))
      [BENCHMARK_DIGIT_v t_'a_v d0; BENCHMARK_QUEUE_v t_'a_v q; BENCHMARK_DIGIT_v t_'a_v d] -/
def BENCHMARK_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .Shallow d => Conv (some (TypeStamp (mlit "Shallow") 8 0)) [BENCHMARK_DIGIT_v t_'a_v d]
  | .Deep d0 q d => Conv (some (TypeStamp (mlit "Deep") 8 1)) [BENCHMARK_DIGIT_v t_'a_v d0, BENCHMARK_QUEUE_v t_'a_v q, BENCHMARK_DIGIT_v t_'a_v d]
/- HOL4: (∀a x_1_x1_1_ v.
     BENCHMARK_QUEUE_TYPE a (Shallow x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Shallow» 8 0)) [v2_1] ∧ BENCHMARK_DIGIT_TYPE a x_1_x1_1_ v2_1) ∧
  ∀a x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
    BENCHMARK_QUEUE_TYPE a (Deep x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Deep» 8 1)) [v1_1; v1_2; v1_3] ∧ BENCHMARK_DIGIT_TYPE a x_4_x2_1_ v1_1 ∧
      BENCHMARK_QUEUE_TYPE a x_3_x2_2_ v1_2 ∧ BENCHMARK_DIGIT_TYPE a x_2_x2_3_ v1_3 -/
def BENCHMARK_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .Shallow x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Shallow") 8 0)) [v2_1])) ∧ (BENCHMARK_DIGIT_TYPE a x_1_x1_1_ v2_1)
  | .Deep x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Deep") 8 1)) [v1_1, v1_2, v1_3])) ∧ ((BENCHMARK_DIGIT_TYPE a x_4_x2_1_ v1_1) ∧ ((BENCHMARK_QUEUE_TYPE a x_3_x2_2_ v1_2) ∧ (BENCHMARK_DIGIT_TYPE a x_2_x2_3_ v1_3)))
/- HOL4: (∀t_'a_v. BENCHMARK_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 9 0)) []) ∧
  ∀t_'a_v h a h0.
    BENCHMARK_HEAP_v t_'a_v (Tree h a h0) =
    Conv (SOME (TypeStamp «Tree» 9 1)) [BENCHMARK_HEAP_v t_'a_v h; t_'a_v a; BENCHMARK_HEAP_v t_'a_v h0] -/
def BENCHMARK_HEAP_v (t_'a_v : α → v) : heap α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 9 0)) []
  | .Tree h a h0 => Conv (some (TypeStamp (mlit "Tree") 9 1)) [BENCHMARK_HEAP_v t_'a_v h, t_'a_v a, BENCHMARK_HEAP_v t_'a_v h0]
/- HOL4: (∀a v. BENCHMARK_HEAP_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 9 0)) []) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ x_1_x2_3_ v.
    BENCHMARK_HEAP_TYPE a (Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Tree» 9 1)) [v1_1; v1_2; v1_3] ∧ BENCHMARK_HEAP_TYPE a x_3_x2_1_ v1_1 ∧
      a x_2_x2_2_ v1_2 ∧ BENCHMARK_HEAP_TYPE a x_1_x2_3_ v1_3 -/
def BENCHMARK_HEAP_TYPE (a : α → v → Prop) : heap α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 9 0)) [])
  | .Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Tree") 9 1)) [v1_1, v1_2, v1_3])) ∧ ((BENCHMARK_HEAP_TYPE a x_3_x2_1_ v1_1) ∧ ((a x_2_x2_2_ v1_2) ∧ (BENCHMARK_HEAP_TYPE a x_1_x2_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem BENCHMARK_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := BENCHMARK_QUEUE_v (α := v) id empty
/- HOL4: empty'_v, specified by the saved theorem BENCHMARK_HEAP_TYPE a empty' empty'_v (which determines it) -/
def empty'_v : v := BENCHMARK_HEAP_v (α := v) id empty'
/- HOL4: run_queue_v, specified by the saved theorem BENCHMARK_TIMES_TYPE NUM run_queue run_queue_v (which determines it) -/
def run_queue_v : v := BENCHMARK_TIMES_v (fun n : Nat => Litv (ast.IntLit n)) run_queue
/- HOL4: run_heap_v, specified by the saved theorem NUM run_heap run_heap_v (which determines it) -/
def run_heap_v : v := Litv (ast.IntLit run_heap)
/- HOL4: ∀po. run_queue_refs po = [] -/
def run_queue_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure run_queueOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: run_queue_po (a constant without a saved equation) -/
def run_queue_po := (Classical.choice (inferInstance : Nonempty run_queueOracle)).fn
/- HOL4: ∀po. run_heap_refs po = [] -/
def run_heap_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure run_heapOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: run_heap_po (a constant without a saved equation) -/
def run_heap_po := (Classical.choice (inferInstance : Nonempty run_heapOracle)).fn
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: ∀po. empty'_refs po = [] -/
def empty'_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure empty_pOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty'_po (a constant without a saved equation) -/
def empty'_po := (Classical.choice (inferInstance : Nonempty empty_pOracle)).fn
/- HOL4: benchmark_env =
  write_cons «Twice» (2,TypeStamp «Twice» 6 1) (write_cons «Once» (1,TypeStamp «Once» 6 0) ListProg_env_81) -/
def benchmark_env : sem_env v :=
  write_cons (mlit "Twice") (2, TypeStamp (mlit "Twice") 6 1) (write_cons (mlit "Once") (1, TypeStamp (mlit "Once") 6 0) ListProg_env_81)
/- HOL4: benchmark_env_0 =
  write_cons «Two» (2,TypeStamp «Two» 7 2)
    (write_cons «One» (1,TypeStamp «One» 7 1) (write_cons «Zero» (0,TypeStamp «Zero» 7 0) benchmark_env)) -/
def benchmark_env_0 : sem_env v :=
  write_cons (mlit "Two") (2, TypeStamp (mlit "Two") 7 2) (write_cons (mlit "One") (1, TypeStamp (mlit "One") 7 1) (write_cons (mlit "Zero") (0, TypeStamp (mlit "Zero") 7 0) benchmark_env))
/- HOL4: benchmark_env_1 =
  write_cons «Deep» (3,TypeStamp «Deep» 8 1) (write_cons «Shallow» (1,TypeStamp «Shallow» 8 0) benchmark_env_0) -/
def benchmark_env_1 : sem_env v :=
  write_cons (mlit "Deep") (3, TypeStamp (mlit "Deep") 8 1) (write_cons (mlit "Shallow") (1, TypeStamp (mlit "Shallow") 8 0) benchmark_env_0)
/- HOL4: benchmark_env_2 = write «empty» empty_v benchmark_env_1 -/
def benchmark_env_2 : sem_env v :=
  write (mlit "empty") empty_v benchmark_env_1
/- HOL4: is_empty_v =
  Closure (merge_env benchmark_env_2 init_env) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Shallow»)) [Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «Zero»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «One»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Two»)) [Pvar «v3»; Pvar «v2»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Short «Deep»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env benchmark_env_2 init_env) (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: benchmark_env_3 = write «is_empty» is_empty_v benchmark_env_2 -/
def benchmark_env_3 : sem_env v :=
  write (mlit "is_empty") is_empty_v benchmark_env_2
/- HOL4: snoc_1_v =
  Recclosure (merge_env benchmark_env_3 init_env)
    [(«snoc_1»,«v»,
      Fun «v11»
        (Mat (Var (Short «v»))
           [(Pcon (SOME (Short «Shallow»)) [Pvar «v4»],
             Mat (Var (Short «v4»))
               [(Pcon (SOME (Short «Zero»)) [],
                 Con (SOME (Short «Shallow»)) [Con (SOME (Short «One»)) [Var (Short «v11»)]]);
                (Pcon (SOME (Short «One»)) [Pvar «v1»],
                 Con (SOME (Short «Deep»))
                   [Con (SOME (Short «Two»)) [Var (Short «v1»); Var (Short «v11»)]; Var (Short «empty»);
                    Con (SOME (Short «Zero»)) []]);
                (Pcon (SOME (Short «Two»)) [Pvar «v3»; Pvar «v2»],Raise (Con (SOME (Short «Bind»)) []))]);
            (Pcon (SOME (Short «Deep»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «Zero»)) [],
                 Con (SOME (Short «Deep»))
                   [Var (Short «v10»); Var (Short «v9»); Con (SOME (Short «One»)) [Var (Short «v11»)]]);
                (Pcon (SOME (Short «One»)) [Pvar «v5»],
                 Con (SOME (Short «Deep»))
                   [Var (Short «v10»);
                    App Opapp
                      [App Opapp [Var (Short «snoc_1»); Var (Short «v9»)];
                       Con (SOME (Short «Twice»)) [Var (Short «v5»); Var (Short «v11»)]]; Con (SOME (Short «Zero»)) []]);
                (Pcon (SOME (Short «Two»)) [Pvar «v7»; Pvar «v6»],Raise (Con (SOME (Short «Bind»)) []))])]))] «snoc_1» -/
def snoc_1_v : v :=
  Recclosure (merge_env benchmark_env_3 init_env) [((mlit "snoc_1"), (mlit "v"), ast.Fun (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "Shallow"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "Two"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "empty")), ast.Con (some (Short (mlit "Zero"))) []]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "Deep"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v5")], ast.Con (some (Short (mlit "Deep"))) [ast.Var (Short (mlit "v10")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "snoc_1")), ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "Twice"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v11"))]], ast.Con (some (Short (mlit "Zero"))) []]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))])]))] (mlit "snoc_1")
/- HOL4: benchmark_env_4 = write «snoc_1» snoc_1_v benchmark_env_3 -/
def benchmark_env_4 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v benchmark_env_3
/- HOL4: head_v =
  Closure (merge_env benchmark_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Shallow»)) [Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «Zero»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «One»)) [Pvar «v1»],Var (Short «v1»));
            (Pcon (SOME (Short «Two»)) [Pvar «v3»; Pvar «v2»],Raise (Con (SOME (Short «Bind»)) []))]);
        (Pcon (SOME (Short «Deep»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
         Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «Zero»)) [],Raise (Con (SOME (Short «Bind»)) []));
            (Pcon (SOME (Short «One»)) [Pvar «v5»],Var (Short «v5»));
            (Pcon (SOME (Short «Two»)) [Pvar «v7»; Pvar «v6»],Var (Short «v7»))])]) -/
def head_v : v :=
  Closure (merge_env benchmark_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v5")], ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Var (Short (mlit "v7")))])])
/- HOL4: benchmark_env_5 = write «head» head_v benchmark_env_4 -/
def benchmark_env_5 : sem_env v :=
  write (mlit "head") head_v benchmark_env_4
/- HOL4: tail_v =
  Recclosure (merge_env benchmark_env_5 init_env)
    [(«tail»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Shallow»)) [Pvar «v4»],
          Mat (Var (Short «v4»))
            [(Pcon (SOME (Short «Zero»)) [],Raise (Con (SOME (Short «Bind»)) []));
             (Pcon (SOME (Short «One»)) [Pvar «v1»],Var (Short «empty»));
             (Pcon (SOME (Short «Two»)) [Pvar «v3»; Pvar «v2»],Raise (Con (SOME (Short «Bind»)) []))]);
         (Pcon (SOME (Short «Deep»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          Mat (Var (Short «v13»))
            [(Pcon (SOME (Short «Zero»)) [],Raise (Con (SOME (Short «Bind»)) []));
             (Pcon (SOME (Short «One»)) [Pvar «v8»],
              If (App Opapp [Var (Short «is_empty»); Var (Short «v12»)])
                (Con (SOME (Short «Shallow»)) [Var (Short «v11»)])
                (Mat (App Opapp [Var (Short «head»); Var (Short «v12»)])
                   [(Pcon (SOME (Short «Once»)) [Pvar «v5»],Raise (Con (SOME (Short «Bind»)) []));
                    (Pcon (SOME (Short «Twice»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «Deep»))
                       [Con (SOME (Short «Two»)) [Var (Short «v7»); Var (Short «v6»)];
                        App Opapp [Var (Short «tail»); Var (Short «v12»)]; Var (Short «v11»)])]));
             (Pcon (SOME (Short «Two»)) [Pvar «v10»; Pvar «v9»],
              Con (SOME (Short «Deep»))
                [Con (SOME (Short «One»)) [Var (Short «v9»)]; Var (Short «v12»); Var (Short «v11»)])])])] «tail» -/
def tail_v : v :=
  Recclosure (merge_env benchmark_env_5 init_env) [((mlit "tail"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "empty"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v8")], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "is_empty")), ast.Var (Short (mlit "v12"))]) (ast.Con (some (Short (mlit "Shallow"))) [ast.Var (Short (mlit "v11"))]) (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "head")), ast.Var (Short (mlit "v12"))]) [(ast.Pcon (some (Short (mlit "Once"))) [ast.Pvar (mlit "v5")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Twice"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "Two"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.Var (Short (mlit "tail")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))])])), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))])])])] (mlit "tail")
/- HOL4: benchmark_env_6 = write «tail» tail_v benchmark_env_5 -/
def benchmark_env_6 : sem_env v :=
  write (mlit "tail") tail_v benchmark_env_5
/- HOL4: use_queue_v =
  Recclosure (merge_env benchmark_env_6 init_env)
    [(«use_queue»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v2»))
           (App Opapp
              [App Opapp [Var (Short «use_queue»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]];
               App Opapp
                 [Var (Short «tail»);
                  App Opapp
                    [App Opapp
                       [Var (Short «snoc_1»);
                        App Opapp
                          [App Opapp [Var (Short «snoc_1»); Var (Short «v2»)];
                           Con (SOME (Short «Once»)) [App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]]];
                     Con (SOME (Short «Once»)) [App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]]]])))]
    «use_queue» -/
def use_queue_v : v :=
  Recclosure (merge_env benchmark_env_6 init_env) [((mlit "use_queue"), (mlit "v1"), ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v2"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "use_queue")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]], ast.App ast.Opapp [ast.Var (Short (mlit "tail")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "snoc_1")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "snoc_1")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "Once"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]]], ast.Con (some (Short (mlit "Once"))) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]]]])))] (mlit "use_queue")
/- HOL4: benchmark_env_7 = write «use_queue» use_queue_v benchmark_env_6 -/
def benchmark_env_7 : sem_env v :=
  write (mlit "use_queue") use_queue_v benchmark_env_6
/- HOL4: benchmark_env_8 = write «run_queue» run_queue_v benchmark_env_7 -/
def benchmark_env_8 : sem_env v :=
  write (mlit "run_queue") run_queue_v benchmark_env_7
/- HOL4: benchmark_env_9 =
  write_cons «Tree» (3,TypeStamp «Tree» 9 1) (write_cons «Empty» (0,TypeStamp «Empty» 9 0) benchmark_env_8) -/
def benchmark_env_9 : sem_env v :=
  write_cons (mlit "Tree") (3, TypeStamp (mlit "Tree") 9 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 9 0) benchmark_env_8)
/- HOL4: benchmark_env_10 = write «empty'» empty'_v benchmark_env_9 -/
def benchmark_env_10 : sem_env v :=
  write (mlit "empty'") empty'_v benchmark_env_9
/- HOL4: is_empty'_v =
  Closure (merge_env benchmark_env_10 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty'_v : v :=
  Closure (merge_env benchmark_env_10 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: benchmark_env_11 = write «is_empty'» is_empty'_v benchmark_env_10 -/
def benchmark_env_11 : sem_env v :=
  write (mlit "is_empty'") is_empty'_v benchmark_env_10
/- HOL4: partition_1_v =
  Recclosure (merge_env benchmark_env_11 init_env)
    [(«partition_1»,«v22»,
      Fun «v23»
        (Fun «v24»
           (Fun «v25»
              (Mat (Var (Short «v25»))
                 [(Pcon (SOME (Short «Empty»)) [],
                   Con NONE [Con (SOME (Short «Empty»)) []; Con (SOME (Short «Empty»)) []]);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                   If
                     (App Opapp
                        [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v20»)]];
                         App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                     (Mat (Var (Short «v19»))
                        [(Pcon (SOME (Short «Empty»)) [],
                          Con NONE
                            [Con (SOME (Short «Tree»)) [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»)];
                             Con (SOME (Short «Empty»)) []]);
                         (Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                          If
                            (App Opapp
                               [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v8»)]];
                                App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                            (Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Con (SOME (Short «Tree»))
                                            [Var (Short «v21»); Var (Short «v20»); Var (Short «v9»)]; Var (Short «v8»);
                                          Var (Short «v2»)]; Var (Short «v1»)])]))
                            (Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v9»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Var (Short «v21»); Var (Short «v20»); Var (Short «v5»)];
                                       Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]])])))])
                     (Mat (Var (Short «v21»))
                        [(Pcon (SOME (Short «Empty»)) [],
                          Con NONE
                            [Con (SOME (Short «Empty»)) [];
                             Con (SOME (Short «Tree»)) [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»)]]);
                         (Pcon (SOME (Short «Tree»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
                          If
                            (App Opapp
                               [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v17»)]];
                                App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                            (Let (SOME «v12»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v16»)])
                               (Mat (Var (Short «v12»))
                                  [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Var (Short «v18»); Var (Short «v17»); Var (Short «v11»)];
                                       Con (SOME (Short «Tree»))
                                         [Var (Short «v10»); Var (Short «v20»); Var (Short «v19»)]])]))
                            (Let (SOME «v15»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v18»)])
                               (Mat (Var (Short «v15»))
                                  [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                    Con NONE
                                      [Var (Short «v14»);
                                       Con (SOME (Short «Tree»))
                                         [Var (Short «v13»); Var (Short «v17»);
                                          Con (SOME (Short «Tree»))
                                            [Var (Short «v16»); Var (Short «v20»); Var (Short «v19»)]]])])))]))]))))]
    «partition_1» -/
def partition_1_v : v :=
  Recclosure (merge_env benchmark_env_11 init_env) [((mlit "partition_1"), (mlit "v22"), ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v21"), ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v20"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))], ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v8"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v7"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])) (ast.Let (some (mlit "v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v9"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]])])))]) (ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v17"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Let (some (mlit "v12")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v16"))]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]])])) (ast.Let (some (mlit "v15")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v18"))]) (ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Con none [ast.Var (Short (mlit "v14")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v17")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]]])])))]))]))))] (mlit "partition_1")
/- HOL4: benchmark_env_12 = write «partition_1» partition_1_v benchmark_env_11 -/
def benchmark_env_12 : sem_env v :=
  write (mlit "partition_1") partition_1_v benchmark_env_11
/- HOL4: insert_v =
  Closure (merge_env benchmark_env_12 init_env) «v4»
    (Fun «v5»
       (Fun «v7»
          (Fun «v6»
             (Let (SOME «v3»)
                (App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «partition_1»); Var (Short «v4»)]; Var (Short «v5»)];
                       Var (Short «v7»)]; Var (Short «v6»)])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Tree»)) [Var (Short «v2»); Var (Short «v7»); Var (Short «v1»)])]))))) -/
def insert_v : v :=
  Closure (merge_env benchmark_env_12 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v1"))])])))))
/- HOL4: benchmark_env_13 = write «insert» insert_v benchmark_env_12 -/
def benchmark_env_13 : sem_env v :=
  write (mlit "insert") insert_v benchmark_env_12
/- HOL4: merge_v =
  Recclosure (merge_env benchmark_env_13 init_env)
    [(«merge»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v10»))
                 [(Pcon (SOME (Short «Empty»)) [],Var (Short «v7»));
                  (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                   Let (SOME «v3»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «partition_1»); Var (Short «v8»)]; Var (Short «v9»)];
                            Var (Short «v5»)]; Var (Short «v7»)])
                     (Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con (SOME (Short «Tree»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v8»)]; Var (Short «v9»)];
                                   Var (Short «v2»)]; Var (Short «v6»)]; Var (Short «v5»);
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v8»)]; Var (Short «v9»)];
                                   Var (Short «v1»)]; Var (Short «v4»)]])]))]))))] «merge» -/
def merge_v : v :=
  Recclosure (merge_env benchmark_env_13 init_env) [((mlit "merge"), (mlit "v8"), ast.Fun (mlit "v9") (ast.Fun (mlit "v10") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]])]))]))))] (mlit "merge")
/- HOL4: benchmark_env_14 = write «merge» merge_v benchmark_env_13 -/
def benchmark_env_14 : sem_env v :=
  write (mlit "merge") merge_v benchmark_env_13
/- HOL4: find_min_v =
  Recclosure (merge_env benchmark_env_14 init_env)
    [(«find_min»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «Empty»)) [],Var (Short «v5»));
             (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
              App Opapp
                [Var (Short «find_min»);
                 Con (SOME (Short «Tree»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])])])] «find_min» -/
def find_min_v : v :=
  Recclosure (merge_env benchmark_env_14 init_env) [((mlit "find_min"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "find_min")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])])] (mlit "find_min")
/- HOL4: benchmark_env_15 = write «find_min» find_min_v benchmark_env_14 -/
def benchmark_env_15 : sem_env v :=
  write (mlit "find_min") find_min_v benchmark_env_14
/- HOL4: delete_min_v =
  Recclosure (merge_env benchmark_env_15 init_env)
    [(«delete_min»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Mat (Var (Short «v9»))
            [(Pcon (SOME (Short «Empty»)) [],Var (Short «v7»));
             (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
              Mat (Var (Short «v6»))
                [(Pcon (SOME (Short «Empty»)) [],
                  Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]);
                 (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «Tree»))
                    [App Opapp
                       [Var (Short «delete_min»);
                        Con (SOME (Short «Tree»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]];
                     Var (Short «v5»); Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]])])])])]
    «delete_min» -/
def delete_min_v : v :=
  Recclosure (merge_env benchmark_env_15 init_env) [((mlit "delete_min"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.App ast.Opapp [ast.Var (Short (mlit "delete_min")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]])])])])] (mlit "delete_min")
/- HOL4: benchmark_env_16 = write «delete_min» delete_min_v benchmark_env_15 -/
def benchmark_env_16 : sem_env v :=
  write (mlit "delete_min") delete_min_v benchmark_env_15
/- HOL4: use_heap_v =
  Recclosure (merge_env benchmark_env_16 init_env)
    [(«use_heap»,«v8»,
      Fun «v7»
        (If (App (Test Equal IntT) [Var (Short «v8»); Lit (IntLit 0)]) (Var (Short «v7»))
           (App Opapp
              [App Opapp [Var (Short «use_heap»); App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)]];
               App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «insert»); Fun «v1» (Var (Short «v1»))];
                        Fun «v3» (Fun «v2» (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v2»)]))];
                     App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)]];
                  App Opapp
                    [Var (Short «delete_min»);
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «insert»); Fun «v4» (Var (Short «v4»))];
                              Fun «v6» (Fun «v5» (App (Test (Compare Lt) IntT) [Var (Short «v6»); Var (Short «v5»)]))];
                           App (Arith Add IntT)
                             [App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)]; Lit (IntLit 400000)]];
                        Var (Short «v7»)]]]])))] «use_heap» -/
def use_heap_v : v :=
  Recclosure (merge_env benchmark_env_16 init_env) [((mlit "use_heap"), (mlit "v8"), ast.Fun (mlit "v7") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v7"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "use_heap")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 1)]], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Fun (mlit "v1") (ast.Var (Short (mlit "v1")))], ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]))], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 1)]], ast.App ast.Opapp [ast.Var (Short (mlit "delete_min")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Fun (mlit "v4") (ast.Var (Short (mlit "v4")))], ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]))], ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 400000)]], ast.Var (Short (mlit "v7"))]]]])))] (mlit "use_heap")
/- HOL4: benchmark_env_17 = write «use_heap» use_heap_v benchmark_env_16 -/
def benchmark_env_17 : sem_env v :=
  write (mlit "use_heap") use_heap_v benchmark_env_16
/- HOL4: benchmark_env_18 = write «run_heap» run_heap_v benchmark_env_17 -/
def benchmark_env_18 : sem_env v :=
  write (mlit "run_heap") run_heap_v benchmark_env_17
/- HOL4: ∀ffi po.
    benchmark_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := run_queue_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := run_queue_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_4 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := run_queue_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 10, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := run_queue_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_5 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty'_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 10, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty'_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    benchmark_st_6 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := run_heap_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def benchmark_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 10, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := run_heap_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_run_queue_code : ast.exp
  temp_run_heap_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_is_empty'_code : ast.exp
  temp_insert_code : ast.exp
  temp_head_code : ast.exp
  temp_empty_code : ast.exp
  temp_empty'_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: benchmark$@temp____run_queue_code____ : exp -/
def temp_run_queue_code : ast.exp := temporaryCode.temp_run_queue_code
/- HOL4: benchmark$@temp____run_heap_code____ : exp -/
def temp_run_heap_code : ast.exp := temporaryCode.temp_run_heap_code
/- HOL4: benchmark$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: benchmark$@temp____is_empty'_code____ : exp -/
def temp_is_empty'_code : ast.exp := temporaryCode.temp_is_empty'_code
/- HOL4: benchmark$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: benchmark$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: benchmark$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: benchmark$@temp____empty'_code____ : exp -/
def temp_empty'_code : ast.exp := temporaryCode.temp_empty'_code

/- HOL4: !get_key leq p h1 h2 h3.
  ((h2,h3) = partition get_key leq p h1)
  ⇒
  heap_size f h2 ≤ heap_size f h1 ∧ heap_size f h3 ≤ heap_size f h1 -/
theorem partition_size {α β : Type} (f : α → Nat) :
    ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
      (h2, h3) = partition get_key leq p h1 →
      heap_size f h2 ≤ heap_size f h1 ∧ heap_size f h3 ≤ heap_size f h1 := by
  intro g r p a b c e
  have h : heap_size f (partition g r p a).1 + heap_size f (partition g r p a).2 = heap_size f a := by
    clear e
    fun_induction partition g r p a <;> simp_all [heap_size] <;> omega
  rw [← e] at h
  simp only at h
  omega

end benchmark

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog benchmark
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {env : sem_env v} {Q : v → Prop}

theorem earlyonShallow {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 : v}
    (h0 : nsLookup env.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0))
    (h1 : nsLookup env.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Shallow") 8 0)) [x0]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(s00,x0)]) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Shallow"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Deep"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem earlyonDeep {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0))
    (h1 : nsLookup env.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Deep") 8 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Shallow"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Deep"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

theorem earlybenchZero {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Zero") 7 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, same_type, same_ctor]

theorem earlybenchOne {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring} {x : v}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "One") 7 1)) [x]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(i,x)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, ho, same_type, same_ctor, LENGTH]

theorem earlybenchTwo {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring} {x y : v}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Two") 7 2)) [x,y]))
    (ne : k ≠ j)
    (h : Eval {env with v := nsAppend (alist_to_ns [(k,y),(j,x)]) env.v} f Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, ho, ht, ne, same_type, same_ctor, LENGTH]

theorem earlyhead_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (head_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0) (BENCHMARK_TIMES_TYPE a) head head_v := by
  rintro ⟨h,_⟩
  apply closure
  rintro q w ⟨e,hw⟩
  subst q
  rcases h with ⟨x,rfl⟩ | ⟨r,m,x,rfl⟩ | ⟨r,m,y,x,rfl⟩
  · obtain ⟨u,rfl,hu⟩ := hw
    obtain ⟨z,rfl,hz⟩ := hu
    refine earlyonShallow (x0 := Conv (some (TypeStamp (mlit "One") 7 1)) [z]) ?_ ?_ ?_
      (earlybenchOne (x := z) ?_ ?_ ?_ ?_ (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · obtain ⟨u,i,j,rfl,hu,_⟩ := hw
    obtain ⟨z,rfl,hz⟩ := hu
    refine earlyonDeep (x0 := Conv (some (TypeStamp (mlit "One") 7 1)) [z]) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (earlybenchOne (x := z) ?_ ?_ ?_ ?_ (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · obtain ⟨u,i,j,rfl,hu,_⟩ := hw
    obtain ⟨z,t,rfl,hz,ht⟩ := hu
    refine earlyonDeep (x0 := Conv (some (TypeStamp (mlit "Two") 7 2)) [z,t]) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (earlybenchTwo (x := z) (y := t) ?_ ?_ ?_ ?_ (by apply litNe; decide) (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem earlyis_empty_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (BENCHMARK_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  apply closure
  intro q w hw
  cases q with
  | Shallow x =>
    obtain ⟨u,rfl,hu⟩ := hw
    refine earlyonShallow (x0 := u) ?_ ?_ ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases x with
    | Zero =>
      rw [BENCHMARK_DIGIT_TYPE] at hu
      subst u
      refine earlybenchZero ?_ ?_ ?_ ?_ (Eval_Val_BOOL_T _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | One x =>
      obtain ⟨z,rfl,hz⟩ := hu
      refine earlybenchOne (x := z) ?_ ?_ ?_ ?_ (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Two x y =>
      obtain ⟨z,t,rfl,hz,ht⟩ := hu
      refine earlybenchTwo (x := z) (y := t) ?_ ?_ ?_ ?_ (by apply litNe; decide) (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | Deep x y z =>
    obtain ⟨u,i,j,rfl,_⟩ := hw
    refine earlyonDeep (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq]) (Eval_Val_BOOL_F _)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem qEmpty {α : Type} (a : α → v → Prop) : BENCHMARK_QUEUE_TYPE a empty empty_v :=
  ⟨_,rfl,rfl⟩

theorem queueSnoc {α : Type} (a : α → v → Prop) (v0 : queue α) (v11 : times α) :
    snoc_1_side v0 v11 →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0)
      (Arrow (ml_translator.Eq (BENCHMARK_TIMES_TYPE a) v11) (BENCHMARK_QUEUE_TYPE a))
      snoc snoc_1_v := by
  intro h
  induction v0 generalizing v11 with
  | Shallow d =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro b _ ⟨rfl,hb⟩
    obtain ⟨u,rfl,hu⟩ := hw
    refine earlyonShallow (x0 := u) ?_ ?_ ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases d with
    | Zero =>
      rw [BENCHMARK_DIGIT_TYPE] at hu
      subst u
      rw [snoc]
      refine earlybenchZero ?_ ?_ ?_ ?_ (con1 (t := TypeStamp (mlit "Shallow") 8 0)
        (con1 (t := TypeStamp (mlit "One") 7 1) (Q := BENCHMARK_DIGIT_TYPE a (One v11))
          (readVar hb ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) ?_ (fun _ g => ⟨_,rfl,g⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | One x =>
      obtain ⟨z,rfl,hz⟩ := hu
      rw [snoc]
      refine earlybenchOne (x := z) ?_ ?_ ?_ ?_ (con3 (t := TypeStamp (mlit "Deep") 8 1)
        (con2 (t := TypeStamp (mlit "Two") 7 2) (Q := BENCHMARK_DIGIT_TYPE a (Two x v11))
          (readVar hz ?_) (readVar hb ?_) ?_ (fun _ _ g l => ⟨_,_,rfl,g,l⟩))
        (readVar (qEmpty a) ?_) (con0 (t := TypeStamp (mlit "Zero") 7 0)
          (Q := BENCHMARK_DIGIT_TYPE a Zero) ?_ rfl) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Two x y => simp [snoc_1_side] at h
  | Deep f m r ih =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro b _ ⟨rfl,hb⟩
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine earlyonDeep (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases r with
    | Zero =>
      rw [BENCHMARK_DIGIT_TYPE] at hj
      subst j
      rw [snoc]
      refine earlybenchZero ?_ ?_ ?_ ?_ (con3 (t := TypeStamp (mlit "Deep") 8 1)
        (readVar hu ?_) (readVar hi ?_)
        (con1 (t := TypeStamp (mlit "One") 7 1) (Q := BENCHMARK_DIGIT_TYPE a (One v11))
          (readVar hb ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | One x =>
      obtain ⟨z,rfl,hz⟩ := hj
      rw [snoc_1_side] at h
      rw [snoc]
      refine earlybenchOne (x := z) ?_ ?_ ?_ ?_ (con3 (t := TypeStamp (mlit "Deep") 8 1)
        (readVar hu ?_) (Eval_Arrow _ _ _ _ _ _ (Twice x v11)
          (Eval_Arrow _ _ snoc _ _ _ m (readVar (ih _ h.2) ?_) (Eval_Eq _ _ _ m (readVar hi ?_)))
          (Eval_Eq _ _ (BENCHMARK_TIMES_TYPE a) (Twice x v11)
            (con2 (t := TypeStamp (mlit "Twice") 6 1)
              (readVar hz ?_) (readVar hb ?_) ?_ (fun _ _ g l => ⟨_,_,rfl,g,l⟩))))
        (con0 (t := TypeStamp (mlit "Zero") 7 0)
          (Q := BENCHMARK_DIGIT_TYPE a Zero) ?_ rfl) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Two x y => simp [snoc_1_side] at h

theorem queueTail {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    tail_side v0 →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0) (BENCHMARK_QUEUE_TYPE a) tail tail_v := by
  intro h
  induction v0 with
  | Shallow d =>
    cases d with
    | Zero | Two _ _ => simp [tail_side] at h
    | One x =>
      intro l
      apply recAt
      rintro w ⟨rfl,hw⟩
      obtain ⟨u,rfl,hu⟩ := hw
      obtain ⟨z,rfl,hz⟩ := hu
      rw [tail]
      refine earlyonShallow (x0 := Conv (some (TypeStamp (mlit "One") 7 1)) [z]) ?_ ?_ ?_
        (earlybenchOne (x := z) ?_ ?_ ?_ ?_ (readVar (qEmpty a) ?_))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | Deep f m r ih =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine earlyonDeep (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases f with
    | Zero => simp [tail_side] at h
    | Two x y =>
      obtain ⟨z,t,rfl,hz,ht⟩ := hu
      rw [tail]
      refine earlybenchTwo (x := z) (y := t) ?_ ?_ ?_ ?_ (by apply litNe; decide)
        (con3 (t := TypeStamp (mlit "Deep") 8 1)
          (con1 (t := TypeStamp (mlit "One") 7 1) (Q := BENCHMARK_DIGIT_TYPE a (One y))
            (readVar ht ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)) (readVar hi ?_) (readVar hj ?_) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | One x =>
      obtain ⟨z,rfl,hz⟩ := hu
      rw [tail_side] at h
      rw [tail]
      refine earlybenchOne (x := z) ?_ ?_ ?_ ?_
        (Aux.M5PartA.ifBool (Eval_Arrow _ _ is_empty _ _ _ m
          (readVar (earlyis_empty_v_thm a) ?_) (readVar hi ?_)) ?_ ?_)
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro he
        rw [if_pos he]
        refine con1 (t := TypeStamp (mlit "Shallow") 8 0) (readVar hj ?_) ?_ (fun _ g => ⟨_,rfl,g⟩)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      intro he
      rw [if_neg he]
      have hh := (h he (Classical.ofNonempty : α) x x).1
      have h0 : nsLookup (merge_env benchmark_env_5 init_env).c (Short (mlit "Once")) =
          some (1,TypeStamp (mlit "Once") 6 0) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
      have h1 : nsLookup (merge_env benchmark_env_5 init_env).c (Short (mlit "Twice")) =
          some (2,TypeStamp (mlit "Twice") 6 1) := by repeat (first | apply hit | apply skip; · apply litNe; decide)
      refine Aux.M5PartA.matEval (Eval_Arrow _ _ head _ _ _ m
        (readVar (earlyhead_v_thm a m hh) ?_) (Eval_Eq _ _ _ m (readVar hi ?_))) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro v hv st
      cases e : head m with
      | Once p => exact False.elim ((h he p x x).2.1 e)
      | Twice p q =>
        have recCall := ih ((h he Classical.ofNonempty p q).2.2 e).2
        rw [e] at hv
        obtain ⟨b,d,rfl,hb,hd⟩ := hv
        constructor
        · simp [MAP,can_pmatch_all,pmatch,pmatch_list,write,h0,h1,same_type,same_ctor,LENGTH]
        apply Exists.intro
        apply Exists.intro
        constructor
        case right =>
          intro clk
          simp +decide [evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,litEq,
            pmatch,pmatch_list,write,h0,h1,same_type,same_ctor,LENGTH]
          rfl
        refine con3 (t := TypeStamp (mlit "Deep") 8 1)
          (con2 (t := TypeStamp (mlit "Two") 7 2) (Q := BENCHMARK_DIGIT_TYPE a (Two p q))
            (readVar hb ?_) (readVar hd ?_) ?_ (fun _ _ g l => ⟨_,_,rfl,g,l⟩))
          (Eval_Arrow _ _ tail _ _ _ m (readVar recCall ?_) (Eval_Eq _ _ _ m (readVar hi ?_)))
          (readVar hj ?_) ?_ (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem earlyEmpty {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 9 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 9 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Empty") 9 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem earlyTree {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring} {x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 9 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 9 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Tree") 9 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

theorem heapNil {α : Type} (a : α → v → Prop)
    (h : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 9 0)) :
    Eval env (Con (some (Short (mlit "Empty"))) []) (BENCHMARK_HEAP_TYPE a Empty) :=
  con0 h rfl

theorem heapCon {α : Type} {a : α → v → Prop} {l r : heap α} {x : α} {e d k : exp}
    (hl : Eval env e (BENCHMARK_HEAP_TYPE a l)) (hx : Eval env d (a x))
    (hr : Eval env k (BENCHMARK_HEAP_TYPE a r))
    (h : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 9 1)) :
    Eval env (Con (some (Short (mlit "Tree"))) [e,d,k]) (BENCHMARK_HEAP_TYPE a (Tree l x r)) :=
  con3 hl hx hr h (fun _ _ _ g h l => ⟨_,_,_,rfl,g,h,l⟩)

theorem partitionAt {α β : Type} (a : α → v → Prop) (b : β → v → Prop) (t : heap α) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (ml_translator.Eq (BENCHMARK_HEAP_TYPE a) t)
        (PAIR_TYPE (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a)))))
      partition partition_1_v := by
  induction t using WellFounded.induction (_root_.measure (fun t : heap α => heap_size (fun _ => 0) t)).wf with
  | h t ih =>
    intro f
    apply recAt
    intro vf hf
    apply Eval_Fun
    intro vg g hg
    apply Eval_Fun
    intro vp p hp
    apply Eval_Fun
    rintro u _ ⟨rfl,hu⟩
    cases t with
    | Empty =>
      rw [BENCHMARK_HEAP_TYPE] at hu
      subst u
      rw [partition]
      refine earlyEmpty ?_ ?_ ?_ (pair (heapNil a ?_) (heapNil a ?_))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Tree l x r =>
      obtain ⟨ul,ux,ur,rfl,hl,hx,hr⟩ := hu
      rw [partition.eq_def]
      simp only
      refine earlyTree (x0 := ul) (x1 := ux) (x2 := ur) ?_ ?_ ?_
        (by simp +decide [ALL_DISTINCT,litEq]) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      refine Aux.M5PartA.ifBool (Eval_Arrow _ _ _ _ _ _ (f p)
        (Eval_Arrow _ _ g _ _ _ (f x) (readVar hg ?_)
          (Eval_Arrow _ _ f _ _ _ x (readVar hf ?_) (readVar hx ?_)))
        (Eval_Arrow _ _ f _ _ _ p (readVar hf ?_) (readVar hp ?_))) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro ex
        rw [if_pos ex]
        cases r with
        | Empty =>
          rw [BENCHMARK_HEAP_TYPE] at hr
          have hem := hr
          subst ur
          refine earlyEmpty ?_ ?_ ?_ (pair (heapCon (readVar hl ?_) (readVar hx ?_) (readVar hem ?_) ?_) (heapNil a ?_))
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
        | Tree ll y rr =>
          obtain ⟨u',v',w',rfl,hl',hy,hr'⟩ := hr
          refine earlyTree (x0 := u') (x1 := v') (x2 := w') ?_ ?_ ?_
            (by simp +decide [ALL_DISTINCT,litEq]) ?_
          all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
          simp only
          refine Aux.M5PartA.ifBool (Eval_Arrow _ _ _ _ _ _ (f p)
            (Eval_Arrow _ _ g _ _ _ (f y) (readVar hg ?_)
              (Eval_Arrow _ _ f _ _ _ y (readVar hf ?_) (readVar hy ?_)))
            (Eval_Arrow _ _ f _ _ _ p (readVar hf ?_) (readVar hp ?_))) ?_ ?_
          all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
          · intro ey
            rw [if_pos ey]
            have recCall := ih rr (by change heap_size (fun _ => 0) _ < heap_size (fun _ => 0) _; simp only [heap_size]; omega)
            refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ rr
              (Eval_Arrow _ _ _ _ _ _ p (Eval_Arrow _ _ _ _ _ _ g
                (Eval_Arrow _ _ partition _ _ _ f (readVar recCall ?_) (readVar hf ?_))
                (readVar hg ?_)) (readVar hp ?_))
              (Eval_Eq _ _ _ rr (readVar hr' ?_))) ?_
            all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
            intro z hz
            refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
            · apply hit
            intro v w hv hw
            refine pair (heapCon (heapCon (readVar hl ?_) (readVar hx ?_) (readVar hl' ?_) ?_) (readVar hy ?_) (readVar hv ?_) ?_) (readVar hw ?_)
            all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
          · intro ey
            rw [if_neg ey]
            have recCall := ih ll (by change heap_size (fun _ => 0) _ < heap_size (fun _ => 0) _; simp only [heap_size]; omega)
            refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ ll
              (Eval_Arrow _ _ _ _ _ _ p (Eval_Arrow _ _ _ _ _ _ g
                (Eval_Arrow _ _ partition _ _ _ f (readVar recCall ?_) (readVar hf ?_))
                (readVar hg ?_)) (readVar hp ?_))
              (Eval_Eq _ _ _ ll (readVar hl' ?_))) ?_
            all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
            intro z hz
            refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
            · apply hit
            intro v w hv hw
            refine pair (heapCon (readVar hl ?_) (readVar hx ?_) (readVar hv ?_) ?_) (heapCon (readVar hw ?_) (readVar hy ?_) (readVar hr' ?_) ?_)
            all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      · intro ex
        rw [if_neg ex]
        cases l with
        | Empty =>
          rw [BENCHMARK_HEAP_TYPE] at hl
          have hem := hl
          subst ul
          refine earlyEmpty ?_ ?_ ?_ (pair (heapNil a ?_) (heapCon (readVar hem ?_) (readVar hx ?_) (readVar hr ?_) ?_))
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
        | Tree ll y rr =>
          obtain ⟨u',v',w',rfl,hl',hy,hr'⟩ := hl
          refine earlyTree (x0 := u') (x1 := v') (x2 := w') ?_ ?_ ?_
            (by simp +decide [ALL_DISTINCT,litEq]) ?_
          all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
          simp only
          refine Aux.M5PartA.ifBool (Eval_Arrow _ _ _ _ _ _ (f p)
            (Eval_Arrow _ _ g _ _ _ (f y) (readVar hg ?_)
              (Eval_Arrow _ _ f _ _ _ y (readVar hf ?_) (readVar hy ?_)))
            (Eval_Arrow _ _ f _ _ _ p (readVar hf ?_) (readVar hp ?_))) ?_ ?_
          all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
          · intro ey
            rw [if_pos ey]
            have recCall := ih rr (by change heap_size (fun _ => 0) _ < heap_size (fun _ => 0) _; simp only [heap_size]; omega)
            refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ rr
              (Eval_Arrow _ _ _ _ _ _ p (Eval_Arrow _ _ _ _ _ _ g
                (Eval_Arrow _ _ partition _ _ _ f (readVar recCall ?_) (readVar hf ?_))
                (readVar hg ?_)) (readVar hp ?_))
              (Eval_Eq _ _ _ rr (readVar hr' ?_))) ?_
            all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
            intro z hz
            refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
            · apply hit
            intro v w hv hw
            refine pair (heapCon (readVar hl' ?_) (readVar hy ?_) (readVar hv ?_) ?_) (heapCon (readVar hw ?_) (readVar hx ?_) (readVar hr ?_) ?_)
            all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
          · intro ey
            rw [if_neg ey]
            have recCall := ih ll (by change heap_size (fun _ => 0) _ < heap_size (fun _ => 0) _; simp only [heap_size]; omega)
            refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ ll
              (Eval_Arrow _ _ _ _ _ _ p (Eval_Arrow _ _ _ _ _ _ g
                (Eval_Arrow _ _ partition _ _ _ f (readVar recCall ?_) (readVar hf ?_))
                (readVar hg ?_)) (readVar hp ?_))
              (Eval_Eq _ _ _ ll (readVar hl' ?_))) ?_
            all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
            intro z hz
            refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
            · apply hit
            intro v w hv hw
            refine pair (readVar hv ?_) (heapCon (readVar hw ?_) (readVar hy ?_) (heapCon (readVar hr' ?_) (readVar hx ?_) (readVar hr ?_) ?_) ?_)
            all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem partitionArrow {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (BENCHMARK_HEAP_TYPE a)
        (PAIR_TYPE (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a)))))
      partition partition_1_v := by
  let H := BENCHMARK_HEAP_TYPE a
  let R := fun t => Arrow (ml_translator.Eq H t) (PAIR_TYPE H H)
  apply mapArrow (collect (R := fun t => Arrow (Arrow b (Arrow b BOOL)) (Arrow a (R t))) (partitionAt a b))
  intro _ _ h
  apply mapArrow (collect (R := fun t => Arrow a (R t)) h)
  intro _ _ h'
  apply mapArrow (collect (R := R) h')
  intro _ _ h''
  exact unrestricted h''

theorem heapInsert {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a)))) insert insert_v := by
  apply closure
  intro f vf hf
  apply Eval_Fun
  intro vg g hg
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vt t ht
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ t
    (Eval_Arrow _ _ _ _ _ _ x (Eval_Arrow _ _ _ _ _ _ g
      (Eval_Arrow _ _ partition _ _ _ f (readVar (partitionArrow a b) ?_) (readVar hf ?_))
      (readVar hg ?_)) (readVar hx ?_)) (readVar ht ?_)) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro z hz
  refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
  · apply hit
  intro v w hv hw
  refine heapCon (readVar hv ?_) (readVar hx ?_) (readVar hw ?_) ?_
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem earlyDelete {α : Type} (a : α → v → Prop) (v0 : heap α) :
    PRECONDITION (delete_min_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_HEAP_TYPE a) v0) (BENCHMARK_HEAP_TYPE a)
      delete_min delete_min_v := by
  intro h
  induction v0 using delete_min.induct with
  | case4 => simp [PRECONDITION,delete_min_side] at h
  | case1 x b =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    rw [BENCHMARK_HEAP_TYPE] at hu
    subst u
    rw [delete_min]
    refine earlyTree (x0 := Conv (some (TypeStamp (mlit "Empty") 9 0)) []) (x1 := i) (x2 := j)
      ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (earlyEmpty ?_ ?_ ?_ (readVar hj ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | case2 x b y c =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine earlyTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨q,r,t,rfl,hq,hr,ht⟩ := hu
    rw [BENCHMARK_HEAP_TYPE] at hq
    subst q
    rw [delete_min]
    refine earlyTree (x0 := Conv (some (TypeStamp (mlit "Empty") 9 0)) []) (x1 := r) (x2 := t)
      ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (earlyEmpty ?_ ?_ ?_ (con3 (t := TypeStamp (mlit "Tree") 9 1)
        (readVar ht ?_) (readVar hi ?_) (readVar hj ?_) ?_
        (fun l m n hl hm hn => ⟨l,m,n,rfl,hl,hm,hn⟩)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | case3 l m n x b y c ih =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine earlyTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨q,r,t,rfl,hq,hr,ht⟩ := hu
    refine earlyTree (x0 := q) (x1 := r) (x2 := t) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨o,s,z,rfl,ho,hs,hz⟩ := hq
    rw [delete_min]
    refine earlyTree (x0 := o) (x1 := s) (x2 := z) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq])
      (con3 (t := TypeStamp (mlit "Tree") 9 1)
        (Eval_Arrow _ _ delete_min _ _ _ (Tree l m n) (readVar (ih h.2) ?_)
          (Eval_Eq _ _ _ _ (con3 (t := TypeStamp (mlit "Tree") 9 1)
            (readVar ho ?_) (readVar hs ?_) (readVar hz ?_) ?_
            (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩))))
        (readVar hr ?_)
        (con3 (Q := BENCHMARK_HEAP_TYPE a (Tree b y c)) (t := TypeStamp (mlit "Tree") 9 1)
          (readVar ht ?_) (readVar hi ?_) (readVar hj ?_) ?_
          (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩)) ?_
        (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace benchmark
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {α β φ : Type}

/- HOL4: PRECONDITION (use_queue_side v1 v2) ⊢
  (Eq NUM v1 ⟶ Eq (BENCHMARK_QUEUE_TYPE NUM) v2 ⟶ BENCHMARK_QUEUE_TYPE NUM) use_queue use_queue_v -/
theorem use_queue_v_thm (v1 : Nat) (v2 : queue Nat) :
    PRECONDITION (use_queue_side v1 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE NUM) v2)
      (BENCHMARK_QUEUE_TYPE NUM)) use_queue use_queue_v := by
  intro h
  unfold PRECONDITION at h
  induction v1 generalizing v2 with
  | zero =>
    intro l
    apply recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w _ ⟨rfl,hw⟩
    rw [use_queue]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun _ => readVar hw ?_) (fun e => False.elim (e rfl))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | succ n ih =>
    rw [use_queue_side] at h
    obtain ⟨⟨⟨⟨⟨_,h2⟩,h1⟩,le⟩,hr⟩,ht⟩ := h
    let q := snoc v2 (Once n)
    let q' := snoc q (Once n)
    intro l
    apply recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w _ ⟨rfl,hw⟩
    rw [use_queue]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun e => False.elim (Nat.succ_ne_zero n e)) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro _
    refine Eval_Arrow _ _ _ _ _ _ (tail q')
      (Eval_Arrow _ _ use_queue _ _ _ n (readVar (ih _ hr) ?_) (Eval_Eq _ _ NUM n (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le)))
      (Eval_Eq _ _ _ (tail q') (Eval_Arrow _ _ tail _ _ _ q' (readVar (queueTail NUM q' ht) ?_)
        (Eval_Eq _ _ _ q' (Eval_Arrow _ _ _ _ _ _ (Once n)
          (Eval_Arrow _ _ snoc _ _ _ q (readVar (queueSnoc NUM q (Once n) h2) ?_)
            (Eval_Eq _ _ _ q (Eval_Arrow _ _ _ _ _ _ (Once n)
              (Eval_Arrow _ _ snoc _ _ _ v2 (readVar (queueSnoc NUM v2 (Once n) h1) ?_)
                (Eval_Eq _ _ _ v2 (readVar hw ?_)))
              (Eval_Eq _ _ (BENCHMARK_TIMES_TYPE NUM) (Once n)
              (con1 (t := TypeStamp (mlit "Once") 6 0) (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le) ?_ (fun _ g => ⟨_,rfl,g⟩))))))
          (Eval_Eq _ _ (BENCHMARK_TIMES_TYPE NUM) (Once n)
              (con1 (t := TypeStamp (mlit "Once") 6 0) (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le) ?_ (fun _ g => ⟨_,rfl,g⟩)))))))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: PRECONDITION (use_heap_side v8 v7) ⊢
  (Eq NUM v8 ⟶ Eq (BENCHMARK_HEAP_TYPE NUM) v7 ⟶ BENCHMARK_HEAP_TYPE NUM) use_heap use_heap_v -/
theorem use_heap_v_thm (v8 : Nat) (v7 : heap Nat) :
    PRECONDITION (use_heap_side v8 v7) →
    Arrow (ml_translator.Eq NUM v8) (Arrow (ml_translator.Eq (BENCHMARK_HEAP_TYPE NUM) v7)
      (BENCHMARK_HEAP_TYPE NUM)) use_heap use_heap_v := by
  intro h
  unfold PRECONDITION at h
  induction v8 generalizing v7 with
  | zero =>
    intro l
    apply recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w _ ⟨rfl,hw⟩
    rw [use_heap]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun _ => readVar hw ?_) (fun e => False.elim (e rfl))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | succ n ih =>
    rw [use_heap_side] at h
    obtain ⟨⟨⟨_,le⟩,hr⟩,hd⟩ := h
    let key := fun x : Nat => x
    let lt := fun x y : Nat => x < y
    let t := insert key lt (n+400000) v7
    let t' := insert key lt n (delete_min t)
    intro l
    apply recAt
    rintro u ⟨rfl,hu⟩
    apply Eval_Fun
    rintro w _ ⟨rfl,hw⟩
    rw [use_heap]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun e => False.elim (Nat.succ_ne_zero n e)) ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    intro _
    refine Eval_Arrow _ _ _ _ _ _ t'
      (Eval_Arrow _ _ use_heap _ _ _ n (readVar (ih _ hr) ?_) (Eval_Eq _ _ NUM n (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le)))
      (Eval_Eq _ _ _ t' (Eval_Arrow _ _ _ _ _ _ (delete_min t)
        (Eval_Arrow _ _ _ _ _ _ n (Eval_Arrow _ _ _ _ _ _ lt
          (Eval_Arrow _ _ insert _ _ _ key (readVar (heapInsert NUM NUM) ?_)
            (Eval_Fun _ _ _ _ _ _ (fun u _ g => readVar g (by apply hit))))
          (Eval_Fun _ _ _ _ _ _ (fun u x g => Eval_Fun _ _ _ _ _ _ (fun v y f =>
            Eval_NUM_LESS _ _ _ x y (readVar g (by repeat (first | apply hit | apply skip; · apply litNe; decide))) (readVar f (by apply hit)))))) (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le))
        (Eval_Arrow _ _ delete_min _ _ _ t (readVar (earlyDelete NUM t hd) ?_)
          (Eval_Eq _ _ _ t (Eval_Arrow _ _ _ _ _ _ v7
            (Eval_Arrow _ _ _ _ _ _ (n+400000) (Eval_Arrow _ _ _ _ _ _ lt
          (Eval_Arrow _ _ insert _ _ _ key (readVar (heapInsert NUM NUM) ?_)
            (Eval_Fun _ _ _ _ _ _ (fun u _ g => readVar g (by apply hit))))
          (Eval_Fun _ _ _ _ _ _ (fun u x g => Eval_Fun _ _ _ _ _ _ (fun v y f =>
            Eval_NUM_LESS _ _ _ x y (readVar g (by repeat (first | apply hit | apply skip; · apply litNe; decide))) (readVar f (by apply hit))))))
              (Eval_NUM_ADD _ _ _ n 400000 (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hu ?_) (Eval_Val_NUM _ 1) le) (Eval_Val_NUM _ 400000))) (readVar hw ?_))))))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: PRECONDITION (tail_side v) ⊢
  (Eq (BENCHMARK_QUEUE_TYPE a) v ⟶ BENCHMARK_QUEUE_TYPE a) tail tail_v -/
theorem tail_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (tail_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0) (BENCHMARK_QUEUE_TYPE a) tail tail_v := by
  exact queueTail a v0

/- HOL4: PRECONDITION (snoc_1_side v v11) ⊢
  (Eq (BENCHMARK_QUEUE_TYPE a) v ⟶ Eq (BENCHMARK_TIMES_TYPE a) v11 ⟶ BENCHMARK_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm {α : Type} (a : α → v → Prop) (v0 : queue α) (v11 : times α) :
    PRECONDITION (snoc_1_side v0 v11) →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0)
      (Arrow (ml_translator.Eq (BENCHMARK_TIMES_TYPE a) v11) (BENCHMARK_QUEUE_TYPE a))
      snoc snoc_1_v := by
  exact queueSnoc a v0 v11

-- Without this local attribute the elaborator evaluates the loop of `run_queue` and overflows its stack.
attribute [local irreducible] run_queue

/- HOL4: BENCHMARK_TIMES_TYPE NUM run_queue run_queue_v -/
theorem run_queue_v_thm : BENCHMARK_TIMES_TYPE NUM run_queue run_queue_v := by
  unfold run_queue_v
  generalize run_queue = t
  induction t with
  | Once x => exact ⟨_,rfl,rfl⟩
  | Twice t u ih jh => exact ⟨_,_,rfl,ih,jh⟩

/- HOL4: NUM run_heap run_heap_v -/
theorem run_heap_v_thm : NUM run_heap run_heap_v := by
  rfl

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ BENCHMARK_HEAP_TYPE a ⟶ PAIR_TYPE (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a))
  partition partition_1_v -/
theorem partition_1_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (BENCHMARK_HEAP_TYPE a)
        (PAIR_TYPE (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a)))))
      partition partition_1_v := by
  exact partitionArrow a b

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ BENCHMARK_HEAP_TYPE a ⟶ BENCHMARK_HEAP_TYPE a ⟶ BENCHMARK_HEAP_TYPE a) merge merge_v -/
theorem merge_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (BENCHMARK_HEAP_TYPE a) (Arrow (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a))))
      merge merge_v := by
  let H := BENCHMARK_HEAP_TYPE a
  let G := Arrow b (Arrow b BOOL)
  let sz := heap_size (α := α) (fun _ => 0)
  have loop : ∀ k l r, sz l + sz r < k →
      Arrow (Arrow a b) (Arrow G (Arrow (ml_translator.Eq H l) (Arrow (ml_translator.Eq H r) H)))
        merge merge_v := by
    intro k
    induction k with
    | zero => intro l r h; omega
    | succ k ih =>
      intro l r h f
      apply recAt
      intro vf hf
      apply Eval_Fun
      intro vg g hg
      apply Eval_Fun
      rintro vl _ ⟨rfl,hl⟩
      apply Eval_Fun
      rintro vr _ ⟨rfl,hr⟩
      cases l with
      | Empty =>
        change BENCHMARK_HEAP_TYPE a Empty vl at hl
        rw [BENCHMARK_HEAP_TYPE] at hl
        subst vl
        rw [merge]
        refine earlyEmpty ?_ ?_ ?_ (readVar hr ?_)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      | Tree l x m =>
        change BENCHMARK_HEAP_TYPE a (Tree l x m) vl at hl
        obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hl
        rw [merge]
        refine earlyTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_
          (by simp +decide [ALL_DISTINCT,litEq]) ?_
        all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
        refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ r
          (Eval_Arrow _ _ _ _ _ _ x (Eval_Arrow _ _ _ _ _ _ g
            (Eval_Arrow _ _ partition _ _ _ f (readVar (partitionArrow a b) ?_) (readVar hf ?_))
            (readVar hg ?_)) (readVar hi ?_)) (readVar hr ?_)) ?_
        all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
        intro z hz
        refine pairMatch (readVar hz ?_) (by apply litNe; decide) ?_
        · apply hit
        intro v w hv hw
        let p := partition f g x r
        have hp : sz p.1 + sz p.2 = sz r := benchmark.Aux.partition_size f g x r
        have hs : sz (Tree l x m) = 1 + (sz l + (0 + sz m)) := by simp [sz,heap_size] <;> omega
        have il := ih p.1 l (by omega)
        have ir := ih p.2 m (by omega)
        rw [show partition f g x r = (p.1,p.2) from rfl]
        refine heapCon
          (Eval_Arrow _ _ _ _ _ _ l (Eval_Arrow _ _ _ _ _ _ p.1
            (Eval_Arrow _ _ _ _ _ _ g (Eval_Arrow _ _ merge _ _ _ f (readVar il ?_) (readVar hf ?_))
              (readVar hg ?_)) (Eval_Eq _ _ H p.1 (readVar hv ?_))) (Eval_Eq _ _ H l (readVar hu ?_)))
          (readVar hi ?_)
          (Eval_Arrow _ _ _ _ _ _ m (Eval_Arrow _ _ _ _ _ _ p.2
            (Eval_Arrow _ _ _ _ _ _ g (Eval_Arrow _ _ merge _ _ _ f (readVar ir ?_) (readVar hf ?_))
              (readVar hg ?_)) (Eval_Eq _ _ H p.2 (readVar hw ?_))) (Eval_Eq _ _ H m (readVar hj ?_))) ?_
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  have left (l : heap α) : Arrow (Arrow a b) (Arrow G
      (Arrow (ml_translator.Eq H l) (Arrow H H))) merge merge_v := by
    let R := fun r => Arrow (ml_translator.Eq H r) H
    apply mapArrow (collect (R := fun r => Arrow G (Arrow (ml_translator.Eq H l) (R r)))
      (fun r => loop _ l r (Nat.lt_succ_self _)))
    intro _ _ h
    apply mapArrow (collect (R := fun r => Arrow (ml_translator.Eq H l) (R r)) h)
    intro _ _ h'
    apply mapArrow (collect (R := R) h')
    intro _ _ h''
    exact unrestricted h''
  apply mapArrow (collect (R := fun l => Arrow G (Arrow (ml_translator.Eq H l) (Arrow H H))) left)
  intro _ _ h
  apply mapArrow (collect (R := fun l => Arrow (ml_translator.Eq H l) (Arrow H H)) h)
  intro _ _ h'
  exact unrestricted h'

/- HOL4: (BENCHMARK_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
end benchmark

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog
open ml_translator hiding Eq And
variable {env : sem_env v} {Q : v → Prop}

theorem benchEmpty {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 9 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 9 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Empty") 9 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem onShallow {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 : v}
    (h0 : nsLookup env.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0))
    (h1 : nsLookup env.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Shallow") 8 0)) [x0]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(s00,x0)]) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Shallow"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Deep"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem benchTree {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring} {x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 9 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 9 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Tree") 9 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

theorem onDeep {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0))
    (h1 : nsLookup env.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Deep") 8 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Shallow"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Deep"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

theorem benchZero {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Zero") 7 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, same_type, same_ctor]

theorem benchOne {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring} {x : v}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "One") 7 1)) [x]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(i,x)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, ho, same_type, same_ctor, LENGTH]

theorem benchTwo {e d f : exp} {id : «namespace».id modN varN}
    {i j k : mlstring} {x y : v}
    (hz : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (ho : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (ht : nsLookup env.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Two") 7 2)) [x,y]))
    (ne : k ≠ j)
    (h : Eval {env with v := nsAppend (alist_to_ns [(k,y),(j,x)]) env.v} f Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar i], d),
      (Pcon (some (Short (mlit "Two"))) [Pvar j,Pvar k], f)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hz, ho, ht, same_type, same_ctor, LENGTH]
  · intro n
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hz, ho, ht, ne, same_type, same_ctor, LENGTH]

end Aux.M7PartB

namespace benchmark
open HOL mlstring ast «namespace» semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem is_empty_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (BENCHMARK_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  apply closure
  intro q w hw
  cases q with
  | Shallow x =>
    obtain ⟨u,rfl,hu⟩ := hw
    refine onShallow (x0 := u) ?_ ?_ ?_ ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases x with
    | Zero =>
      rw [BENCHMARK_DIGIT_TYPE] at hu
      subst u
      refine benchZero ?_ ?_ ?_ ?_ (Eval_Val_BOOL_T _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | One x =>
      obtain ⟨z,rfl,hz⟩ := hu
      refine benchOne (x := z) ?_ ?_ ?_ ?_ (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Two x y =>
      obtain ⟨z,t,rfl,hz,ht⟩ := hu
      refine benchTwo (x := z) (y := t) ?_ ?_ ?_ ?_ (by apply litNe; decide) (Eval_Val_BOOL_F _)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | Deep x y z =>
    obtain ⟨u,i,j,rfl,_⟩ := hw
    refine onDeep (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq]) (Eval_Val_BOOL_F _)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (BENCHMARK_HEAP_TYPE a ⟶ BOOL) is_empty' is_empty'_v -/
theorem is_empty'_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (BENCHMARK_HEAP_TYPE a) BOOL is_empty' is_empty'_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env benchmark_env_10 init_env).c (Short (mlit "Empty")) =
      some (0, TypeStamp (mlit "Empty") 9 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env benchmark_env_10 init_env).c (Short (mlit "Tree")) =
      some (3, TypeStamp (mlit "Tree") 9 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | Empty =>
    rw [BENCHMARK_HEAP_TYPE] at hw
    subst w
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_T _
  | Tree l y r =>
    obtain ⟨u,yv,z,rfl,_⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_F _

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ BENCHMARK_HEAP_TYPE a ⟶ BENCHMARK_HEAP_TYPE a) insert insert_v -/
theorem insert_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (BENCHMARK_HEAP_TYPE a) (BENCHMARK_HEAP_TYPE a)))) insert insert_v := by
  exact heapInsert a b

/- HOL4: PRECONDITION (head_side v) ⊢
  (Eq (BENCHMARK_QUEUE_TYPE a) v ⟶ BENCHMARK_TIMES_TYPE a) head head_v -/
theorem head_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : queue α) :
    PRECONDITION (head_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_QUEUE_TYPE a) v0) (BENCHMARK_TIMES_TYPE a) head head_v := by
  rintro ⟨h,_⟩
  apply closure
  rintro q w ⟨e,hw⟩
  subst q
  rcases h with ⟨x,rfl⟩ | ⟨r,m,x,rfl⟩ | ⟨r,m,y,x,rfl⟩
  · obtain ⟨u,rfl,hu⟩ := hw
    obtain ⟨z,rfl,hz⟩ := hu
    refine onShallow (x0 := Conv (some (TypeStamp (mlit "One") 7 1)) [z]) ?_ ?_ ?_
      (benchOne (x := z) ?_ ?_ ?_ ?_ (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · obtain ⟨u,i,j,rfl,hu,_⟩ := hw
    obtain ⟨z,rfl,hz⟩ := hu
    refine onDeep (x0 := Conv (some (TypeStamp (mlit "One") 7 1)) [z]) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (benchOne (x := z) ?_ ?_ ?_ ?_ (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  · obtain ⟨u,i,j,rfl,hu,_⟩ := hw
    obtain ⟨z,t,rfl,hz,ht⟩ := hu
    refine onDeep (x0 := Conv (some (TypeStamp (mlit "Two") 7 2)) [z,t]) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (benchTwo (x := z) (y := t) ?_ ?_ ?_ ?_ (by apply litNe; decide) (readVar hz ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: PRECONDITION (find_min_side v) ⊢
  (Eq (BENCHMARK_HEAP_TYPE a) v ⟶ a) find_min find_min_v -/
theorem find_min_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v0 : heap α) :
    PRECONDITION (find_min_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_HEAP_TYPE a) v0) a find_min find_min_v := by
  intro h
  induction v0 with
  | Empty => simp [PRECONDITION,find_min_side] at h
  | Tree l x r ih _ =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine benchTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    cases l with
    | Empty =>
      rw [BENCHMARK_HEAP_TYPE] at hu
      subst u
      rw [find_min]
      refine benchEmpty ?_ ?_ ?_ (readVar hi ?_)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | Tree l' y r' =>
      obtain ⟨p,q,t,rfl,hp,hq,ht⟩ := hu
      rw [find_min]
      refine benchTree (x0 := p) (x1 := q) (x2 := t) ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
        (Eval_Arrow _ _ find_min _ _ _ (Tree l' y r') (readVar (ih h.2) ?_)
          (Eval_Eq _ _ _ _ (con3 (t := TypeStamp (mlit "Tree") 9 1)
            (readVar hp ?_) (readVar hq ?_) (readVar ht ?_) ?_
            (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩))))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: BENCHMARK_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm {α : Type} (a : α → v → Prop) : BENCHMARK_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,rfl,rfl⟩

/- HOL4: BENCHMARK_HEAP_TYPE a empty' empty'_v -/
theorem empty'_v_thm {α : Type} (a : α → v → Prop) : BENCHMARK_HEAP_TYPE a empty' empty'_v := by
  rfl

/- HOL4: PRECONDITION (delete_min_side v) ⊢
  (Eq (BENCHMARK_HEAP_TYPE a) v ⟶ BENCHMARK_HEAP_TYPE a) delete_min delete_min_v -/
theorem delete_min_v_thm {α : Type} (a : α → v → Prop) (v0 : heap α) :
    PRECONDITION (delete_min_side v0) →
    Arrow (ml_translator.Eq (BENCHMARK_HEAP_TYPE a) v0) (BENCHMARK_HEAP_TYPE a)
      delete_min delete_min_v := by
  intro h
  induction v0 using delete_min.induct with
  | case4 => simp [PRECONDITION,delete_min_side] at h
  | case1 x b =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    rw [BENCHMARK_HEAP_TYPE] at hu
    subst u
    rw [delete_min]
    refine benchTree (x0 := Conv (some (TypeStamp (mlit "Empty") 9 0)) []) (x1 := i) (x2 := j)
      ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (benchEmpty ?_ ?_ ?_ (readVar hj ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | case2 x b y c =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine benchTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨q,r,t,rfl,hq,hr,ht⟩ := hu
    rw [BENCHMARK_HEAP_TYPE] at hq
    subst q
    rw [delete_min]
    refine benchTree (x0 := Conv (some (TypeStamp (mlit "Empty") 9 0)) []) (x1 := r) (x2 := t)
      ?_ ?_ ?_ (by simp +decide [ALL_DISTINCT,litEq])
      (benchEmpty ?_ ?_ ?_ (con3 (t := TypeStamp (mlit "Tree") 9 1)
        (readVar ht ?_) (readVar hi ?_) (readVar hj ?_) ?_
        (fun l m n hl hm hn => ⟨l,m,n,rfl,hl,hm,hn⟩)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | case3 l m n x b y c ih =>
    intro p
    apply recAt
    rintro w ⟨e,hw⟩
    subst p
    obtain ⟨u,i,j,rfl,hu,hi,hj⟩ := hw
    refine benchTree (x0 := u) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨q,r,t,rfl,hq,hr,ht⟩ := hu
    refine benchTree (x0 := q) (x1 := r) (x2 := t) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq]) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    obtain ⟨o,s,z,rfl,ho,hs,hz⟩ := hq
    rw [delete_min]
    refine benchTree (x0 := o) (x1 := s) (x2 := z) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,litEq])
      (con3 (t := TypeStamp (mlit "Tree") 9 1)
        (Eval_Arrow _ _ delete_min _ _ _ (Tree l m n) (readVar (ih h.2) ?_)
          (Eval_Eq _ _ _ _ (con3 (t := TypeStamp (mlit "Tree") 9 1)
            (readVar ho ?_) (readVar hs ?_) (readVar hz ?_) ?_
            (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩))))
        (readVar hr ?_)
        (con3 (Q := BENCHMARK_HEAP_TYPE a (Tree b y c)) (t := TypeStamp (mlit "Tree") 9 1)
          (readVar ht ?_) (readVar hi ?_) (readVar hj ?_) ?_
          (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩)) ?_
        (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end benchmark

