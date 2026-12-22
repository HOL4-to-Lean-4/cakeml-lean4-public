-- Translation of CakeML `translator/okasaki-examples/ImplicitQueueScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace ImplicitQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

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
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by intro α x; cases x <;> rfl⟩⟩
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
/- HOL4: (∀x. exps (Once x) = [x]) ∧ ∀t1 t2. exps (Twice t1 t2) = exps t1 ++ exps t2 -/
def exps : times α → List α
  | .Once x => [x]
  | .Twice t1 t2 => (exps t1) ++ (exps t2)
/- HOL4: digits Zero = [] ∧ (∀x. digits (One x) = exps x) ∧ ∀x y. digits (Two x y) = exps x ++ exps y -/
def digits : digit α → List α
  | .Zero => []
  | .One x => exps x
  | .Two x y => (exps x) ++ (exps y)
/- HOL4: (∀x. flatten (Shallow x) = digits x) ∧ ∀d1 t d2. flatten (Deep d1 t d2) = digits d1 ++ flatten t ++ digits d2 -/
def flatten : queue α → List α
  | .Shallow x => digits x
  | .Deep d1 t d2 => ((digits d1) ++ (flatten t)) ++ (digits d2)
/- HOL4: only_digits Zero = [] ∧ (∀x. only_digits (One x) = [x]) ∧ ∀x y. only_digits (Two x y) = [x; y] -/
def only_digits : digit α → List (times α)
  | .Zero => []
  | .One x => [x]
  | .Two x y => [x, y]
/- HOL4: (∀n x. depth n (Once x) ⇔ n = 0) ∧ ∀n t1 t2. depth n (Twice t1 t2) ⇔ n ≠ 0 ∧ depth (n − 1) t1 ∧ depth (n − 1) t2 -/
def depth : Nat → times α → Prop
  | n, .Once x => n = 0
  | n, .Twice t1 t2 => (n ≠ 0) ∧ ((depth (n - 1) t1) ∧ (depth (n - 1) t2))
/- HOL4: ∀n d. ddepth n d ⇔ EVERY (λd. depth n d) (only_digits d) -/
def ddepth (n : Nat) (d : digit α) : Prop :=
  EVERY (fun d => depth n d) (only_digits d)
/- HOL4: (two (Two v0 v1) ⇔ T) ∧ (two Zero ⇔ F) ∧ (two (One v) ⇔ F) -/
def two : digit α → Prop
  | .Two v0 v1 => True
  | .Zero => False
  | .One v => False
/- HOL4: (∀n x. queue_ok n (Shallow x) ⇔ ¬two x ∧ ddepth n x) ∧
  ∀n x1 t x2. queue_ok n (Deep x1 t x2) ⇔ x1 ≠ Zero ∧ queue_ok (n + 1) t ∧ ¬two x2 ∧ ddepth n x1 ∧ ddepth n x2 -/
def queue_ok : Nat → queue α → Prop
  | n, .Shallow x => (¬ (two x)) ∧ (ddepth n x)
  | n, .Deep x1 t x2 => (x1 ≠ Zero) ∧ ((queue_ok (n + 1) t) ∧ ((¬ (two x2)) ∧ ((ddepth n x1) ∧ (ddepth n x2))))
/- HOL4: ∀q t. queue_inv q t ⇔ queue_ok 0 t ∧ q = flatten t -/
def queue_inv (q : List α) (t : queue α) : Prop :=
  (queue_ok 0 t) ∧ (q = (flatten t))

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

/- HOL4: (∀t_'a_v a. IMPLICITQUEUE_TIMES_v t_'a_v (Once a) = Conv (SOME (TypeStamp «Once» 6 0)) [t_'a_v a]) ∧
  ∀t_'a_v t t0.
    IMPLICITQUEUE_TIMES_v t_'a_v (Twice t t0) =
    Conv (SOME (TypeStamp «Twice» 6 1)) [IMPLICITQUEUE_TIMES_v t_'a_v t; IMPLICITQUEUE_TIMES_v t_'a_v t0] -/
def IMPLICITQUEUE_TIMES_v (t_'a_v : α → v) : times α → v
  | .Once a => Conv (some (TypeStamp (mlit "Once") 6 0)) [t_'a_v a]
  | .Twice t t0 => Conv (some (TypeStamp (mlit "Twice") 6 1)) [IMPLICITQUEUE_TIMES_v t_'a_v t, IMPLICITQUEUE_TIMES_v t_'a_v t0]
/- HOL4: (∀a x_1_x1_1_ v.
     IMPLICITQUEUE_TIMES_TYPE a (Once x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Once» 6 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ v.
    IMPLICITQUEUE_TIMES_TYPE a (Twice x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Twice» 6 1)) [v1_1; v1_2] ∧ IMPLICITQUEUE_TIMES_TYPE a x_3_x2_1_ v1_1 ∧
      IMPLICITQUEUE_TIMES_TYPE a x_2_x2_2_ v1_2 -/
def IMPLICITQUEUE_TIMES_TYPE (a : α → v → Prop) : times α → v → Prop
  | .Once x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Once") 6 0)) [v2_1])) ∧ (a x_1_x1_1_ v2_1)
  | .Twice x_3_x2_1_ x_2_x2_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Twice") 6 1)) [v1_1, v1_2])) ∧ ((IMPLICITQUEUE_TIMES_TYPE a x_3_x2_1_ v1_1) ∧ (IMPLICITQUEUE_TIMES_TYPE a x_2_x2_2_ v1_2))
/- HOL4: (∀t_'a_v. IMPLICITQUEUE_DIGIT_v t_'a_v Zero = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  (∀t_'a_v t. IMPLICITQUEUE_DIGIT_v t_'a_v (One t) = Conv (SOME (TypeStamp «One» 7 1)) [IMPLICITQUEUE_TIMES_v t_'a_v t]) ∧
  ∀t_'a_v t t0.
    IMPLICITQUEUE_DIGIT_v t_'a_v (Two t t0) =
    Conv (SOME (TypeStamp «Two» 7 2)) [IMPLICITQUEUE_TIMES_v t_'a_v t; IMPLICITQUEUE_TIMES_v t_'a_v t0] -/
def IMPLICITQUEUE_DIGIT_v (t_'a_v : α → v) : digit α → v
  | .Zero => Conv (some (TypeStamp (mlit "Zero") 7 0)) []
  | .One t => Conv (some (TypeStamp (mlit "One") 7 1)) [IMPLICITQUEUE_TIMES_v t_'a_v t]
  | .Two t t0 => Conv (some (TypeStamp (mlit "Two") 7 2)) [IMPLICITQUEUE_TIMES_v t_'a_v t, IMPLICITQUEUE_TIMES_v t_'a_v t0]
/- HOL4: (∀a v. IMPLICITQUEUE_DIGIT_TYPE a Zero v ⇔ v = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  (∀a x_1_x2_1_ v.
     IMPLICITQUEUE_DIGIT_TYPE a (One x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «One» 7 1)) [v2_1] ∧ IMPLICITQUEUE_TIMES_TYPE a x_1_x2_1_ v2_1) ∧
  ∀a x_3_x3_1_ x_2_x3_2_ v.
    IMPLICITQUEUE_DIGIT_TYPE a (Two x_3_x3_1_ x_2_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Two» 7 2)) [v1_1; v1_2] ∧ IMPLICITQUEUE_TIMES_TYPE a x_3_x3_1_ v1_1 ∧
      IMPLICITQUEUE_TIMES_TYPE a x_2_x3_2_ v1_2 -/
def IMPLICITQUEUE_DIGIT_TYPE (a : α → v → Prop) : digit α → v → Prop
  | .Zero, v => v = (Conv (some (TypeStamp (mlit "Zero") 7 0)) [])
  | .One x_1_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "One") 7 1)) [v2_1])) ∧ (IMPLICITQUEUE_TIMES_TYPE a x_1_x2_1_ v2_1)
  | .Two x_3_x3_1_ x_2_x3_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Two") 7 2)) [v1_1, v1_2])) ∧ ((IMPLICITQUEUE_TIMES_TYPE a x_3_x3_1_ v1_1) ∧ (IMPLICITQUEUE_TIMES_TYPE a x_2_x3_2_ v1_2))
/- HOL4: (∀t_'a_v d.
     IMPLICITQUEUE_QUEUE_v t_'a_v (Shallow d) = Conv (SOME (TypeStamp «Shallow» 8 0)) [IMPLICITQUEUE_DIGIT_v t_'a_v d]) ∧
  ∀t_'a_v d0 q d.
    IMPLICITQUEUE_QUEUE_v t_'a_v (Deep d0 q d) =
    Conv (SOME (TypeStamp «Deep» 8 1))
      [IMPLICITQUEUE_DIGIT_v t_'a_v d0; IMPLICITQUEUE_QUEUE_v t_'a_v q; IMPLICITQUEUE_DIGIT_v t_'a_v d] -/
def IMPLICITQUEUE_QUEUE_v (t_'a_v : α → v) : queue α → v
  | .Shallow d => Conv (some (TypeStamp (mlit "Shallow") 8 0)) [IMPLICITQUEUE_DIGIT_v t_'a_v d]
  | .Deep d0 q d => Conv (some (TypeStamp (mlit "Deep") 8 1)) [IMPLICITQUEUE_DIGIT_v t_'a_v d0, IMPLICITQUEUE_QUEUE_v t_'a_v q, IMPLICITQUEUE_DIGIT_v t_'a_v d]
/- HOL4: (∀a x_1_x1_1_ v.
     IMPLICITQUEUE_QUEUE_TYPE a (Shallow x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Shallow» 8 0)) [v2_1] ∧ IMPLICITQUEUE_DIGIT_TYPE a x_1_x1_1_ v2_1) ∧
  ∀a x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
    IMPLICITQUEUE_QUEUE_TYPE a (Deep x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Deep» 8 1)) [v1_1; v1_2; v1_3] ∧ IMPLICITQUEUE_DIGIT_TYPE a x_4_x2_1_ v1_1 ∧
      IMPLICITQUEUE_QUEUE_TYPE a x_3_x2_2_ v1_2 ∧ IMPLICITQUEUE_DIGIT_TYPE a x_2_x2_3_ v1_3 -/
def IMPLICITQUEUE_QUEUE_TYPE (a : α → v → Prop) : queue α → v → Prop
  | .Shallow x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Shallow") 8 0)) [v2_1])) ∧ (IMPLICITQUEUE_DIGIT_TYPE a x_1_x1_1_ v2_1)
  | .Deep x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Deep") 8 1)) [v1_1, v1_2, v1_3])) ∧ ((IMPLICITQUEUE_DIGIT_TYPE a x_4_x2_1_ v1_1) ∧ ((IMPLICITQUEUE_QUEUE_TYPE a x_3_x2_2_ v1_2) ∧ (IMPLICITQUEUE_DIGIT_TYPE a x_2_x2_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem IMPLICITQUEUE_QUEUE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := IMPLICITQUEUE_QUEUE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: ImplicitQueue_env =
  write_cons «Twice» (2,TypeStamp «Twice» 6 1) (write_cons «Once» (1,TypeStamp «Once» 6 0) ListProg_env_81) -/
def ImplicitQueue_env : sem_env v :=
  write_cons (mlit "Twice") (2, TypeStamp (mlit "Twice") 6 1) (write_cons (mlit "Once") (1, TypeStamp (mlit "Once") 6 0) ListProg_env_81)
/- HOL4: ImplicitQueue_env_0 =
  write_cons «Two» (2,TypeStamp «Two» 7 2)
    (write_cons «One» (1,TypeStamp «One» 7 1) (write_cons «Zero» (0,TypeStamp «Zero» 7 0) ImplicitQueue_env)) -/
def ImplicitQueue_env_0 : sem_env v :=
  write_cons (mlit "Two") (2, TypeStamp (mlit "Two") 7 2) (write_cons (mlit "One") (1, TypeStamp (mlit "One") 7 1) (write_cons (mlit "Zero") (0, TypeStamp (mlit "Zero") 7 0) ImplicitQueue_env))
/- HOL4: ImplicitQueue_env_1 =
  write_cons «Deep» (3,TypeStamp «Deep» 8 1) (write_cons «Shallow» (1,TypeStamp «Shallow» 8 0) ImplicitQueue_env_0) -/
def ImplicitQueue_env_1 : sem_env v :=
  write_cons (mlit "Deep") (3, TypeStamp (mlit "Deep") 8 1) (write_cons (mlit "Shallow") (1, TypeStamp (mlit "Shallow") 8 0) ImplicitQueue_env_0)
/- HOL4: ImplicitQueue_env_2 = write «empty» empty_v ImplicitQueue_env_1 -/
def ImplicitQueue_env_2 : sem_env v :=
  write (mlit "empty") empty_v ImplicitQueue_env_1
/- HOL4: is_empty_v =
  Closure (merge_env ImplicitQueue_env_2 init_env) «v8»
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
  Closure (merge_env ImplicitQueue_env_2 init_env) (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: ImplicitQueue_env_3 = write «is_empty» is_empty_v ImplicitQueue_env_2 -/
def ImplicitQueue_env_3 : sem_env v :=
  write (mlit "is_empty") is_empty_v ImplicitQueue_env_2
/- HOL4: snoc_1_v =
  Recclosure (merge_env ImplicitQueue_env_3 init_env)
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
  Recclosure (merge_env ImplicitQueue_env_3 init_env) [((mlit "snoc_1"), (mlit "v"), ast.Fun (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "Shallow"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "Two"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "empty")), ast.Con (some (Short (mlit "Zero"))) []]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "Deep"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v11"))]]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v5")], ast.Con (some (Short (mlit "Deep"))) [ast.Var (Short (mlit "v10")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "snoc_1")), ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "Twice"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v11"))]], ast.Con (some (Short (mlit "Zero"))) []]), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))])]))] (mlit "snoc_1")
/- HOL4: ImplicitQueue_env_4 = write «snoc_1» snoc_1_v ImplicitQueue_env_3 -/
def ImplicitQueue_env_4 : sem_env v :=
  write (mlit "snoc_1") snoc_1_v ImplicitQueue_env_3
/- HOL4: head_v =
  Closure (merge_env ImplicitQueue_env_4 init_env) «v»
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
  Closure (merge_env ImplicitQueue_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v5")], ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Var (Short (mlit "v7")))])])
/- HOL4: ImplicitQueue_env_5 = write «head» head_v ImplicitQueue_env_4 -/
def ImplicitQueue_env_5 : sem_env v :=
  write (mlit "head") head_v ImplicitQueue_env_4
/- HOL4: tail_v =
  Recclosure (merge_env ImplicitQueue_env_5 init_env)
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
  Recclosure (merge_env ImplicitQueue_env_5 init_env) [((mlit "tail"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Shallow"))) [ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "empty"))), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]), (ast.Pcon (some (Short (mlit "Deep"))) [ast.Pvar (mlit "v13"), ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v8")], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "is_empty")), ast.Var (Short (mlit "v12"))]) (ast.Con (some (Short (mlit "Shallow"))) [ast.Var (Short (mlit "v11"))]) (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "head")), ast.Var (Short (mlit "v12"))]) [(ast.Pcon (some (Short (mlit "Once"))) [ast.Pvar (mlit "v5")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Twice"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "Two"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.Var (Short (mlit "tail")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v11"))])])), (ast.Pcon (some (Short (mlit "Two"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Con (some (Short (mlit "Deep"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11"))])])])] (mlit "tail")
/- HOL4: ImplicitQueue_env_6 = write «tail» tail_v ImplicitQueue_env_5 -/
def ImplicitQueue_env_6 : sem_env v :=
  write (mlit "tail") tail_v ImplicitQueue_env_5
/- HOL4: ∀ffi po.
    ImplicitQueue_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ImplicitQueue_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    ImplicitQueue_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ImplicitQueue_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    ImplicitQueue_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ImplicitQueue_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    ImplicitQueue_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ImplicitQueue_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 9, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_is_empty_code : ast.exp
  temp_head_code : ast.exp
  temp_empty_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: ImplicitQueue$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: ImplicitQueue$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: ImplicitQueue$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code

/- HOL4: queue_inv [] empty -/
theorem empty_thm : queue_inv ([] : List α) empty := by
  simp [empty, queue_inv, is_empty, queue_ok, ddepth, two, flatten, digits, EVERY,only_digits]

/- HOL4: !e. ~(exps e = []) -/
theorem exps_NOT_NIL : ∀ e : times α, ¬ (exps e = []) := by
  intro e
  induction e <;> simp_all [exps]

/- HOL4: !xs q. queue_inv xs q ==> (is_empty q = (xs = [])) -/
theorem is_empty_thm : ∀ (xs : List α) (q : queue α), queue_inv xs q → (is_empty q ↔ (xs = [])) := by
  rintro xs q ⟨ok,rfl⟩
  cases q with
  | Shallow d => cases d <;> simp_all [is_empty, flatten, digits, exps_NOT_NIL, queue_ok,two]
  | Deep f m r => cases f <;> simp_all [is_empty, flatten, digits, exps_NOT_NIL, queue_ok]

/- HOL4: !x y n. queue_ok n x ==> (flatten (snoc x y) = flatten x ++ exps y) -/
theorem flatten_snoc : ∀ (x : queue α) (y : times α) (n : Nat),
    queue_ok n x → flatten (snoc x y) = flatten x ++ exps y := by
  intro q y n
  induction q generalizing y n with
  | Shallow d => cases d <;> simp [queue_ok, two, flatten, digits, snoc, empty, ddepth, only_digits, EVERY, depth]
  | Deep f m r ih =>
    cases r <;> simp [queue_ok, two, flatten, digits, snoc, empty, ddepth, only_digits, EVERY, depth, exps]
    all_goals intros; rw [ih _ (n+1) (by assumption), exps]

/- HOL4: !q y n. queue_ok n q /\ depth n y ==> queue_ok n (snoc q y) -/
theorem queue_ok_snoc : ∀ (q : queue α) (y : times α) (n : Nat),
    queue_ok n q ∧ depth n y → queue_ok n (snoc q y) := by
  intro q y n
  induction q generalizing y n with
  | Shallow d => cases d <;> simp [queue_ok, two, flatten, digits, snoc, empty, ddepth, only_digits, EVERY, depth]
  | Deep f m r ih =>
    cases r <;> simp [queue_ok, two, flatten, digits, snoc, empty, ddepth, only_digits, EVERY, depth, exps]
    all_goals intros; try grind only
    rename_i a _ _ _ _ _
    refine ⟨by assumption,ih _ _ ?_,by assumption⟩
    exact ⟨by assumption,by simp [depth, *]⟩

/- HOL4: !q xs x. queue_inv xs q ==> queue_inv (xs ++ [x]) (snoc q (Once x)) -/
theorem snoc_thm : ∀ (q : queue α) (xs : List α) (x : α),
    queue_inv xs q → queue_inv (xs ++ [x]) (snoc q (Once x)) := by
  rintro q xs x ⟨ok,rfl⟩
  exact ⟨queue_ok_snoc _ _ _ ⟨ok,by simp [depth]⟩, by simpa [exps] using (flatten_snoc q (Once x) 0 ok).symm⟩

/- HOL4: !e. depth 0 e ==> ?x. e = Once x -/
theorem depth_0 : ∀ e : times α, depth 0 e → ∃ x, e = Once x := by
  intro e
  cases e <;> simp [depth]

/- HOL4: !q x xs. queue_inv (x::xs) q ==> (head q = Once x) -/
theorem head_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → head q = Once x := by
  rintro q x xs ⟨ok,h⟩
  have single : ∀ t : times α, depth 0 t → ∀ l, x :: xs = exps t ++ l → t = Once x := by
    intro t ht l he
    obtain ⟨a,rfl⟩ := depth_0 _ ht
    simp [exps] at he
    rw [he.1]
  cases q with
  | Shallow d =>
    cases d <;> simp [queue_ok,two,flatten,digits,ddepth,only_digits,EVERY,head] at *
    exact single _ ok [] (by simpa)
  | Deep f m r =>
    cases f <;> simp [queue_ok,two,flatten,digits,ddepth,only_digits,EVERY,head] at *
    · exact single _ ok.2.2.1 _ h
    · exact single _ ok.2.2.1.1 _ h

/- HOL4: !t n. depth n t ==> (LENGTH (exps t) = 2**n) -/
theorem depth_IMP : ∀ (t : times α) (n : Nat), depth n t → LENGTH (exps t) = 2 ^ n := by
  intro t
  induction t with
  | Once => simp [depth,exps,LENGTH]
  | Twice a b ia ib =>
    intro n h
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      rw [depth] at h
      simp [LENGTH, exps, ia _ h.2.1, ib _ h.2.2, Nat.pow_succ, Nat.mul_two]

/- HOL4: !xs xs2 ys ys2.
      (LENGTH xs = LENGTH ys) /\ (xs ++ xs2 = ys ++ ys2) ==> (xs2 = ys2) -/
theorem LENGTH_EQ_APPEND_EQ : ∀ xs xs2 ys ys2 : List α,
    LENGTH xs = LENGTH ys ∧ xs ++ xs2 = ys ++ ys2 → xs2 = ys2 := by
  rintro xs xs2 ys ys2 ⟨h,e⟩
  have := congrArg (List.drop xs.length) e
  unfold LENGTH at h
  simpa [List.drop_append, h] using this

/- HOL4: !q. is_empty q = (q = Shallow Zero) -/
theorem is_empty_EQ : ∀ q : queue α, is_empty q ↔ (q = Shallow Zero) := by
  intro q
  cases q with
  | Shallow d => cases d <;> simp [is_empty]
  | Deep => simp [is_empty]

/- HOL4: !q n x xs.
      queue_ok n q /\ (exps x ++ xs = flatten q) /\ depth n x ==>
      queue_ok n (tail q) /\ (xs = flatten (tail q)) -/
theorem tail_lemma [Nonempty α] : ∀ (q : queue α) (n : Nat) (x : times α) (xs : List α),
    queue_ok n q ∧ exps x ++ xs = flatten q ∧ depth n x →
    queue_ok n (tail q) ∧ xs = flatten (tail q) := by
  have front : ∀ n (q : queue α), queue_ok n q → ¬ is_empty q →
      depth n (head q) ∧ ∃ l, flatten q = exps (head q) ++ l := by
    intro n q
    cases q with
    | Shallow d =>
      cases d <;> simp [queue_ok,two,ddepth,only_digits,EVERY,is_empty,head,flatten,digits]
    | Deep d m r =>
      cases d <;> simp [queue_ok,ddepth,only_digits,EVERY,head,flatten,digits,List.append_assoc] <;> grind
  intro q
  induction q with
  | Shallow d =>
    rintro n x xs ⟨h,e,hd⟩
    cases d with
    | Zero => simp [flatten,digits,exps_NOT_NIL] at e
    | Two => simp [queue_ok,two] at h
    | One y =>
      have hy : depth n y := h.2.1
      have := LENGTH_EQ_APPEND_EQ (exps x) xs (exps y) []
        ⟨(depth_IMP _ _ hd).trans (depth_IMP _ _ hy).symm,by simpa [flatten,digits] using e⟩
      simp [tail,empty,queue_ok,two,ddepth,only_digits,EVERY,flatten,digits,this]
  | Deep d q r ih =>
    rintro n x xs ⟨⟨ne,hq,hr,hf,dr⟩,e,hd⟩
    cases d with
    | Zero => exact (ne rfl).elim
    | Two y z =>
      have hy : depth n y := hf.1
      have hz : depth n z := hf.2.1
      rw [tail]
      refine ⟨⟨by simp,hq,hr,⟨hz,trivial⟩,dr⟩,?_⟩
      apply LENGTH_EQ_APPEND_EQ (exps x) _ (exps y)
      exact ⟨(depth_IMP _ _ hd).trans (depth_IMP _ _ hy).symm,
        by simpa [flatten,digits,List.append_assoc] using e⟩
    | One y =>
      have hy : depth n y := hf.1
      have eq := LENGTH_EQ_APPEND_EQ (exps x) xs (exps y) (flatten q ++ digits r)
        ⟨(depth_IMP _ _ hd).trans (depth_IMP _ _ hy).symm,
          by simpa [flatten,digits,List.append_assoc] using e⟩
      rw [tail,eq]
      split
      · rename_i h
        rw [(is_empty_EQ _).mp h]
        exact ⟨⟨hr,dr⟩,rfl⟩
      · rename_i h
        obtain ⟨dh,l,hl⟩ := front _ _ hq h
        obtain ⟨ht,et⟩ := ih _ _ _ ⟨hq,hl.symm,dh⟩
        cases he : head q with
        | Once => simp [he,depth] at dh
        | Twice u v =>
          simp [he,depth] at dh
          refine ⟨⟨by simp,ht,hr,⟨dh.1,dh.2,trivial⟩,dr⟩,?_⟩
          rw [hl,he,et]; rfl

/- HOL4: !q x xs. queue_inv (x::xs) q ==> queue_inv xs (tail q) -/
theorem tail_thm [Nonempty α] : ∀ (q : queue α) (x : α) (xs : List α),
    queue_inv (x :: xs) q → queue_inv xs (tail q) := by
  rintro q x xs ⟨ok,e⟩
  exact tail_lemma q 0 (Once x) xs ⟨ok,e,by simp [depth]⟩

end ImplicitQueue

namespace Aux.M7PartD
open ImplicitQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

theorem iqShallow {a : α → v → Prop} {e : sem_env v} {p : ast.exp}
    (h : nsLookup e.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0))
    {x : digit α} (hx : Eval e p (IMPLICITQUEUE_DIGIT_TYPE a x)) :
    Eval e (ast.Con (some (Short (mlit "Shallow"))) [p]) (IMPLICITQUEUE_QUEUE_TYPE a (Shallow x)) := by
  apply Eval_Con _ _ _ [(IMPLICITQUEUE_DIGIT_TYPE a x,p)] (TypeStamp (mlit "Shallow") 8 0)
  refine ⟨h,⟨hx,trivial⟩,?_⟩
  rintro (_|⟨i,_|os⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,rfl,g⟩

theorem iqDeep {a : α → v → Prop} {e : sem_env v} {p q r : ast.exp}
    (h : nsLookup e.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1))
    {x : digit α} (hx : Eval e p (IMPLICITQUEUE_DIGIT_TYPE a x))
    {y : queue α} (hy : Eval e q (IMPLICITQUEUE_QUEUE_TYPE a y))
    {z : digit α} (hz : Eval e r (IMPLICITQUEUE_DIGIT_TYPE a z)) :
    Eval e (ast.Con (some (Short (mlit "Deep"))) [p,q,r]) (IMPLICITQUEUE_QUEUE_TYPE a (Deep x y z)) := by
  apply Eval_Con _ _ _ [(IMPLICITQUEUE_DIGIT_TYPE a x,p),(IMPLICITQUEUE_QUEUE_TYPE a y,q),(IMPLICITQUEUE_DIGIT_TYPE a z,r)] (TypeStamp (mlit "Deep") 8 1)
  refine ⟨h,⟨hx,hy,hz,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|⟨k,_|os⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,k,rfl,g⟩

theorem iqZero {a : α → v → Prop} {e : sem_env v}
    (h : nsLookup e.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0)) :
    Eval e (ast.Con (some (Short (mlit "Zero"))) []) (IMPLICITQUEUE_DIGIT_TYPE a (Zero)) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Zero") 7 0)
  refine ⟨h,trivial,?_⟩
  intro vs g
  cases vs <;> simp [LIST_REL,IMPLICITQUEUE_DIGIT_TYPE] at g ⊢

theorem iqOne {a : α → v → Prop} {e : sem_env v} {p : ast.exp}
    (h : nsLookup e.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    {x : times α} (hx : Eval e p (IMPLICITQUEUE_TIMES_TYPE a x)) :
    Eval e (ast.Con (some (Short (mlit "One"))) [p]) (IMPLICITQUEUE_DIGIT_TYPE a (One x)) := by
  apply Eval_Con _ _ _ [(IMPLICITQUEUE_TIMES_TYPE a x,p)] (TypeStamp (mlit "One") 7 1)
  refine ⟨h,⟨hx,trivial⟩,?_⟩
  rintro (_|⟨i,_|os⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,rfl,g⟩

theorem iqTwo {a : α → v → Prop} {e : sem_env v} {p q : ast.exp}
    (h : nsLookup e.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2))
    {x : times α} (hx : Eval e p (IMPLICITQUEUE_TIMES_TYPE a x))
    {y : times α} (hy : Eval e q (IMPLICITQUEUE_TIMES_TYPE a y)) :
    Eval e (ast.Con (some (Short (mlit "Two"))) [p,q]) (IMPLICITQUEUE_DIGIT_TYPE a (Two x y)) := by
  apply Eval_Con _ _ _ [(IMPLICITQUEUE_TIMES_TYPE a x,p),(IMPLICITQUEUE_TIMES_TYPE a y,q)] (TypeStamp (mlit "Two") 7 2)
  refine ⟨h,⟨hx,hy,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|os⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,rfl,g⟩

theorem iqTwice {a : α → v → Prop} {e : sem_env v} {p q : ast.exp}
    (h : nsLookup e.c (Short (mlit "Twice")) = some (2,TypeStamp (mlit "Twice") 6 1))
    {x : times α} (hx : Eval e p (IMPLICITQUEUE_TIMES_TYPE a x))
    {y : times α} (hy : Eval e q (IMPLICITQUEUE_TIMES_TYPE a y)) :
    Eval e (ast.Con (some (Short (mlit "Twice"))) [p,q]) (IMPLICITQUEUE_TIMES_TYPE a (Twice x y)) := by
  apply Eval_Con _ _ _ [(IMPLICITQUEUE_TIMES_TYPE a x,p),(IMPLICITQUEUE_TIMES_TYPE a y,q)] (TypeStamp (mlit "Twice") 6 1)
  refine ⟨h,⟨hx,hy,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|os⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,rfl,g⟩

end Aux.M7PartD

namespace ImplicitQueue
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

open Aux.M7PartD

/- HOL4: [PRECONDITION (tail_side v)]
  ⊢ (Eq (IMPLICITQUEUE_QUEUE_TYPE a) v ⟶ IMPLICITQUEUE_QUEUE_TYPE a) tail tail_v -/
theorem tail_v_thm [Nonempty α] (a : α → v → Prop) (v : queue α) (h : PRECONDITION (tail_side v)) :
    Arrow (ml_translator.Eq (IMPLICITQUEUE_QUEUE_TYPE a) v) (IMPLICITQUEUE_QUEUE_TYPE a)
      tail tail_v := by
  set_option maxHeartbeats 12000000 in
  have head_v_thm (a : α → semanticPrimitives.v → Prop) (v : queue α) (h : PRECONDITION (head_side v)) :
      Arrow (ml_translator.Eq (IMPLICITQUEUE_QUEUE_TYPE a) v) (IMPLICITQUEUE_TIMES_TYPE a)
        head head_v := by
    unfold head_v
    apply Aux.M5PartA.funIff.mp
    apply Eval_Fun
    have h0 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Shallow")) =
        some (1,TypeStamp (mlit "Shallow") 8 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h1 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Deep")) =
        some (3,TypeStamp (mlit "Deep") 8 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h2 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Zero")) =
        some (0,TypeStamp (mlit "Zero") 7 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h3 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "One")) =
        some (1,TypeStamp (mlit "One") 7 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h4 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Two")) =
        some (2,TypeStamp (mlit "Two") 7 2) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at h0 h1 h2 h3 h4
    have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    rintro u _ ⟨rfl,hu⟩
    rcases h.1 with ⟨x,rfl⟩ | ⟨r,m,x,rfl⟩ | ⟨r,m,y,x,rfl⟩
    all_goals
      rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
      first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨j,k,l,rfl,hj,hk⟩ := hu
      apply Aux.M5PartA.matEval (ev _ _ _)
      rintro _ rfl s
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        apply Aux.M5PartA.matEval (P := fun y => y = j)
        · apply Eval_Var_Short (fun y => y = j) j rfl
          rw [nsLookup_nsAppend_Short]
          simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]
        rintro _ rfl t
        rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
        first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
            h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
          refine ⟨_,_,?_,fun _ => rfl⟩
          apply Eval_Var_Short _ _ hi
          rw [nsLookup_nsAppend_Short]
          simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]
  have is_empty_v_thm (a : α → semanticPrimitives.v → Prop) :
      Arrow (IMPLICITQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
    unfold is_empty_v
    apply Aux.M5PartA.funIff.mp
    apply Eval_Fun
    have h0 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Shallow")) =
        some (1,TypeStamp (mlit "Shallow") 8 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h1 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Deep")) =
        some (3,TypeStamp (mlit "Deep") 8 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h2 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Zero")) =
        some (0,TypeStamp (mlit "Zero") 7 0) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h3 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "One")) =
        some (1,TypeStamp (mlit "One") 7 1) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    have h4 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Two")) =
        some (2,TypeStamp (mlit "Two") 7 2) := by
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at h0 h1 h2 h3 h4
    have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    intro u q hu
    rcases q with ⟨_|x|⟨x,y⟩⟩ | ⟨d,m,r⟩
    all_goals
      rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
      first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨j,k,l,rfl,hj,hk⟩ := hu
      apply Aux.M5PartA.matEval (ev _ _ _)
      rintro _ rfl s
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        first
        | exact Eval_Val_BOOL_F _
        | apply Aux.M5PartA.matEval (P := fun y => y = j)
          · apply Eval_Var_Short (fun y => y = j) j rfl
            rw [nsLookup_nsAppend_Short]
            simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]
          rintro _ rfl t
          rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
          first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
          constructor
          · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
          · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
              h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
            refine ⟨_,_,?_,fun _ => rfl⟩
            first | exact Eval_Val_BOOL_T _ | exact Eval_Val_BOOL_F _
  let Q := IMPLICITQUEUE_QUEUE_TYPE a
  let T := IMPLICITQUEUE_TIMES_TYPE a
  let E := merge_env ImplicitQueue_env_5 init_env
  let base := write (mlit "tail") tail_v E
  let body := match tail_v with
    | .Recclosure _ [(_,_,t)] _ => t
    | _ => ast.Var (Short (mlit "tail"))
  have step : ∀ q, (∀ u, Q q u →
      ml_translator.Eval (write (mlit "v") u base) body (Q (tail q))) →
      Arrow (ml_translator.Eq Q q) Q tail tail_v := by
    rintro q g _ u ⟨rfl,hu⟩ rs po
    obtain ⟨w,m,p,hw,hv⟩ := g u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,tail_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have h0 : nsLookup base.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup base.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup base.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup base.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h5 : nsLookup base.c (Short (mlit "Twice")) = some (2,TypeStamp (mlit "Twice") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h6 : nsLookup base.c (Short (mlit "Once")) = some (1,TypeStamp (mlit "Once") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4 h5 h6
  have emp : Q empty empty_v := ⟨_,rfl,rfl⟩
  change tail_side v at h
  induction v with
  | Shallow d | Deep f m r ih =>
    apply step
    intro u hu
    unfold Q at hu
    rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
    first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨j,k,l,rfl,hj,hk,hl⟩ := hu
    simp only [body,tail_v]
    have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun y => y = j)
    · apply Eval_Var_Short (fun y => y = j) j rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    first | cases d | cases f
    all_goals
      rw [tail_side] at h
      try contradiction
    all_goals
      rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
      first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [tail]
    all_goals
      first
      | apply Eval_Var_Short _ _ emp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | apply iqDeep
        · exact h1
        · apply iqOne
          · exact h3
          · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | apply Aux.M5PartA.ifBool (p := is_empty m)
        · apply Eval_Arrow Q
          · apply Eval_Var_Short _ _ (is_empty_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · intro hm; rw [if_pos hm]
          apply iqShallow
          · exact h0
          · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        intro hm; rw [if_neg hm]
        have hh := (h hm Classical.ofNonempty (head m) (head m)).1
        apply Aux.M5PartA.matEval (P := T (head m))
        · apply Eval_Arrow (ml_translator.Eq Q m) _ head
          · apply Eval_Var_Short _ _ (head_v_thm a m hh); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        intro w hw st
        cases he : head m with
        | Once x => exact ((h hm x (head m) (head m)).2.1 he).elim
        | Twice x y =>
          rw [he] at hw
          unfold T at hw
          rw [IMPLICITQUEUE_TIMES_TYPE] at hw
          obtain ⟨p,q,rfl,hp,hq⟩ := hw
          constructor
          · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h5,h6,same_type,same_ctor,LENGTH,pmatch_list]
          simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
            h5,h6,same_type,same_ctor,LENGTH,pmatch_list]
          refine ⟨_,_,?_,fun _ => rfl⟩
          apply iqDeep
          · exact h1
          · apply iqTwo
            · exact h4
            · apply Eval_Var_Short _ _ hp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hq; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Arrow (ml_translator.Eq Q m) _ tail
            · apply Eval_Var_Short _ _ (ih ((h hm Classical.ofNonempty x y).2.2 he).2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Eq; apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: [PRECONDITION (snoc_1_side v v11)]
  ⊢ (Eq (IMPLICITQUEUE_QUEUE_TYPE a) v ⟶ Eq (IMPLICITQUEUE_TIMES_TYPE a) v11 ⟶ IMPLICITQUEUE_QUEUE_TYPE a) snoc snoc_1_v -/
theorem snoc_1_v_thm (a : α → v → Prop) (v : queue α) (v11 : times α)
    (h : PRECONDITION (snoc_1_side v v11)) :
    Arrow (ml_translator.Eq (IMPLICITQUEUE_QUEUE_TYPE a) v)
      (Arrow (ml_translator.Eq (IMPLICITQUEUE_TIMES_TYPE a) v11) (IMPLICITQUEUE_QUEUE_TYPE a))
      snoc snoc_1_v := by
  let Q := IMPLICITQUEUE_QUEUE_TYPE a
  let T := IMPLICITQUEUE_TIMES_TYPE a
  let E := merge_env ImplicitQueue_env_3 init_env
  let base := write (mlit "snoc_1") snoc_1_v E
  let body := match snoc_1_v with
    | .Recclosure _ [(_,_,.Fun _ t)] _ => t
    | _ => ast.Var (Short (mlit "snoc_1"))
  have step : ∀ q x, (∀ u w, Q q u → T x w →
      ml_translator.Eval (write (mlit "v11") w (write (mlit "v") u base)) body (Q (snoc q x))) →
      Arrow (ml_translator.Eq Q q) (Arrow (ml_translator.Eq T x) Q) snoc snoc_1_v := by
    rintro q x g _ u ⟨rfl,hu⟩ rs po
    have ev : ml_translator.Eval (write (mlit "v") u base) (ast.Fun (mlit "v11") body)
        (Arrow (ml_translator.Eq T x) Q (snoc q)) := by
      apply Eval_Fun
      rintro w _ ⟨rfl,hw⟩
      exact g u w hu hw
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,snoc_1_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have h0 : nsLookup base.c (Short (mlit "Shallow")) = some (1,TypeStamp (mlit "Shallow") 8 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Deep")) = some (3,TypeStamp (mlit "Deep") 8 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup base.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup base.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup base.c (Short (mlit "Two")) = some (2,TypeStamp (mlit "Two") 7 2) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h5 : nsLookup base.c (Short (mlit "Twice")) = some (2,TypeStamp (mlit "Twice") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h6 : nsLookup base.c (Short (mlit "Once")) = some (1,TypeStamp (mlit "Once") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4 h5 h6
  have emp : Q empty empty_v := ⟨_,rfl,rfl⟩
  change snoc_1_side v v11 at h
  induction v generalizing v11 with
  | Shallow d | Deep f m r ih =>
    apply step
    intro u w hu hw
    unfold Q at hu
    rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
    first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨l,k,j,rfl,hl,hk,hj⟩ := hu
    simp only [body,snoc_1_v]
    first
    | apply Aux.M5PartA.matEval (P := fun z => z = Conv (some (TypeStamp (mlit "Shallow") 8 0)) [j])
      · apply Eval_Var_Short (fun z => z = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    | apply Aux.M5PartA.matEval (P := fun z => z = Conv (some (TypeStamp (mlit "Deep") 8 1)) [l,k,j])
      · apply Eval_Var_Short (fun z => z = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun y => y = j)
    · apply Eval_Var_Short (fun y => y = j) j rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    first | cases d | cases r
    all_goals
      rw [snoc_1_side] at h
      try contradiction
    all_goals
      rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
      first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [snoc]
    all_goals
      first
      | apply iqShallow
        · exact h0
        apply iqOne
        · exact h3
        · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | apply iqDeep
        · exact h1
        · apply iqTwo
          · exact h4
          · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ emp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact iqZero h2
      | apply iqDeep
        · exact h1
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply iqOne
        · exact h3
        · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | rename_i x
        apply iqDeep
        · exact h1
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Arrow (ml_translator.Eq T (Twice x v11)) _ (snoc m)
          apply Eval_Arrow (ml_translator.Eq Q m) _ snoc
          · apply Eval_Var_Short _ _ (ih _ h.2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Eq
          apply iqTwice
          · exact h5
          · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact iqZero h2

/- HOL4: (IMPLICITQUEUE_QUEUE_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (IMPLICITQUEUE_QUEUE_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  have h0 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Shallow")) =
      some (1,TypeStamp (mlit "Shallow") 8 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Deep")) =
      some (3,TypeStamp (mlit "Deep") 8 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Zero")) =
      some (0,TypeStamp (mlit "Zero") 7 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "One")) =
      some (1,TypeStamp (mlit "One") 7 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup (merge_env ImplicitQueue_env_2 init_env).c (Short (mlit "Two")) =
      some (2,TypeStamp (mlit "Two") 7 2) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4
  have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
      ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
    intros; rw [Eval_Var_SIMP, if_pos rfl]
  intro u q hu
  rcases q with ⟨_|x|⟨x,y⟩⟩ | ⟨d,m,r⟩
  all_goals
    rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
    first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨j,k,l,rfl,hj,hk⟩ := hu
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first
      | exact Eval_Val_BOOL_F _
      | apply Aux.M5PartA.matEval (P := fun y => y = j)
        · apply Eval_Var_Short (fun y => y = j) j rfl
          rw [nsLookup_nsAppend_Short]
          simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]
        rintro _ rfl t
        rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
        first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
            h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
          refine ⟨_,_,?_,fun _ => rfl⟩
          first | exact Eval_Val_BOOL_T _ | exact Eval_Val_BOOL_F _

/- HOL4: [PRECONDITION (head_side v)]
  ⊢ (Eq (IMPLICITQUEUE_QUEUE_TYPE a) v ⟶ IMPLICITQUEUE_TIMES_TYPE a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v : queue α) (h : PRECONDITION (head_side v)) :
    Arrow (ml_translator.Eq (IMPLICITQUEUE_QUEUE_TYPE a) v) (IMPLICITQUEUE_TIMES_TYPE a)
      head head_v := by
  unfold head_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  have h0 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Shallow")) =
      some (1,TypeStamp (mlit "Shallow") 8 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Deep")) =
      some (3,TypeStamp (mlit "Deep") 8 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h2 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Zero")) =
      some (0,TypeStamp (mlit "Zero") 7 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h3 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "One")) =
      some (1,TypeStamp (mlit "One") 7 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h4 : nsLookup (merge_env ImplicitQueue_env_4 init_env).c (Short (mlit "Two")) =
      some (2,TypeStamp (mlit "Two") 7 2) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1 h2 h3 h4
  have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
      ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
    intros; rw [Eval_Var_SIMP, if_pos rfl]
  rintro u _ ⟨rfl,hu⟩
  rcases h.1 with ⟨x,rfl⟩ | ⟨r,m,x,rfl⟩ | ⟨r,m,y,x,rfl⟩
  all_goals
    rw [IMPLICITQUEUE_QUEUE_TYPE] at hu
    first | obtain ⟨j,rfl,hj⟩ := hu | obtain ⟨j,k,l,rfl,hj,hk⟩ := hu
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply Aux.M5PartA.matEval (P := fun y => y = j)
      · apply Eval_Var_Short (fun y => y = j) j rfl
        rw [nsLookup_nsAppend_Short]
        simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]
      rintro _ rfl t
      rw [IMPLICITQUEUE_DIGIT_TYPE] at hj
      first | subst j | obtain ⟨i,rfl,hi⟩ := hj | obtain ⟨i,o,rfl,hi,ho⟩ := hj
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
      · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h2,h3,h4,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        apply Eval_Var_Short _ _ hi
        rw [nsLookup_nsAppend_Short]
        simp +decide [nsLookup,alist_to_ns,ALOOKUP,mlit]

/- HOL4: IMPLICITQUEUE_QUEUE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : IMPLICITQUEUE_QUEUE_TYPE a empty empty_v := by
  exact ⟨_,rfl,rfl⟩

end ImplicitQueue

