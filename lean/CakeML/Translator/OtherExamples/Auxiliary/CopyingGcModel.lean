-- Translation of CakeML `translator/other-examples/auxiliary/copying_gc_modelScript.sml` (milestone 7).
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.List

noncomputable section
open Classical
namespace copying_gc_model
open HOL

/- HOL4: Datatype:
  heap_address = H_ADDR num | H_DATA 'a -/
inductive heap_address (α : Type) where
  | H_ADDR : (Nat) → heap_address α
  | H_DATA : α → heap_address α
instance {α : Type} : Nonempty (heap_address α) := ⟨.H_ADDR Classical.ofNonempty⟩
export heap_address (H_ADDR H_DATA)
/- HOL4: (∀a0 f f0. heap_address_CASE (H_ADDR a0) f f0 = f a0) ∧ ∀a0 f f0. heap_address_CASE (H_DATA a0) f f0 = f0 a0 -/
def heap_address_CASE {α ρ : Type} : heap_address α → ((Nat) → ρ) → (α → ρ) → ρ
  | .H_ADDR a0, f, f0 => f a0
  | .H_DATA a0, f, f0 => f0 a0
/- HOL4: (∀f0 a0. heap_address_size f0 (H_ADDR a0) = 1 + a0) ∧ ∀f0 a0. heap_address_size f0 (H_DATA a0) = 1 + f0 a0 -/
def heap_address_size  {α : Type} (f0 : α → Nat) : heap_address α → Nat
  | .H_ADDR a0 => 1 + a0
  | .H_DATA a0 => 1 + (f0 a0)
/- HOL4: heap_addressMAP f (H_ADDR a0) = H_ADDR a0 ∧ heap_addressMAP f (H_DATA a0) = H_DATA (f a0) -/
def heap_addressMAP {α β : Type} (f : α → β) : heap_address α → heap_address β
  | .H_ADDR a0 => H_ADDR a0
  | .H_DATA a0 => H_DATA (f a0)
/- HOL4: heap_addressSET (H_ADDR a0) = ∅ ∧ heap_addressSET (H_DATA a0) = {a0} -/
def heap_addressSET {α : Type} : heap_address α → set α
  | .H_ADDR a0 => EMPTY
  | .H_DATA a0 => INSERT a0 EMPTY
/- HOL4: heap_addressREL =
  (λR x y. ∃z. (∀p. p ∈ heap_addressSET z ⇒ R (FST p) (SND p)) ∧ heap_addressMAP FST z = x ∧ heap_addressMAP SND z = y) -/
def heap_addressREL {α β : Type} (R : α → β → Prop) (x : heap_address α) (y : heap_address β) : Prop :=
  ∃ z : heap_address (α × β), (∀ p, p ∈ heap_addressSET z → R p.1 p.2) ∧ heap_addressMAP Prod.fst z = x ∧ heap_addressMAP Prod.snd z = y
def Aux.heap_address_from {α : Type} : ((Nat)) ⊕ (α) → heap_address α
  | .inl x0 => .H_ADDR x0
  | .inr (x0) => .H_DATA x0
def Aux.heap_address_to {α : Type} : heap_address α → ((Nat)) ⊕ (α)
  | .H_ADDR x0 => .inl x0
  | .H_DATA x0 => .inr (x0)
def Aux.heap_address_layerSET {α : Type} : ((Nat)) ⊕ (α) → set α
  | .inl x0 => EMPTY
  | .inr (x0) => (INSERT x0 EMPTY)
/- HOL4: (∀a. heap_address_ABS (heap_address_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_address_REP (heap_address_ABS r) = r -/
/- HOL4: ∀f. heap_addressMAP f = heap_address_ABS ∘ SUM_MAP I f ∘ heap_address_REP -/
/- HOL4: heap_addressSET = S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG $= ∘ setR) ∘ heap_address_REP -/
structure Aux.heap_addressFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (((Nat)) ⊕ (α)) (heap_address α)
  natural : ∀ {α β : Type} (f : α → β) (x : heap_address α),
    heap_addressMAP f x = (bij β).abs ((Sum.map _root_.id f) ((bij α).rep x))
  support : ∀ {α : Type} (x : heap_address α), heap_addressSET x = Aux.heap_address_layerSET ((bij α).rep x)
def Aux.heap_address_family : Aux.heap_addressFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.heap_address_from, Aux.heap_address_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by
    intro α x
    cases x <;> first
      | rfl
      | (funext y; simp [Aux.heap_address_to, heap_addressSET, Aux.heap_address_layerSET, UNION, INSERT, EMPTY, or_assoc])⟩⟩
/- HOL4: (∀a. heap_address_ABS (heap_address_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_address_REP (heap_address_ABS r) = r -/
def heap_address_ABS {α : Type} : ((Nat)) ⊕ (α) → heap_address α := (Aux.heap_address_family.bij α).abs
/- HOL4: (∀a. heap_address_ABS (heap_address_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_address_REP (heap_address_ABS r) = r -/
def heap_address_REP {α : Type} : heap_address α → ((Nat)) ⊕ (α) := (Aux.heap_address_family.bij α).rep
/- HOL4: heap_address_CONS = heap_address_ABS -/
def heap_address_CONS {α : Type} : ((Nat)) ⊕ (α) → heap_address α := heap_address_ABS

/- HOL4: Datatype:
  heap_element =
    H_EMP | H_REF num | H_BLOCK (('a heap_address) list # (num # 'b))
End -/
inductive heap_element (α β : Type) where
  | H_EMP : heap_element α β
  | H_REF : Nat → heap_element α β
  | H_BLOCK : List (heap_address α) × Nat × β → heap_element α β
instance {α β : Type} : Nonempty (heap_element α β) := ⟨.H_EMP⟩
export heap_element (H_EMP H_REF H_BLOCK)
/- HOL4: (∀v f f0. heap_element_CASE H_EMP v f f0 = v) ∧ (∀a0 v f f0. heap_element_CASE (H_REF a0) v f f0 = f a0) ∧
  ∀a0 v f f0. heap_element_CASE (H_BLOCK a0) v f f0 = f0 a0 -/
def heap_element_CASE {α β ρ : Type} : heap_element α β → ρ → (Nat → ρ) → (List (heap_address α) × Nat × β → ρ) → ρ
  | .H_EMP, v, f, f0 => v
  | .H_REF a0, v, f, f0 => f a0
  | .H_BLOCK a0, v, f, f0 => f0 a0
/- HOL4: (∀f0 f1. heap_element_size f0 f1 H_EMP = 0) ∧ (∀f0 f1 a0. heap_element_size f0 f1 (H_REF a0) = 1 + a0) ∧
  ∀f0 f1 a0.
    heap_element_size f0 f1 (H_BLOCK a0) = 1 + pair_size (list_size (heap_address_size f0)) (pair_size (λx. x) f1) a0 -/
def heap_element_size {α β : Type} (f0 : α → Nat) (f1 : β → Nat) : heap_element α β → Nat
  | .H_EMP => 0
  | .H_REF a0 => 1 + a0
  | .H_BLOCK a0 => 1 + (pair_size (list_size (heap_address_size f0)) (pair_size (fun x => x) f1) a0)
/- HOL4: heap_elementMAP f1 f2 H_EMP = H_EMP ∧ heap_elementMAP f1 f2 (H_REF a0) = H_REF a0 ∧
  heap_elementMAP f1 f2 (H_BLOCK a0) = H_BLOCK (MAP (heap_addressMAP f1) (FST a0),FST (SND a0),f2 (SND (SND a0))) -/
def heap_elementMAP {α β γ δ : Type} (f1 : α → γ) (f2 : β → δ) : heap_element α β → heap_element γ δ
  | .H_EMP => H_EMP
  | .H_REF a0 => H_REF a0
  | .H_BLOCK a0 => H_BLOCK (MAP (heap_addressMAP f1) (Prod.fst a0), Prod.fst (Prod.snd a0), f2 (Prod.snd (Prod.snd a0)))
/- HOL4: heap_elementSET1 H_EMP = ∅ ∧ heap_elementSET1 (H_REF a0) = ∅ ∧
  heap_elementSET1 (H_BLOCK a0) = BIGUNION (IMAGE (λx. BIGUNION (IMAGE heap_addressSET (set x))) (setFST a0)) -/
def heap_elementSET1 {α β : Type} : heap_element α β → set α
  | .H_EMP => EMPTY
  | .H_REF _ => EMPTY
  | .H_BLOCK a0 => BIGUNION (IMAGE heap_addressSET (LIST_TO_SET a0.1))
/- HOL4: heap_elementSET2 H_EMP = ∅ ∧ heap_elementSET2 (H_REF a0) = ∅ ∧
  heap_elementSET2 (H_BLOCK a0) = BIGUNION (IMAGE setSND (setSND a0)) -/
def heap_elementSET2 {α β : Type} : heap_element α β → set β
  | .H_EMP => EMPTY
  | .H_REF _ => EMPTY
  | .H_BLOCK a0 => INSERT a0.2.2 EMPTY
/- HOL4: heap_elementREL =
  (λR1 R2 x y.
     ∃z. (∀p. p ∈ heap_elementSET1 z ⇒ R1 (FST p) (SND p)) ∧ (∀p. p ∈ heap_elementSET2 z ⇒ R2 (FST p) (SND p)) ∧
         heap_elementMAP FST FST z = x ∧ heap_elementMAP SND SND z = y) -/
def heap_elementREL {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (x : heap_element α γ)
    (y : heap_element β δ) : Prop :=
  ∃ z : heap_element (α × β) (γ × δ), (∀ p, p ∈ heap_elementSET1 z → R1 p.1 p.2) ∧
    (∀ p, p ∈ heap_elementSET2 z → R2 p.1 p.2) ∧
    heap_elementMAP Prod.fst Prod.fst z = x ∧ heap_elementMAP Prod.snd Prod.snd z = y
def Aux.heap_element_from {α β : Type} :
    Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) → heap_element α β
  | .inl () => .H_EMP
  | .inr (.inl x0) => .H_REF x0
  | .inr (.inr x0) => .H_BLOCK x0
def Aux.heap_element_to {α β : Type} :
    heap_element α β → Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β)
  | .H_EMP => .inl ()
  | .H_REF x0 => .inr (.inl x0)
  | .H_BLOCK x0 => .inr (.inr x0)
def Aux.heap_element_layerSET1 {α β : Type} : Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) → set α
  | .inr (.inr x0) => BIGUNION (IMAGE heap_addressSET (LIST_TO_SET x0.1))
  | _ => EMPTY
def Aux.heap_element_layerSET2 {α β : Type} : Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) → set β
  | .inr (.inr x0) => INSERT x0.2.2 EMPTY
  | _ => EMPTY
/-- the representation functions of all instances, with the properties saved by HOL4 -/
structure Aux.heap_elementFamily where
  bij : (α β : Type) →
    HOL.Aux.DatatypeBijection (Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β)) (heap_element α β)
  natural : ∀ {α β γ δ : Type} (f1 : α → γ) (f2 : β → δ) (x : heap_element α β),
    heap_elementMAP f1 f2 x = (bij γ δ).abs
      (Sum.map _root_.id (Sum.map _root_.id (Prod.map (List.map (heap_addressMAP f1)) (Prod.map _root_.id f2)))
        ((bij α β).rep x))
  support1 : ∀ {α β : Type} (x : heap_element α β),
    heap_elementSET1 x = Aux.heap_element_layerSET1 ((bij α β).rep x)
  support2 : ∀ {α β : Type} (x : heap_element α β),
    heap_elementSET2 x = Aux.heap_element_layerSET2 ((bij α β).rep x)
def Aux.heap_element_family : Aux.heap_elementFamily :=
  Classical.choice ⟨⟨fun α β => ⟨Aux.heap_element_from, Aux.heap_element_to, by intro x; cases x <;> rfl, by
    intro y
    rcases y with ⟨⟩ | x0 | x0 <;> rfl⟩,
    by intro α β γ δ f1 f2 x; cases x <;> rfl,
    by intro α β x; cases x <;> rfl,
    by intro α β x; cases x <;> rfl⟩⟩
/- HOL4: (∀a. heap_element_ABS (heap_element_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_element_REP (heap_element_ABS r) = r -/
/- HOL4: ∀f1 f2.
    heap_elementMAP f1 f2 =
    heap_element_ABS ∘ SUM_MAP I (SUM_MAP I (MAP (heap_addressMAP f1) ## I ## f2)) ∘ heap_element_REP -/
/- HOL4: heap_elementSET1 =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (K ∅) ∘ setL)
          (BIMG
             (S ($UNION ∘ BIMG (BIMG (BIMG $= ∘ heap_addressSET) ∘ set) ∘ setFST)
                (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘ setR)) ∘ setR) ∘
  heap_element_REP -/
/- HOL4: heap_elementSET2 =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (K ∅) ∘ setL)
          (BIMG
             (S ($UNION ∘ BIMG (BIMG (BIMG (K ∅) ∘ heap_addressSET) ∘ set) ∘ setFST)
                (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setR)) ∘ setR) ∘
  heap_element_REP -/
def heap_element_ABS {α β : Type} : Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) → heap_element α β :=
  (Aux.heap_element_family.bij α β).abs
/- HOL4: (∀a. heap_element_ABS (heap_element_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_element_REP (heap_element_ABS r) = r -/
def heap_element_REP {α β : Type} : heap_element α β → Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) :=
  (Aux.heap_element_family.bij α β).rep
/- HOL4: heap_element_CONS = heap_element_ABS -/
def heap_element_CONS {α β : Type} : Unit ⊕ Nat ⊕ (List (heap_address α) × Nat × β) → heap_element α β :=
  heap_element_ABS

/- HOL4: getBLOCK z (H_BLOCK y) = y ∧ getBLOCK z H_EMP = z ∧ getBLOCK z (H_REF v2) = z -/
def getBLOCK {α β : Type} (z : List (heap_address α) × Nat × β) :
    heap_element α β → List (heap_address α) × Nat × β
  | .H_BLOCK y => y
  | _ => z

/- HOL4: rel_move (H_DATA x,j,m,b,e,b2,e2) = (H_DATA x,j,m) ∧
  rel_move (H_ADDR a,j,m,b,e,b2,e2) =
  case m a of
    H_EMP => (H_ADDR j,j,m)
  | H_REF i => (H_ADDR i,j,m)
  | H_BLOCK (xs,n,d) => (let m = m⦇a ↦ H_REF j⦈; m = m⦇j ↦ H_BLOCK (xs,n,d)⦈ in (H_ADDR j,(j + n) + 1,m)) -/
def rel_move {α β γ δ ε ζ η : Type} :
    heap_address α × Nat × (Nat → heap_element β γ) × δ × ε × ζ × η →
      heap_address α × Nat × (Nat → heap_element β γ)
  | (.H_DATA x, j, m, _, _, _, _) => (.H_DATA x, j, m)
  | (.H_ADDR a, j, m, _, _, _, _) =>
    match m a with
    | .H_EMP => (.H_ADDR j, j, m)
    | .H_REF i => (.H_ADDR i, j, m)
    | .H_BLOCK (xs, n, d) =>
      let m := UPDATE a (H_REF j) m
      let m := UPDATE j (H_BLOCK (xs, n, d)) m
      (.H_ADDR j, j + n + 1, m)

/- HOL4: (∀m j e2 e b2 b. rel_move_list ([],j,m,b,e,b2,e2) = ([],j,m)) ∧
  ∀xs x m j e2 e b2 b.
    rel_move_list (x::xs,j,m,b,e,b2,e2) =
    (let
       (x',j',m') = rel_move (x,j,m,b,e,b2,e2);
       (xs',j'',m'') = rel_move_list (xs,j',m',b,e,b2,e2)
     in
       (x'::xs',j'',m'')) -/
def rel_move_list {α β γ δ ε ζ η : Type} :
    List (heap_address α) × Nat × (Nat → heap_element β γ) × δ × ε × ζ × η →
      List (heap_address α) × Nat × (Nat → heap_element β γ)
  | ([], j, m, _, _, _, _) => ([], j, m)
  | (x :: xs, j, m, b, e, b2, e2) =>
    let (x, j, m) := rel_move (x, j, m, b, e, b2, e2)
    let (xs, j, m) := rel_move_list (xs, j, m, b, e, b2, e2)
    (x :: xs, j, m)
termination_by p => p.1.length

/- HOL4: ∀z i j m b e b2 e2.
    rel_gc_step z (i,j,m,b,e,b2,e2) =
    (let
       (xs,n,d) = getBLOCK z (m i);
       (ys,j,m) = rel_move_list (xs,j,m,b,e,b2,e2);
       m = m⦇i ↦ H_BLOCK (ys,n,d)⦈;
       i = (i + n) + 1
     in
       (i,j,m)) -/
def rel_gc_step {α β δ ε ζ η : Type} (z : List (heap_address α) × Nat × β) :
    Nat × Nat × (Nat → heap_element α β) × δ × ε × ζ × η → Nat × Nat × (Nat → heap_element α β)
  | (i, j, m, b, e, b2, e2) =>
    let (xs, n, d) := getBLOCK z (m i)
    let (ys, j, m) := rel_move_list (xs, j, m, b, e, b2, e2)
    let m := UPDATE i (H_BLOCK (ys, n, d)) m
    let i := i + n + 1
    (i, j, m)

theorem Aux.rel_gc_step_lt {α β δ ε ζ η : Type} (z : List (heap_address α) × Nat × β) (i j : Nat)
    (m : Nat → heap_element α β) (b : δ) (e : ε) (b2 : ζ) (e2 : η) :
    i < (rel_gc_step z (i, j, m, b, e, b2, e2)).1 := by
  simp only [rel_gc_step]; omega

/- HOL4: ∀z m j i e2 e b2 b.
    rel_gc_loop z (i,j,m,b,e,b2,e2) =
    if i = j then (i,m)
    else if ¬(i < j ∧ j ≤ e) then (i,m)
    else (let (i',j',m') = rel_gc_step z (i,j,m,b,e,b2,e2); (i'',m'') = rel_gc_loop z (i',j',m',b,e,b2,e2) in (i'',m'')) -/
def rel_gc_loop {α β δ ζ η : Type} (z : List (heap_address α) × Nat × β) :
    Nat × Nat × (Nat → heap_element α β) × δ × Nat × ζ × η → Nat × (Nat → heap_element α β)
  | (i, j, m, b, e, b2, e2) =>
    if i = j then (i, m)
    else if _h : ¬ (i < j ∧ j ≤ e) then (i, m)
    else
      match _hs : rel_gc_step z (i, j, m, b, e, b2, e2) with
      | (i', j', m') =>
        let (i'', m'') := rel_gc_loop z (i', j', m', b, e, b2, e2)
        (i'', m'')
termination_by p => p.2.2.2.2.1 - p.1
decreasing_by
  have hs := Aux.rel_gc_step_lt z i j m b e b2 e2
  rw [_hs] at hs
  simp only at hs ⊢
  omega

/- HOL4: ∀i j k. RANGE (i,j) k ⇔ i ≤ k ∧ k < j -/
def RANGE : Nat × Nat → Nat → Prop
  | (i, j), k => i ≤ k ∧ k < j

/- HOL4: ∀i j m. CUT (i,j) m = (λk. if RANGE (i,j) k then m k else H_EMP) -/
def CUT {α β : Type} : Nat × Nat → (Nat → heap_element α β) → Nat → heap_element α β
  | (i, j), m => fun k => if RANGE (i, j) k then m k else H_EMP

/- HOL4: ∀z b e b2 e2 roots m.
    rel_gc z (b,e,b2,e2,roots,m) =
    (let
       (b2,e2,b,e) = (b,e,b2,e2);
       (roots,j,m) = rel_move_list (roots,b,m,b,e,b2,e2);
       (i,m) = rel_gc_loop z (b,j,m,b,e,b2,e2);
       m = CUT (b,i) m
     in
       (b,i,e,b2,e2,roots,m)) -/
def rel_gc {α β γ : Type} (z : List (heap_address α) × Nat × β) :
    Nat × Nat × Nat × Nat × List (heap_address γ) × (Nat → heap_element α β) →
      Nat × Nat × Nat × Nat × Nat × List (heap_address γ) × (Nat → heap_element α β)
  | (b, e, b2, e2, roots, m) =>
    let (b2, e2, b, e) := (b, e, b2, e2)
    let (roots, j, m) := rel_move_list (roots, b, m, b, e, b2, e2)
    let (i, m) := rel_gc_loop z (b, j, m, b, e, b2, e2)
    let m := CUT (b, i) m
    (b, i, e, b2, e2, roots, m)

end copying_gc_model

