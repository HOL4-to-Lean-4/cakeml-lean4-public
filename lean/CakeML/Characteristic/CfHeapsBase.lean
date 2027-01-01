import CakeML.Characteristic.CfFFIType
import CakeML.Prelude.SetSep
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical
namespace cfHeapsBase
open HOL mlstring semanticPrimitives set_sep
open cfFFIType (ffi Num Cons)
open ffi (io_event io_event_size)


variable {α β γ δ ε ζ η : Type}

/- HOL4: Definition encode_pair_def:
  encode_pair e1 e2 (x,y) = Cons (e1 x) (e2 y) -/
def encode_pair (f : α → ffi) (g : β → ffi) (p : α × β) := Cons (f p.1) (g p.2)
/- HOL4: Definition encode_list_def:
  encode_list e l = List (MAP e l) -/
def encode_list (e : α → ffi) (l : List α) := cfFFIType.List (l.map e)
/- HOL4: Definition encode_option_def:
  encode_option e NONE = List [] ∧
  encode_option e (SOME x) = List [e x] -/
def encode_option (e : α → ffi) (x : Option α) := encode_list e x.toList
/- HOL4: Definition encode_bool_def:
  encode_bool F = Num 0 ∧
   encode_bool T = Num 1 -/
def encode_bool (b : Prop) := cfFFIType.Num (if b then 1 else 0)
/- HOL4: Definition encode_int_def:
  encode_int i = Cons (encode_bool (0 ≤ i)) (Num(Num(ABS i))) -/
def encode_int (i : Int) := Cons (encode_bool (0 ≤ i)) (cfFFIType.Num i.natAbs)

/- HOL4: Datatype:
  ffi_result = FFIreturn (word8 list) 'ffi | FFIdiverge -/
inductive ffi_result (α : Type) where
  | FFIreturn : List word8 → α → ffi_result α
  | FFIdiverge : ffi_result α
export ffi_result (FFIreturn FFIdiverge)

/- HOL4: (∀a0 a1 f v. ffi_result_CASE (FFIreturn a0 a1) f v = f a0 a1) ∧ ∀f v. ffi_result_CASE FFIdiverge f v = v -/
def ffi_result_CASE {α : Type} {ρ : Type} (x : ffi_result α)
    (f0 : List word8 → α → ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .FFIreturn x0 x1 => f0 x0 x1
  | .FFIdiverge => f1

/- HOL4: (∀f0 a0 a1. ffi_result_size f0 (FFIreturn a0 a1) = 1 + (list_size w2n a0 + f0 a1)) ∧
  ∀f0. ffi_result_size f0 FFIdiverge = 0 -/
def ffi_result_size {α : Type} (f : α → Nat) : ffi_result α → Nat
  | .FFIreturn x0 x1 => 1 + (list_size BitVec.toNat x0 + f x1)
  | .FFIdiverge => 0

/- HOL4: (∀a. ffi_result_ABS (ffi_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_result_REP (ffi_result_ABS r) = r -/
structure Aux.ffi_resultBij (α : Type) where
  abs : (List word8 × α) ⊕ Unit → ffi_result α
  rep : ffi_result α → (List word8 × α) ⊕ Unit
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.ffi_resultChoice {α : Type} : Aux.ffi_resultBij α :=
  let a : (List word8 × α) ⊕ Unit → ffi_result α := fun
    | Sum.inl ((x0, x1)) => .FFIreturn x0 x1
    | Sum.inr (()) => .FFIdiverge
  let r : ffi_result α → (List word8 × α) ⊕ Unit := fun
    | .FFIreturn x0 x1 => Sum.inl ((x0, x1))
    | .FFIdiverge => Sum.inr (())
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl⟩⟩

/- HOL4: (∀a. ffi_result_ABS (ffi_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_result_REP (ffi_result_ABS r) = r -/
def ffi_result_ABS {α : Type} := (@Aux.ffi_resultChoice α).abs
/- HOL4: (∀a. ffi_result_ABS (ffi_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_result_REP (ffi_result_ABS r) = r -/
def ffi_result_REP {α : Type} := (@Aux.ffi_resultChoice α).rep
/- HOL4: ffi_result_CONS = ffi_result_ABS -/
def ffi_result_CONS {α : Type} := (@Aux.ffi_resultChoice α).abs


/- HOL4: ∀f. ffi_resultMAP f = ffi_result_ABS ∘ SUM_MAP (I ## f) I ∘ ffi_result_REP -/
def ffi_resultMAP (f : α → β) : ffi_result α → ffi_result β
  | .FFIreturn l x => .FFIreturn l (f x)
  | .FFIdiverge => .FFIdiverge
/- HOL4: ffi_resultSET =
  S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR) ∘ ffi_result_REP -/
def ffi_resultSET : ffi_result α → set α
  | .FFIreturn _ x => fun y => x = y
  | .FFIdiverge => EMPTY
/- HOL4: ffi_resultREL =
  (λR x y. ∃z. (∀p. p ∈ ffi_resultSET z ⇒ R (FST p) (SND p)) ∧ ffi_resultMAP FST z = x ∧ ffi_resultMAP SND z = y) -/
def ffi_resultREL (R : α → β → Prop) (x : ffi_result α) (y : ffi_result β) :=
  ∃ z, (∀ p ∈ ffi_resultSET z, R p.1 p.2) ∧ ffi_resultMAP Prod.fst z = x ∧ ffi_resultMAP Prod.snd z = y

/- HOL4: Definition mk_ffi_next_def:
  mk_ffi_next (encode,decode,ls) name conf bytes s =
    OPTION_BIND (ALOOKUP ls name) (λf.
    OPTION_BIND (decode s) (λs.
    OPTION_BIND (f conf bytes s) (λr.
     case r of
       FFIreturn bytes s => SOME(FFIreturn bytes (encode s))
     | FFIdiverge => SOME FFIdiverge))) -/
def mk_ffi_next (p : (α → β) × (γ → Option δ) × List (ε × (ζ → η → δ → Option (ffi_result α))))
    (name : ε) (conf : ζ) (bytes : η) (s : γ) : Option (ffi_result β) := do
  let f ← ALOOKUP p.2.2 name
  let t ← p.2.1 s
  return ffi_resultMAP p.1 (← f conf bytes t)

/- HOL4: Type loc = ``:num`` -/
abbrev loc := Nat
/- HOL4: Type ffi_next = ``:mlstring -> word8 list -> word8 list -> ffi -> ffi ffi_result option`` -/
abbrev ffi_next := mlstring → List word8 → List word8 → ffi → Option (ffi_result ffi)

/- HOL4: Datatype:
  heap_part = Mem loc (v semanticPrimitives$store_v)
            | FFI_split
            | FFI_part ffi ffi_next (mlstring list) (io_event list)
            | FFI_full (io_event list) -/
inductive heap_part where
  | Mem : loc → store_v v → heap_part
  | FFI_split : heap_part
  | FFI_part : ffi → ffi_next → List mlstring → List io_event → heap_part
  | FFI_full : List io_event → heap_part
export heap_part (Mem FFI_split FFI_part FFI_full)

/- HOL4: (∀a0 a1 f v f0 f1. heap_part_CASE (Mem a0 a1) f v f0 f1 = f a0 a1) ∧
  (∀f v f0 f1. heap_part_CASE FFI_split f v f0 f1 = v) ∧
  (∀a0 a1 a2 a3 f v f0 f1. heap_part_CASE (FFI_part a0 a1 a2 a3) f v f0 f1 = f0 a0 a1 a2 a3) ∧
  ∀a0 f v f0 f1. heap_part_CASE (FFI_full a0) f v f0 f1 = f1 a0 -/
def heap_part_CASE {ρ : Type} (x : heap_part)
    (f0 : loc → store_v v → ρ)
    (f1 : ρ)
    (f2 : ffi → ffi_next → List mlstring → List io_event → ρ)
    (f3 : List io_event → ρ) : ρ :=
  match x with
  | .Mem x0 x1 => f0 x0 x1
  | .FFI_split => f1
  | .FFI_part x0 x1 x2 x3 => f2 x0 x1 x2 x3
  | .FFI_full x0 => f3 x0

/- HOL4: (∀a0 a1. heap_part_size (Mem a0 a1) = 1 + (a0 + store_v_size v_size a1)) ∧ heap_part_size FFI_split = 0 ∧
  (∀a0 a1 a2 a3.
     heap_part_size (FFI_part a0 a1 a2 a3) =
     1 + (ffi_size a0 + (list_size mlstring_size a2 + list_size io_event_size a3))) ∧
  ∀a0. heap_part_size (FFI_full a0) = 1 + list_size io_event_size a0 -/
def heap_part_size : heap_part → Nat
  | .Mem x0 x1 => 1 + (x0 + store_v_size v_size x1)
  | .FFI_split => 0
  | .FFI_part x0 x1 x2 x3 => 1 + (cfFFIType.ffi_size x0 + (list_size mlstring_size x2 + list_size io_event_size x3))
  | .FFI_full x0 => 1 + list_size io_event_size x0

/- HOL4: (∀a. heap_part_ABS (heap_part_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_part_REP (heap_part_ABS r) = r -/
structure Aux.heap_partBij where
  abs : (loc × store_v v) ⊕ Unit ⊕ (ffi × ffi_next × List mlstring × List io_event) ⊕ (List io_event) → heap_part
  rep : heap_part → (loc × store_v v) ⊕ Unit ⊕ (ffi × ffi_next × List mlstring × List io_event) ⊕ (List io_event)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.heap_partChoice : Aux.heap_partBij :=
  let a : (loc × store_v v) ⊕ Unit ⊕ (ffi × ffi_next × List mlstring × List io_event) ⊕ (List io_event) → heap_part := fun
    | Sum.inl ((x0, x1)) => .Mem x0 x1
    | Sum.inr (Sum.inl (())) => .FFI_split
    | Sum.inr (Sum.inr (Sum.inl ((x0, x1, x2, x3)))) => .FFI_part x0 x1 x2 x3
    | Sum.inr (Sum.inr (Sum.inr ((x0)))) => .FFI_full x0
  let r : heap_part → (loc × store_v v) ⊕ Unit ⊕ (ffi × ffi_next × List mlstring × List io_event) ⊕ (List io_event) := fun
    | .Mem x0 x1 => Sum.inl ((x0, x1))
    | .FFI_split => Sum.inr (Sum.inl (()))
    | .FFI_part x0 x1 x2 x3 => Sum.inr (Sum.inr (Sum.inl ((x0, x1, x2, x3))))
    | .FFI_full x0 => Sum.inr (Sum.inr (Sum.inr ((x0))))
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_, _⟩ | ⟨⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ <;> rfl⟩⟩

/- HOL4: (∀a. heap_part_ABS (heap_part_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_part_REP (heap_part_ABS r) = r -/
def heap_part_ABS := Aux.heap_partChoice.abs
/- HOL4: (∀a. heap_part_ABS (heap_part_REP a) = a) ∧ ∀r. (λx. T) r ⇔ heap_part_REP (heap_part_ABS r) = r -/
def heap_part_REP := Aux.heap_partChoice.rep
/- HOL4: heap_part_CONS = heap_part_ABS -/
def heap_part_CONS := Aux.heap_partChoice.abs


/- HOL4: Type heap = ``:heap_part set`` -/
abbrev heap := set heap_part
/- HOL4: Type hprop = ``:heap -> bool`` -/
abbrev hprop := heap → Prop

/- HOL4: Datatype:
  res = Val v
      | Exn v
      | FFIDiv mlstring (word8 list) (word8 list)
      | Div (io_event llist) -/
inductive res where
  | Val : v → res
  | Exn : v → res
  | FFIDiv : mlstring → List word8 → List word8 → res
  | Div : llist io_event → res
export res (Val Exn FFIDiv Div)

/- HOL4: (∀a0 f f0 f1 f2. res_CASE (Val a0) f f0 f1 f2 = f a0) ∧ (∀a0 f f0 f1 f2. res_CASE (Exn a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 a1 a2 f f0 f1 f2. res_CASE (FFIDiv a0 a1 a2) f f0 f1 f2 = f1 a0 a1 a2) ∧
  ∀a0 f f0 f1 f2. res_CASE (Div a0) f f0 f1 f2 = f2 a0 -/
def res_CASE {ρ : Type} (x : res)
    (f0 : v → ρ)
    (f1 : v → ρ)
    (f2 : mlstring → List word8 → List word8 → ρ)
    (f3 : llist io_event → ρ) : ρ :=
  match x with
  | .Val x0 => f0 x0
  | .Exn x0 => f1 x0
  | .FFIDiv x0 x1 x2 => f2 x0 x1 x2
  | .Div x0 => f3 x0

/- HOL4: (∀a0. res_size (Val a0) = 1 + v_size a0) ∧ (∀a0. res_size (Exn a0) = 1 + v_size a0) ∧
  (∀a0 a1 a2. res_size (FFIDiv a0 a1 a2) = 1 + (mlstring_size a0 + (list_size w2n a1 + list_size w2n a2))) ∧
  ∀a0. res_size (Div a0) = 1 -/
def res_size : res → Nat
  | .Val x0 => 1 + v_size x0
  | .Exn x0 => 1 + v_size x0
  | .FFIDiv x0 x1 x2 => 1 + (mlstring_size x0 + (list_size BitVec.toNat x1 + list_size BitVec.toNat x2))
  | .Div x0 => 1

/- HOL4: (∀a. res_ABS (res_REP a) = a) ∧ ∀r. (λx. T) r ⇔ res_REP (res_ABS r) = r -/
structure Aux.resBij where
  abs : (v) ⊕ (v) ⊕ (mlstring × List word8 × List word8) ⊕ (llist io_event) → res
  rep : res → (v) ⊕ (v) ⊕ (mlstring × List word8 × List word8) ⊕ (llist io_event)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.resChoice : Aux.resBij :=
  let a : (v) ⊕ (v) ⊕ (mlstring × List word8 × List word8) ⊕ (llist io_event) → res := fun
    | Sum.inl ((x0)) => .Val x0
    | Sum.inr (Sum.inl ((x0))) => .Exn x0
    | Sum.inr (Sum.inr (Sum.inl ((x0, x1, x2)))) => .FFIDiv x0 x1 x2
    | Sum.inr (Sum.inr (Sum.inr ((x0)))) => .Div x0
  let r : res → (v) ⊕ (v) ⊕ (mlstring × List word8 × List word8) ⊕ (llist io_event) := fun
    | .Val x0 => Sum.inl ((x0))
    | .Exn x0 => Sum.inr (Sum.inl ((x0)))
    | .FFIDiv x0 x1 x2 => Sum.inr (Sum.inr (Sum.inl ((x0, x1, x2))))
    | .Div x0 => Sum.inr (Sum.inr (Sum.inr ((x0))))
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ | ⟨_⟩ | ⟨_, _, _⟩ | ⟨_⟩ <;> rfl⟩⟩

/- HOL4: (∀a. res_ABS (res_REP a) = a) ∧ ∀r. (λx. T) r ⇔ res_REP (res_ABS r) = r -/
def res_ABS := Aux.resChoice.abs
/- HOL4: (∀a. res_ABS (res_REP a) = a) ∧ ∀r. (λx. T) r ⇔ res_REP (res_ABS r) = r -/
def res_REP := Aux.resChoice.rep
/- HOL4: res_CONS = res_ABS -/
def res_CONS := Aux.resChoice.abs


/- HOL4: Type ffi_proj = ``: ('ffi -> (mlstring |-> ffi)) # ((mlstring list # ffi_next) list)`` -/
abbrev ffi_proj (φ : Type) := (φ → fmap mlstring ffi) × List (List mlstring × ffi_next)

/- HOL4: Definition SPLIT3_def:
  SPLIT3 (s:'a set) (u,v,w) =
    ((u UNION v UNION w = s) /\
     DISJOINT u v /\ DISJOINT v w /\ DISJOINT u w) -/
def SPLIT3 (s : set α) (p : set α × set α × set α) :=
  let (u,v₁,w) := p
  UNION (UNION u v₁) w = s ∧ DISJOINT u v₁ ∧ DISJOINT v₁ w ∧ DISJOINT u w

/- HOL4: Definition STARPOST_def:
  STARPOST (Q: res -> hprop) (H: hprop) =
    \r. (Q r) * H -/
def STARPOST (Q : res → hprop) (H : hprop) := fun r => STAR (Q r) H
/- HOL4: Definition SEP_IMPPOST_def:
  SEP_IMPPOST (Q1: res -> hprop) (Q2: res -> hprop) =
    !r. SEP_IMP (Q1 r) (Q2 r) -/
def SEP_IMPPOST (P Q : res → hprop) :=
  ∀ x, SEP_IMP (P x) (Q x)
/- HOL4: Definition SEP_IMPPOSTv_def:
  SEP_IMPPOSTv (Q1: res -> hprop) (Q2: res -> hprop) =
    !v. SEP_IMP (Q1 (Val v)) (Q2 (Val v)) -/
def SEP_IMPPOSTv (P Q : res → hprop) :=
  ∀ x, SEP_IMP (P (Val x)) (Q (Val x))
/- HOL4: Definition SEP_IMPPOSTe_def:
  SEP_IMPPOSTe (Q1: res -> hprop) (Q2: res -> hprop) =
    !e. SEP_IMP (Q1 (Exn e)) (Q2 (Exn e)) -/
def SEP_IMPPOSTe (P Q : res → hprop) :=
  ∀ x, SEP_IMP (P (Exn x)) (Q (Exn x))
/- HOL4: Definition SEP_IMPPOSTf_def:
  SEP_IMPPOSTf (Q1: res -> hprop) (Q2: res -> hprop) =
    !name conf bytes. SEP_IMP (Q1 (FFIDiv name conf bytes)) (Q2 (FFIDiv name conf bytes)) -/
def SEP_IMPPOSTf (P Q : res → hprop) :=
  ∀ x y z, SEP_IMP (P (FFIDiv x y z)) (Q (FFIDiv x y z))
/- HOL4: Definition SEP_IMPPOSTd_def:
  SEP_IMPPOSTd (Q1: res -> hprop) (Q2: res -> hprop) =
    !io. SEP_IMP (Q1 (Div io)) (Q2 (Div io)) -/
def SEP_IMPPOSTd (P Q : res → hprop) :=
  ∀ x, SEP_IMP (P (Div x)) (Q (Div x))

/- HOL4: Definition SEP_IMPPOSTv_inv_def:
  SEP_IMPPOSTv_inv (Q1: res -> hprop) (Q2: res -> hprop) =
    (SEP_IMPPOSTe Q1 Q2 /\ SEP_IMPPOSTf Q1 Q2 /\ SEP_IMPPOSTd Q1 Q2) -/
def SEP_IMPPOSTv_inv (P Q : res → hprop) := SEP_IMPPOSTe P Q ∧ SEP_IMPPOSTf P Q ∧ SEP_IMPPOSTd P Q
/- HOL4: Definition SEP_IMPPOSTe_inv_def:
  SEP_IMPPOSTe_inv (Q1: res -> hprop) (Q2: res -> hprop) =
    (SEP_IMPPOSTv Q1 Q2 /\ SEP_IMPPOSTf Q1 Q2 /\ SEP_IMPPOSTd Q1 Q2) -/
def SEP_IMPPOSTe_inv (P Q : res → hprop) := SEP_IMPPOSTv P Q ∧ SEP_IMPPOSTf P Q ∧ SEP_IMPPOSTd P Q
/- HOL4: Definition GC_def:
  GC: hprop = SEP_EXISTS H. H -/
def GC : hprop := SEP_EXISTS id
/- HOL4: Definition POST_def:
  POST (Qv: v -> hprop) (Qe: v -> hprop) (Qf: mlstring -> word8 list -> word8 list -> hprop) (Qd: io_event llist -> bool) = \r.
    case r of
     | Val v => Qv v
     | Exn e => Qe e
     | FFIDiv name conf bytes => Qf name conf bytes
     | Div io => cond (Qd io) -/
def POST (a b : v → hprop) (c : mlstring → List word8 → List word8 → hprop)
    (d : llist io_event → Prop) : res → hprop
  | .Val x => a x
  | .Exn x => b x
  | .FFIDiv n x y => c n x y
  | .Div l => set_sep.cond (d l)
/- HOL4: ∀Qv. $POSTv Qv = POST Qv (λe. &F) (λname conf bytes. &F) (λio. F) -/
def POSTv (qv : v → hprop) :=
  POST qv (fun _ => set_sep.cond False) (fun _ _ _ => set_sep.cond False) (fun _ => False)
/- HOL4: ∀Qe. $POSTe Qe = POST (λv. &F) Qe (λname conf bytes. &F) (λio. F) -/
def POSTe (qe : v → hprop) :=
  POST (fun _ => set_sep.cond False) qe (fun _ _ _ => set_sep.cond False) (fun _ => False)
/- HOL4: ∀Qf. $POSTf Qf = POST (λv. &F) (λe. &F) Qf (λio. F) -/
def POSTf (qf : mlstring → List word8 → List word8 → hprop) :=
  POST (fun _ => set_sep.cond False) (fun _ => set_sep.cond False) qf (fun _ => False)
/- HOL4: ∀Qd. $POSTd Qd = POST (λv. &F) (λe. &F) (λname conf bytes. &F) Qd -/
def POSTd (qd : llist io_event → Prop) :=
  POST (fun _ => set_sep.cond False) (fun _ => set_sep.cond False) (fun _ _ _ => set_sep.cond False) qd
/- HOL4: Definition POSTve_def:
  POSTve (Qv: v -> hprop) (Qe: v -> hprop) =
    POST Qv Qe (\name conf bytes. cond F) (\io. F) -/
def POSTve (qv : v → hprop)(qe : v → hprop) :=
  POST qv qe (fun _ _ _ => set_sep.cond False) (fun _ => False)
/- HOL4: Definition POSTvd_def:
  POSTvd (Qv: v -> hprop) (Qd: io_event llist -> bool) =
    POST Qv (\e. cond F) (\name conf bytes. cond F) Qd -/
def POSTvd (qv : v → hprop)(qd : llist io_event → Prop) :=
  POST qv (fun _ => set_sep.cond False) (fun _ _ _ => set_sep.cond False) qd
/- HOL4: Definition POSTed_def:
  POSTed (Qe: v -> hprop) (Qd: io_event llist -> bool) =
    POST (\v. cond F) Qe (\name conf bytes. cond F) Qd -/
def POSTed (qe : v → hprop)(qd : llist io_event → Prop) :=
  POST (fun _ => set_sep.cond False) qe (fun _ _ _ => set_sep.cond False) qd

/- HOL4: Definition POST_F_def:
  POST_F (r: res): hprop = cond F -/
def POST_F (_ : res) : hprop := set_sep.cond False
/- HOL4: Definition cond_eq_def:
  cond_eq v = \x. cond (x = v) -/
def cond_eq (a x : α) : set (set β) := set_sep.cond (x = a)
/- HOL4: Definition cell_def:
  cell l v = one (Mem l v) -/
def cell (l : loc) (x : store_v v) := one (Mem l x)
/- HOL4: Definition REF_def:
  REF rv xv =
    SEP_EXISTS loc. cond (rv = Loc T loc) * cell loc (Refv xv) -/
def REF (r : v) (x : v) : hprop :=
  SEP_EXISTS fun l => STAR (set_sep.cond (r = Loc True l)) (cell l (Refv x))
/- HOL4: Definition ARRAY_def:
  ARRAY av vl =
    SEP_EXISTS loc. cond (av = Loc T loc) * cell loc (Varray vl) -/
def ARRAY (r : v) (x : List v) : hprop :=
  SEP_EXISTS fun l => STAR (set_sep.cond (r = Loc True l)) (cell l (Varray x))
/- HOL4: Definition W8ARRAY_def:
  W8ARRAY av wl =
    SEP_EXISTS loc. cond (av = Loc T loc) * cell loc (W8array wl) -/
def W8ARRAY (r : v) (x : List word8) : hprop :=
  SEP_EXISTS fun l => STAR (set_sep.cond (r = Loc True l)) (cell l (W8array x))

/- HOL4: Definition bytes_to_bits_def:
  bytes_to_bits ([]:word8 list) = [] /\
  bytes_to_bits (w::ws) = GENLIST (\i. w ' i) 8 ++ bytes_to_bits ws -/
def bytes_to_bits : List word8 → List Prop
  | [] => []
  | w :: ws => GENLIST (fcp_index w) 8 ++ bytes_to_bits ws
/- HOL4: Definition BITS_BYTES_def:
  BITS_BYTES (bs:bool list) ws <=> bs = bytes_to_bits ws -/
def BITS_BYTES (bs : List Prop) (ws : List word8) := bs = bytes_to_bits ws
/- HOL4: Definition BITARRAY_def:
  BITARRAY rv bs = SEP_EXISTS ws. W8ARRAY rv ws * cond (BITS_BYTES bs ws) -/
def BITARRAY (r : v) (bs : List Prop) :=
  SEP_EXISTS fun ws => STAR (W8ARRAY r ws) (set_sep.cond (BITS_BYTES bs ws))
/- HOL4: Definition IO_def:
  IO s u ns = SEP_EXISTS events. one (FFI_part s u ns events) * cond (~MEM «» ns) -/
def IO (s : ffi) (u : ffi_next) (ns : List mlstring) :=
  SEP_EXISTS fun events => STAR (one (FFI_part s u ns events)) (set_sep.cond (implode [] ∉ ns))
/- HOL4: Definition IOx_def:
  IOx (encode,decode,ls) s =
    IO (encode s) (mk_ffi_next (encode,decode,ls)) (MAP FST ls) -/
def IOx (p : (α → ffi) × (ffi → Option β) ×
    List (mlstring × (List word8 → List word8 → β → Option (ffi_result α)))) (s : α) :=
  IO (p.1 s) (mk_ffi_next p) (p.2.2.map Prod.fst)
/- HOL4: Definition mk_proj1_def:
  mk_proj1 (encode,decode,ls) s =
    MAP (λx. (x, encode s)) (MAP FST ls) -/
def mk_proj1 (p : (α → β) × γ × List (δ × ε)) (s : α) :=
  p.2.2.map fun x => (x.1, p.1 s)
/- HOL4: Definition mk_proj2_def:
  mk_proj2 (encode,decode,ls) =
    (MAP FST ls, mk_ffi_next (encode,decode,ls)) -/
def mk_proj2 (p : (α → β) × (γ → Option δ) × List (ε × (ζ → η → δ → Option (ffi_result α)))) :=
  (p.2.2.map Prod.fst, mk_ffi_next p)

/- HOL4: !xs ys.
      encode_list f xs = encode_list f ys /\
      (!x y. f x = f y <=> x = y) ==>
      xs = ys -/
theorem encode_list_11 (f : α → ffi) :
    ∀ xs ys, encode_list f xs = encode_list f ys ∧ (∀ x y, f x = f y ↔ x = y) → xs = ys := by
  rintro xs ys ⟨h, hf⟩
  have he := cfFFIType.Aux.enc.property (.list (xs.map f)) (.list (ys.map f)) h
  injection he with he
  clear h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, hf] at he
      rw [he.1, ih ys he.2]

/- HOL4: ∀x y. encode_option f x = encode_option f y ∧ (∀x y. f x = f y ⇔ x = y) ⇒ x = y -/
theorem encode_option_11 (f : α → ffi) :
    ∀ x y, encode_option f x = encode_option f y ∧ (∀ x y, f x = f y ↔ x = y) → x = y := by
  rintro x y h
  have he := encode_list_11 f x.toList y.toList h
  cases x <;> cases y <;> simp_all

/- HOL4: ∀x y. encode_bool x = encode_bool y ⇔ x = y -/
theorem encode_bool_11 :
    ∀ x y, encode_bool x = encode_bool y ↔ (x ↔ y) := by
  intro x y
  constructor
  · intro h
    have he := cfFFIType.Aux.enc.property (.num (if x then 1 else 0)) (.num (if y then 1 else 0)) h
    by_cases hx : x <;> by_cases hy : y <;> simp_all
  · intro h
    rw [propext h]

/- HOL4: ∀x y. encode_int x = encode_int y ⇔ x = y -/
theorem encode_int_11 :
    ∀ x y, encode_int x = encode_int y ↔ x = y := by
  intro x y
  constructor
  · intro h
    have he := cfFFIType.Aux.enc.property (.cons (encode_bool (0 ≤ x)) (Num x.natAbs))
      (.cons (encode_bool (0 ≤ y)) (Num y.natAbs)) h
    injection he with hs hn
    have sign := (encode_bool_11 _ _).mp hs
    have mag := cfFFIType.Aux.enc.property (.num x.natAbs) (.num y.natAbs) hn
    injection mag
    omega
  · exact congrArg encode_int

/- HOL4: !h h1 h2. SPLIT h (h1, h2) ==> SPLIT3 h (h1, h2, {}) -/
end cfHeapsBase

namespace Aux.M5PartB
open HOL
variable {α : Type}

theorem emptyL (s : set α) : UNION EMPTY s = s := by
  funext x
  simp [UNION, EMPTY]

theorem emptyR (s : set α) : UNION s EMPTY = s := by
  funext x
  simp [UNION, EMPTY]

theorem disjL (s : set α) : DISJOINT EMPTY s := by
  funext x
  simp [INTER, EMPTY]

theorem disjR (s : set α) : DISJOINT s EMPTY := by
  funext x
  simp [INTER, EMPTY]

end Aux.M5PartB

namespace cfHeapsBase
open HOL mlstring semanticPrimitives set_sep
open cfFFIType (ffi Num Cons)
open ffi (io_event io_event_size)
variable {α β γ δ ε ζ η : Type}

theorem SPLIT3_of_SPLIT_emp3 :
    ∀ h h1 h2 : set α, SPLIT h (h1, h2) → SPLIT3 h (h1, h2, EMPTY) := by
  simp [SPLIT3, SPLIT, Aux.M5PartB.emptyR, Aux.M5PartB.disjR]

/- HOL4: !h h1 h3. SPLIT h (h1, h3) ==> SPLIT3 h (h1, {}, h3) -/
theorem SPLIT3_of_SPLIT_emp2 :
    ∀ h h1 h3 : set α, SPLIT h (h1, h3) → SPLIT3 h (h1, EMPTY, h3) := by
  simp [SPLIT3, SPLIT, Aux.M5PartB.emptyR, Aux.M5PartB.disjR, Aux.M5PartB.disjL]

/- HOL4: !h h1 h2 h3. SPLIT3 h (h1, h2, h3) ==> SPLIT3 h (h1, h3, h2) -/
theorem SPLIT3_swap23 :
    ∀ h h1 h2 h3 : set α, SPLIT3 h (h1, h2, h3) → SPLIT3 h (h1, h3, h2) := by
  rintro h a b c ⟨e, ab, bc, ac⟩
  refine ⟨?_, ac, ?_, ab⟩
  · rw [← e]
    funext x
    simp [UNION, or_assoc, or_left_comm, or_comm]
  · unfold DISJOINT at *
    rw [← bc]
    funext x
    simp [INTER, and_comm]

/- HOL4: !h h'. SPLIT h ({}, h') = (h' = h) -/
theorem SPLIT_emp1 :
    ∀ h h' : set α, SPLIT h (EMPTY, h') ↔ h' = h := by
  simp [SPLIT, Aux.M5PartB.emptyL, Aux.M5PartB.disjL]

/- HOL4: !h h'. SPLIT h (h', {}) = (h' = h) -/
theorem SPLIT_emp2 :
    ∀ h h' : set α, SPLIT h (h', EMPTY) ↔ h' = h := by
  simp [SPLIT, Aux.M5PartB.emptyR, Aux.M5PartB.disjR]

/- HOL4: !h h1 h2. SPLIT3 h ({}, h1, h2) = SPLIT h (h1, h2) -/
theorem SPLIT3_emp1 :
    ∀ h h1 h2 : set α, SPLIT3 h (EMPTY, h1, h2) ↔ SPLIT h (h1, h2) := by
  simp [SPLIT3, SPLIT, Aux.M5PartB.emptyL, Aux.M5PartB.disjL]

/- HOL4: !h h1 h2. SPLIT3 h (h1,h2,{}) = SPLIT h (h1,h2) -/
theorem SPLIT3_emp3 :
    ∀ h h1 h2 : set α, SPLIT3 h (h1, h2, EMPTY) ↔ SPLIT h (h1, h2) := by
  simp [SPLIT3, SPLIT, Aux.M5PartB.emptyR, Aux.M5PartB.disjR]

/- HOL4: !h h1 h2 h3. SPLIT3 h (h1, h2, h3) ==> SPLIT h (h1, h2 UNION h3) -/
theorem SPLIT_of_SPLIT3_2u3 :
    ∀ h h1 h2 h3 : set α, SPLIT3 h (h1, h2, h3) → SPLIT h (h1, UNION h2 h3) := by
  rintro h a b c ⟨e, ab, _, ac⟩
  constructor
  · rw [← e]
    funext x
    simp [UNION, or_assoc]
  · funext x
    have h1 := congrFun ab x
    have h2 := congrFun ac x
    simp [INTER, UNION, EMPTY] at *
    grind

/- HOL4: !Q. Q *+ emp = Q -/
theorem STARPOST_emp :
    ∀ Q, STARPOST Q emp = Q := by
  intro Q
  funext r h
  apply propext
  constructor
  · rintro ⟨a, b, sp, ha, hb⟩
    change b = EMPTY at hb
    subst b
    rwa [← (SPLIT_emp2 _ _).mp sp]
  · exact fun hh => ⟨h, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hh, rfl⟩

/- HOL4: !H' R.
     (emp ==>> H') ==>
     (R ==>> H' * R) -/
theorem SEP_IMP_frame_single_l :
    ∀ H' R : set (set α), SEP_IMP emp H' → SEP_IMP R (STAR H' R) := by
  exact fun _ _ he h hh => ⟨EMPTY, h, (SPLIT_emp1 _ _).mpr rfl, he _ rfl, hh⟩

/- HOL4: !H R.
     (H ==>> emp) ==>
     (H * R ==>> R) -/
theorem SEP_IMP_frame_single_r :
    ∀ H R : set (set α), SEP_IMP H emp → SEP_IMP (STAR H R) R := by
  rintro H R he h ⟨a, b, sp, ha, hb⟩
  have e : a = EMPTY := he _ ha
  subst a
  rwa [← (SPLIT_emp1 _ _).mp sp]

/- HOL4: !H H' l v v'.
     (v = v') /\ (H ==>> H') ==>
     (H * l ~~>> v ==>> H' * l ~~>> v') -/
theorem SEP_IMP_cell_frame :
    ∀ H H' l v v', v = v' ∧ SEP_IMP H H' →
      SEP_IMP (STAR H (cell l v)) (STAR H' (cell l v')) := by
  rintro H H' _ _ _ ⟨rfl, hi⟩
  rintro h ⟨a,b,s,ha,hb⟩
  exact ⟨a,b,s,hi _ ha,hb⟩

/- HOL4: !H' l v v'.
     (v = v') /\ (emp ==>> H') ==>
     (l ~~>> v ==>> H' * l ~~>> v') -/
theorem SEP_IMP_cell_frame_single_l :
    ∀ H' l v v', v = v' ∧ SEP_IMP emp H' →
      SEP_IMP (cell l v) (STAR H' (cell l v')) := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_l _ _ hi

/- HOL4: !H l v v'.
     (v = v') /\ (H ==>> emp) ==>
     (H * l ~~>> v ==>> l ~~>> v') -/
theorem SEP_IMP_cell_frame_single_r :
    ∀ H l v v', v = v' ∧ SEP_IMP H emp →
      SEP_IMP (STAR H (cell l v)) (cell l v') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_r _ _ hi

/- HOL4: !H l v v'.
     (v = v') /\ (emp ==>> emp) ==>
     (l ~~>> v ==>> l ~~>> v') -/
theorem SEP_IMP_cell_frame_single :
    ∀ (_H : α) l v v', v = v' ∧ SEP_IMP (@emp β) emp →
      SEP_IMP (cell l v) (cell l v') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact fun _ h => h

/- HOL4: !H H' r v v'.
     (v = v') /\ (H ==>> H') ==>
     (H * r ~~> v ==>> H' * r ~~> v') -/
theorem SEP_IMP_REF_frame :
    ∀ H H' r v v', v = v' ∧ SEP_IMP H H' →
      SEP_IMP (STAR H (REF r v)) (STAR H' (REF r v')) := by
  rintro H H' _ _ _ ⟨rfl, hi⟩
  rintro h ⟨a,b,s,ha,hb⟩
  exact ⟨a,b,s,hi _ ha,hb⟩

/- HOL4: !H' r v v'.
     (v = v') /\ (emp ==>> H') ==>
     (r ~~> v ==>> H' * r ~~> v') -/
theorem SEP_IMP_REF_frame_single_l :
    ∀ H' r v v', v = v' ∧ SEP_IMP emp H' →
      SEP_IMP (REF r v) (STAR H' (REF r v')) := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_l _ _ hi

/- HOL4: !H r v v'.
     (v = v') /\ (H ==>> emp) ==>
     (H * r ~~> v ==>> r ~~> v') -/
theorem SEP_IMP_REF_frame_single_r :
    ∀ H r v v', v = v' ∧ SEP_IMP H emp →
      SEP_IMP (STAR H (REF r v)) (REF r v') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_r _ _ hi

/- HOL4: !H r v v'.
     (v = v') /\ (emp ==>> emp) ==>
     (r ~~> v ==>> r ~~> v') -/
theorem SEP_IMP_REF_frame_single :
    ∀ (_H : α) r v v', v = v' ∧ SEP_IMP (@emp β) emp →
      SEP_IMP (REF r v) (REF r v') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact fun _ h => h

/- HOL4: !H H' a vl vl'.
     (vl = vl') /\ (H ==>> H') ==>
     (H * ARRAY a vl ==>> H' * ARRAY a vl') -/
theorem SEP_IMP_ARRAY_frame :
    ∀ H H' a vl vl', vl = vl' ∧ SEP_IMP H H' →
      SEP_IMP (STAR H (ARRAY a vl)) (STAR H' (ARRAY a vl')) := by
  rintro H H' _ _ _ ⟨rfl, hi⟩
  rintro h ⟨a,b,s,ha,hb⟩
  exact ⟨a,b,s,hi _ ha,hb⟩

/- HOL4: !H' a vl vl'.
     (vl = vl') /\ (emp ==>> H') ==>
     (ARRAY a vl ==>> H' * ARRAY a vl') -/
theorem SEP_IMP_ARRAY_frame_single_l :
    ∀ H' a vl vl', vl = vl' ∧ SEP_IMP emp H' →
      SEP_IMP (ARRAY a vl) (STAR H' (ARRAY a vl')) := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_l _ _ hi

/- HOL4: !H a vl vl'.
     (vl = vl') /\ (H ==>> emp) ==>
     (H * ARRAY a vl ==>> ARRAY a vl') -/
theorem SEP_IMP_ARRAY_frame_single_r :
    ∀ H a vl vl', vl = vl' ∧ SEP_IMP H emp →
      SEP_IMP (STAR H (ARRAY a vl)) (ARRAY a vl') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_r _ _ hi

/- HOL4: !H a vl vl'.
     (vl = vl') /\ (emp ==>> emp) ==>
     (ARRAY a vl ==>> ARRAY a vl') -/
theorem SEP_IMP_ARRAY_frame_single :
    ∀ (_H : α) a vl vl', vl = vl' ∧ SEP_IMP (@emp β) emp →
      SEP_IMP (ARRAY a vl) (ARRAY a vl') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact fun _ h => h

/- HOL4: !H H' a wl wl'.
     (wl = wl') /\ (H ==>> H') ==>
     (H * W8ARRAY a wl ==>> H' * W8ARRAY a wl') -/
theorem SEP_IMP_W8ARRAY_frame :
    ∀ H H' a wl wl', wl = wl' ∧ SEP_IMP H H' →
      SEP_IMP (STAR H (W8ARRAY a wl)) (STAR H' (W8ARRAY a wl')) := by
  rintro H H' _ _ _ ⟨rfl, hi⟩
  rintro h ⟨a,b,s,ha,hb⟩
  exact ⟨a,b,s,hi _ ha,hb⟩

/- HOL4: !H' a wl wl'.
     (wl = wl') /\ (emp ==>> H') ==>
     (W8ARRAY a wl ==>> H' * W8ARRAY a wl') -/
theorem SEP_IMP_W8ARRAY_frame_single_l :
    ∀ H' a wl wl', wl = wl' ∧ SEP_IMP emp H' →
      SEP_IMP (W8ARRAY a wl) (STAR H' (W8ARRAY a wl')) := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_l _ _ hi

/- HOL4: !H a wl wl'.
     (wl = wl') /\ (H ==>> emp) ==>
     (H * W8ARRAY a wl ==>> W8ARRAY a wl') -/
theorem SEP_IMP_W8ARRAY_frame_single_r :
    ∀ H a wl wl', wl = wl' ∧ SEP_IMP H emp →
      SEP_IMP (STAR H (W8ARRAY a wl)) (W8ARRAY a wl') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact SEP_IMP_frame_single_r _ _ hi

/- HOL4: !H a wl wl'.
     (wl = wl') /\ (emp ==>> emp) ==>
     (W8ARRAY a wl ==>> W8ARRAY a wl') -/
theorem SEP_IMP_W8ARRAY_frame_single :
    ∀ (_H : α) a wl wl', wl = wl' ∧ SEP_IMP (@emp β) emp →
      SEP_IMP (W8ARRAY a wl) (W8ARRAY a wl') := by
  rintro H _ _ _ ⟨rfl, hi⟩
  exact fun _ h => h

/- HOL4: !H H' idx st u st' u'.
     (st = st' /\ u = u') /\ (H ==>> H') ==>
     (H * IO st u idx ==>> H' * IO st' u' idx) -/
theorem SEP_IMP_IO_frame :
    ∀ H H' idx st u st' u', (st = st' ∧ u = u') ∧ SEP_IMP H H' →
      SEP_IMP (STAR H (IO st u idx)) (STAR H' (IO st' u' idx)) := by
  rintro H H' _ _ _ _ _ ⟨⟨rfl, rfl⟩, hi⟩
  rintro h ⟨a,b,s,ha,hb⟩
  exact ⟨a,b,s,hi _ ha,hb⟩

/- HOL4: !H' idx st u st' u'.
     (st = st' /\ u = u') /\ (emp ==>> H') ==>
     (IO st u idx ==>> H' * IO st' u' idx) -/
theorem SEP_IMP_IO_frame_single_l :
    ∀ H' idx st u st' u', (st = st' ∧ u = u') ∧ SEP_IMP emp H' →
      SEP_IMP (IO st u idx) (STAR H' (IO st' u' idx)) := by
  rintro H _ _ _ _ _ ⟨⟨rfl, rfl⟩, hi⟩
  exact SEP_IMP_frame_single_l _ _ hi

/- HOL4: !H idx st u st' u'.
     (st = st' /\ u = u') /\ (H ==>> emp) ==>
     (H * IO st u idx ==>> IO st' u' idx) -/
theorem SEP_IMP_IO_frame_single_r :
    ∀ H idx st u st' u', (st = st' ∧ u = u') ∧ SEP_IMP H emp →
      SEP_IMP (STAR H (IO st u idx)) (IO st' u' idx) := by
  rintro H _ _ _ _ _ ⟨⟨rfl, rfl⟩, hi⟩
  exact SEP_IMP_frame_single_r _ _ hi

/- HOL4: !idx st u st' u'.
     (st = st' /\ u = u') /\ (emp ==>> emp) ==>
     (IO st u idx ==>> IO st' u' idx) -/
theorem SEP_IMP_IO_frame_single :
    ∀ idx st u st' u', (st = st' ∧ u = u') ∧ SEP_IMP (@emp α) emp →
      SEP_IMP (IO st u idx) (IO st' u' idx) := by
  rintro H _ _ _ _ ⟨⟨rfl, rfl⟩, hi⟩
  exact fun _ h => h

/- HOL4: SEP_F = &F -/
theorem SEP_F_to_cond : @SEP_F (set α) = set_sep.cond False := by
  funext h
  simp [SEP_F, set_sep.cond]

/- HOL4: GC * GC = GC -/
theorem GC_STAR_GC : STAR GC GC = GC := by
  funext h
  exact propext ⟨fun _ => ⟨fun _ => True, trivial⟩, fun hg =>
    ⟨h, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hg, fun _ => True, trivial⟩⟩

/- HOL4: !Q1 Q2.
      (Q1 ==+> Q2) <=>
      (!v. Q1 (Val v) ==>> Q2 (Val v)) /\
      (!v. Q1 (Exn v) ==>> Q2 (Exn v)) /\
      (!name conf bytes. Q1 (FFIDiv name conf bytes) ==>> Q2 (FFIDiv name conf bytes)) /\
      (!io. Q1 (Div io) ==>> Q2 (Div io)) -/
theorem SEP_IMPPOST_unfold :
    ∀ Q1 Q2, SEP_IMPPOST Q1 Q2 ↔
      (∀ x, SEP_IMP (Q1 (Val x)) (Q2 (Val x))) ∧
      (∀ x, SEP_IMP (Q1 (Exn x)) (Q2 (Exn x))) ∧
      (∀ name conf bytes, SEP_IMP (Q1 (FFIDiv name conf bytes)) (Q2 (FFIDiv name conf bytes))) ∧
      (∀ io, SEP_IMP (Q1 (Div io)) (Q2 (Div io))) := by
  intro P Q
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _, fun _ _ _ => h _, fun _ => h _⟩
  · rintro ⟨a,b,c,d⟩ r
    cases r with
    | Val x => exact a x
    | Exn x => exact b x
    | FFIDiv n x y => exact c n x y
    | Div x => exact d x

/- HOL4: !H H' P.
     (P ==> H ==>> H') ==>
     (H * cond P ==>> H') -/
theorem hpull_prop :
    ∀ (H H' : set (set α)) (P : Prop), (P → SEP_IMP H H') → SEP_IMP (STAR H (set_sep.cond P)) H' := by
  rintro H K P f h ⟨a,b,s,ha,hb,p⟩
  subst b
  exact f p h ((SPLIT_emp2 _ _).mp s ▸ ha)

/- HOL4: !H' P.
     (P ==> emp ==>> H') ==>
     (cond P ==>> H') -/
theorem hpull_prop_single :
    ∀ (H' : set (set α)) (P : Prop), (P → SEP_IMP emp H') → SEP_IMP (set_sep.cond P) H' := by
  exact fun _ _ f h hp => f hp.2 h hp.1

/- HOL4: !A H' J.
     (!x. (J x) ==>> H') ==>
     ($SEP_EXISTS J ==>> H') -/
theorem hpull_exists_single :
    ∀ (_A : α) (H' : set (set β)) (J : γ → set (set β)),
      (∀ x, SEP_IMP (J x) H') → SEP_IMP (SEP_EXISTS J) H' := by
  rintro _ _ _ f h ⟨x,hx⟩
  exact f x h hx

/- HOL4: !H1 H2 H1' H2'. (H1 = H2) ==> (H1' = H2') ==> (H1 ==>> H1') = (H2 ==>> H2') -/
theorem SEP_IMP_rew :
    ∀ H1 H2 H1' H2' : set (set α), H1 = H2 → H1' = H2' → (SEP_IMP H1 H1' ↔ SEP_IMP H2 H2') := by
  rintro _ _ _ _ rfl rfl
  rfl

/- HOL4: !H' H P.
     P /\ (H' ==>> H) ==>
     (H' ==>> H * cond P) -/
theorem hsimpl_prop :
    ∀ (H' H : set (set α)) P, P ∧ SEP_IMP H' H → SEP_IMP H' (STAR H (set_sep.cond P)) := by
  exact fun _ _ _ hp h hh => ⟨h, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hp.2 _ hh, rfl, hp.1⟩

/- HOL4: !H' P.
     P /\ (H' ==>> emp) ==>
     (H' ==>> cond P) -/
theorem hsimpl_prop_single :
    ∀ (H' : set (set α)) P, P ∧ SEP_IMP H' emp → SEP_IMP H' (set_sep.cond P) := by
  exact fun _ _ hp h hh => ⟨hp.2 _ hh, hp.1⟩

/- HOL4: !x H' J.
     (H' ==>> J x) ==>
     (H' ==>> $SEP_EXISTS J) -/
theorem hsimpl_exists_single :
    ∀ (x : α) (H' : set (set β)) (J : α → set (set β)),
      SEP_IMP H' (J x) → SEP_IMP H' (SEP_EXISTS J) := by
  exact fun x _ _ f h hh => ⟨x, f h hh⟩

/- HOL4: !H. H ==>> GC -/
theorem hsimpl_gc :
    ∀ H, SEP_IMP H GC := by
  exact fun H _ hh => ⟨H, hh⟩

/- HOL4: !Qv Qe Qf Qd v. POST Qv Qe Qf Qd (Val v) = Qv v -/
theorem POST_Val :
    ∀ Qv Qe Qf Qd v, POST Qv Qe Qf Qd (Val v) = Qv v := by
  intros
  rfl

/- HOL4: !Qv Qe Qf Qd v. POST Qv Qe Qf Qd (Exn v) = Qe v -/
theorem POST_Exn :
    ∀ Qv Qe Qf Qd v, POST Qv Qe Qf Qd (Exn v) = Qe v := by
  intros
  rfl

/- HOL4: !Qv Qe Qf Qd name conf bytes. POST Qv Qe Qf Qd (FFIDiv name conf bytes) = Qf name conf bytes -/
theorem POST_FFIDiv :
    ∀ Qv Qe Qf Qd name conf bytes, POST Qv Qe Qf Qd (FFIDiv name conf bytes) = Qf name conf bytes := by
  intros
  rfl

/- HOL4: !Qv Qe Qf Qd io. POST Qv Qe Qf Qd (Div io) = &(Qd io) -/
theorem POST_Div :
    ∀ Qv Qe Qf Qd io, POST Qv Qe Qf Qd (Div io) = set_sep.cond (Qd io) := by
  intros
  rfl

/- HOL4: !Qv v. $POSTv Qv (Val v) = Qv v -/
theorem POSTv_Val :
    ∀ Qv v, POSTv Qv (Val v) = Qv v := by
  intros
  rfl

/- HOL4: !Qv v. $POSTv Qv (Exn v) = &F -/
theorem POSTv_Exn :
    ∀ Qv v, POSTv Qv (Exn v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv name conf bytes. $POSTv Qv (FFIDiv name conf bytes) = &F -/
theorem POSTv_FFIDiv :
    ∀ Qv name conf bytes, POSTv Qv (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv io. $POSTv Qv (Div io) = &F -/
theorem POSTv_Div :
    ∀ Qv io, POSTv Qv (Div io) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qe v. $POSTe Qe (Val v) = &F -/
theorem POSTe_Val :
    ∀ Qe v, POSTe Qe (Val v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qe v. $POSTe Qe (Exn v) = Qe v -/
theorem POSTe_Exn :
    ∀ Qe v, POSTe Qe (Exn v) = Qe v := by
  intros
  rfl

/- HOL4: !Qe name conf bytes. $POSTe Qe (FFIDiv name conf bytes) = &F -/
theorem POSTe_FFIDiv :
    ∀ Qe name conf bytes, POSTe Qe (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qe io. $POSTe Qe (Div io) = &F -/
theorem POSTe_Div :
    ∀ Qe io, POSTe Qe (Div io) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qf v. $POSTf Qf (Val v) = &F -/
theorem POSTf_Val :
    ∀ Qf v, POSTf Qf (Val v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qf v. $POSTf Qf (Exn v) = &F -/
theorem POSTf_Exn :
    ∀ Qf v, POSTf Qf (Exn v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qf name conf bytes. $POSTf Qf (FFIDiv name conf bytes) = Qf name conf bytes -/
theorem POSTf_FFIDiv :
    ∀ Qf name conf bytes, POSTf Qf (FFIDiv name conf bytes) = Qf name conf bytes := by
  intros
  rfl

/- HOL4: !Qf io. $POSTf Qf (Div io) = &F -/
theorem POSTf_Div :
    ∀ Qf io, POSTf Qf (Div io) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qd v. $POSTd Qd (Val v) = &F -/
theorem POSTd_Val :
    ∀ Qd v, POSTd Qd (Val v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qd v. $POSTd Qd (Exn v) = &F -/
theorem POSTd_Exn :
    ∀ Qd v, POSTd Qd (Exn v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qd name conf bytes. $POSTd Qd (FFIDiv name conf bytes) = &F -/
theorem POSTd_FFIDiv :
    ∀ Qd name conf bytes, POSTd Qd (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qd io. $POSTd Qd (Div io) = &(Qd io) -/
theorem POSTd_Div :
    ∀ Qd io, POSTd Qd (Div io) = set_sep.cond (Qd io) := by
  intros
  rfl

/- HOL4: !Qv Qe v. POSTve Qv Qe (Val v) = Qv v -/
theorem POSTve_Val :
    ∀ Qv Qe v, POSTve Qv Qe (Val v) = Qv v := by
  intros
  rfl

/- HOL4: !Qv Qe v. POSTve Qv Qe (Exn v) = Qe v -/
theorem POSTve_Exn :
    ∀ Qv Qe v, POSTve Qv Qe (Exn v) = Qe v := by
  intros
  rfl

/- HOL4: !Qv Qe name conf bytes. POSTve Qv Qe (FFIDiv name conf bytes) = &F -/
theorem POSTve_FFIDiv :
    ∀ Qv Qe name conf bytes, POSTve Qv Qe (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv Qe io. POSTve Qv Qe (Div io) = &F -/
theorem POSTve_Div :
    ∀ Qv Qe io, POSTve Qv Qe (Div io) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv Qd v. POSTvd Qv Qd (Val v) = Qv v -/
theorem POSTvd_Val :
    ∀ Qv Qd v, POSTvd Qv Qd (Val v) = Qv v := by
  intros
  rfl

/- HOL4: !Qv Qd v. POSTvd Qv Qd (Exn v) = &F -/
theorem POSTvd_Exn :
    ∀ Qv Qd v, POSTvd Qv Qd (Exn v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv Qd name conf bytes. POSTvd Qv Qd (FFIDiv name conf bytes) = &F -/
theorem POSTvd_FFIDiv :
    ∀ Qv Qd name conf bytes, POSTvd Qv Qd (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qv Qd io. POSTvd Qv Qd (Div io) = &(Qd io) -/
theorem POSTvd_Div :
    ∀ Qv Qd io, POSTvd Qv Qd (Div io) = set_sep.cond (Qd io) := by
  intros
  rfl

/- HOL4: !Qe Qd v. POSTed Qe Qd (Val v) = &F -/
theorem POSTed_Val :
    ∀ Qe Qd v, POSTed Qe Qd (Val v) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qe Qd v. POSTed Qe Qd (Exn v) = Qe v -/
theorem POSTed_Exn :
    ∀ Qe Qd v, POSTed Qe Qd (Exn v) = Qe v := by
  intros
  rfl

/- HOL4: !Qe Qd name conf bytes. POSTed Qe Qd (FFIDiv name conf bytes) = &F -/
theorem POSTed_FFIDiv :
    ∀ Qe Qd name conf bytes, POSTed Qe Qd (FFIDiv name conf bytes) = set_sep.cond False := by
  intros
  rfl

/- HOL4: !Qe Qd io. POSTed Qe Qd (Div io) = &(Qd io) -/
theorem POSTed_Div :
    ∀ Qe Qd io, POSTed Qe Qd (Div io) = set_sep.cond (Qd io) := by
  intros
  rfl

/- HOL4: (POSTv v. P) r h ⇔ ∃v. r = Val v ∧ P h -/
theorem POSTv_ignore (P : hprop) (r : res) (h : heap) :
    POSTv (fun _ => P) r h ↔ ∃ x, r = Val x ∧ P h := by
  cases r <;> simp [POSTv, POST, set_sep.cond]

/- HOL4: !Qe Q. $POSTe Qe ==v> Q -/
theorem SEP_IMPPOSTv_POSTe_left :
    ∀ Qe Q, SEP_IMPPOSTv (POSTe Qe) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qf Q. $POSTf Qf ==v> Q -/
theorem SEP_IMPPOSTv_POSTf_left :
    ∀ Qf Q, SEP_IMPPOSTv (POSTf Qf) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qd Q. $POSTd Qd ==v> Q -/
theorem SEP_IMPPOSTv_POSTd_left :
    ∀ Qd Q, SEP_IMPPOSTv (POSTd Qd) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qe Qd Q. POSTed Qe Qd ==v> Q -/
theorem SEP_IMPPOSTv_POSTed_left :
    ∀ Qe Qd Q, SEP_IMPPOSTv (POSTed Qe Qd) Q := by
  exact fun _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Q. $POSTv Qv ==e> Q -/
theorem SEP_IMPPOSTe_POSTv_left :
    ∀ Qv Q, SEP_IMPPOSTe (POSTv Qv) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qf Q. $POSTf Qf ==e> Q -/
theorem SEP_IMPPOSTe_POSTf_left :
    ∀ Qf Q, SEP_IMPPOSTe (POSTf Qf) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qd Q. $POSTd Qd ==e> Q -/
theorem SEP_IMPPOSTe_POSTd_left :
    ∀ Qd Q, SEP_IMPPOSTe (POSTd Qd) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qv Qd Q. POSTvd Qv Qd ==e> Q -/
theorem SEP_IMPPOSTe_POSTvd_left :
    ∀ Qv Qd Q, SEP_IMPPOSTe (POSTvd Qv Qd) Q := by
  exact fun _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Q. $POSTv Qv ==f> Q -/
theorem SEP_IMPPOSTf_POSTv_left :
    ∀ Qv Q, SEP_IMPPOSTf (POSTv Qv) Q := by
  exact fun _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qe Q. $POSTe Qe ==f> Q -/
theorem SEP_IMPPOSTf_POSTe_left :
    ∀ Qe Q, SEP_IMPPOSTf (POSTe Qe) Q := by
  exact fun _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qd Q. $POSTd Qd ==f> Q -/
theorem SEP_IMPPOSTf_POSTd_left :
    ∀ Qd Q, SEP_IMPPOSTf (POSTd Qd) Q := by
  exact fun _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Qe Q. POSTve Qv Qe ==f> Q -/
theorem SEP_IMPPOSTf_POSTve_left :
    ∀ Qv Qe Q, SEP_IMPPOSTf (POSTve Qv Qe) Q := by
  exact fun _ _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Qd Q. POSTvd Qv Qd ==f> Q -/
theorem SEP_IMPPOSTf_POSTvd_left :
    ∀ Qv Qd Q, SEP_IMPPOSTf (POSTvd Qv Qd) Q := by
  exact fun _ _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qe Qd Q. POSTed Qe Qd ==f> Q -/
theorem SEP_IMPPOSTf_POSTed_left :
    ∀ Qe Qd Q, SEP_IMPPOSTf (POSTed Qe Qd) Q := by
  exact fun _ _ _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Q. $POSTv Qv ==d> Q -/
theorem SEP_IMPPOSTd_POSTv_left :
    ∀ Qv Q, SEP_IMPPOSTd (POSTv Qv) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qe Q. $POSTe Qe ==d> Q -/
theorem SEP_IMPPOSTd_POSTe_left :
    ∀ Qe Q, SEP_IMPPOSTd (POSTe Qe) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qf Q. $POSTf Qf ==d> Q -/
theorem SEP_IMPPOSTd_POSTf_left :
    ∀ Qf Q, SEP_IMPPOSTd (POSTf Qf) Q := by
  exact fun _ _ _ _ h => h.2.elim

/- HOL4: !Qv Qe Q. POSTve Qv Qe ==d> Q -/
theorem SEP_IMPPOSTd_POSTve_left :
    ∀ Qv Qe Q, SEP_IMPPOSTd (POSTve Qv Qe) Q := by
  exact fun _ _ _ _ _ h => h.2.elim

/- HOL4: !Qv Q. $POSTv Qv =~v> Q -/
theorem SEP_IMPPOSTv_inv_POSTv_left :
    ∀ Qv Q, SEP_IMPPOSTv_inv (POSTv Qv) Q := by
  exact fun a Q => ⟨SEP_IMPPOSTe_POSTv_left a Q, SEP_IMPPOSTf_POSTv_left a Q, SEP_IMPPOSTd_POSTv_left a Q⟩

/- HOL4: !Qe Q. $POSTe Qe =~e> Q -/
theorem SEP_IMPPOSTe_inv_POSTe_left :
    ∀ Qe Q, SEP_IMPPOSTe_inv (POSTe Qe) Q := by
  exact fun a Q => ⟨SEP_IMPPOSTv_POSTe_left a Q, SEP_IMPPOSTf_POSTe_left a Q, SEP_IMPPOSTd_POSTe_left a Q⟩

/- HOL4: !ws. LENGTH (bytes_to_bits ws) = 8 * LENGTH ws -/
theorem LENGTH_bytes_to_bits :
    ∀ ws, LENGTH (bytes_to_bits ws) = 8 * LENGTH ws := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold LENGTH at *
    rw [bytes_to_bits, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

/- HOL4: !ws i. i < 8 * LENGTH ws ==>
    EL i (bytes_to_bits ws) = (EL (i DIV 8) ws) ' (i MOD 8) -/
theorem EL_bytes_to_bits :
    ∀ (ws : List word8) i, i < 8 * LENGTH ws →
      EL i (bytes_to_bits ws) = fcp_index (EL (i / 8) ws) (i % 8) := by
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro i hi
    simp only [LENGTH, List.length_cons] at hi
    by_cases h : i < 8
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [show (8+j)/8 = j/8 + 1 by omega, show (8+j)%8 = j%8 by omega, Nat.add_comm 8 j]
      exact ih j (by unfold LENGTH; omega)

/- HOL4: !ws i b. i < 8 * LENGTH ws ==>
    LUPDATE b i (bytes_to_bits ws) =
    bytes_to_bits (LUPDATE (((i MOD 8) :+ b) (EL (i DIV 8) ws)) (i DIV 8) ws) -/
end cfHeapsBase

namespace Aux.M5PartB
open HOL

theorem updatedBit (w : word8) (i j : Nat) (b : Prop) (hi : i < 8) (hj : j < 8) :
    fcp_index (FCP_UPDATE i b w) j = if i = j then b else fcp_index w j := by
  have hi' : i < dimindex (Fin 8) := by rwa [Aux.dimindex_8]
  have hj' : j < dimindex (Fin 8) := by rwa [Aux.dimindex_8]
  by_cases h : i = j
  · subst j
    by_cases hb : b <;> simp [fcp_index, FCP_UPDATE, hi', hb]
  · have e : ¬(i ≤ j ∧ j - i = 0) := by omega
    by_cases hb : b <;> simp [fcp_index, FCP_UPDATE, hi', hj', hb, h, e] <;> omega

end Aux.M5PartB

namespace cfHeapsBase
open HOL mlstring semanticPrimitives set_sep

theorem LUPDATE_bytes_to_bits :
    ∀ (ws : List word8) i b, i < 8 * LENGTH ws →
      LUPDATE b i (bytes_to_bits ws) =
        bytes_to_bits (LUPDATE (FCP_UPDATE (i % 8) b (EL (i / 8) ws)) (i / 8) ws) := by
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro i b hi
    simp only [LENGTH, List.length_cons] at hi
    by_cases h : i < 8
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [LUPDATE, EL, HD, bytes_to_bits, GENLIST, SNOC, Aux.M5PartB.updatedBit]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [show (8+j)/8 = j/8 + 1 by omega, show (8+j)%8 = j%8 by omega, Nat.add_comm 8 j]
      rw [bytes_to_bits, LUPDATE, bytes_to_bits]
      exact congrArg (GENLIST (fcp_index w) 8 ++ ·) (ih j b (by unfold LENGTH; omega))

/- HOL4: !n. bytes_to_bits (REPLICATE n 0w) = REPLICATE (8 * n) F -/
theorem bytes_to_bits_REPLICATE :
    ∀ n, bytes_to_bits (REPLICATE n 0) = REPLICATE (8 * n) False := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [REPLICATE, bytes_to_bits, ih, Nat.mul_succ]
    simp [GENLIST, SNOC, fcp_index, REPLICATE, Aux.dimindex_8]

end cfHeapsBase
