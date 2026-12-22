import CakeML.Semantics.SemanticPrimitives
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace ml_monadBase
open HOL

/- HOL4: exc = M_success 'a | M_failure 'b -/
inductive exc (α β : Type) where
  | M_success : α → exc α β
  | M_failure : β → exc α β
  deriving Inhabited

export exc (M_success M_failure)

/- HOL4: Type M = ``:'a -> ('b, 'c) exc # 'a`` -/
abbrev M (σ α ε : Type) := σ → exc α ε × σ

/- HOL4: (liftM read (write:('a->'a)->'d->'d) (op: ('a,'b,'c) M)) : ('d,'b,'c) M =
    (λstate. let (ret,new) = op (read state) in
               (ret, write (K new) state)) -/
def liftM (read : τ → σ) (write : (σ → σ) → τ → τ) (op : M σ α ε) : M τ α ε := fun s =>
  let (r, s') := op (read s)
  (r, write (fun _ => s') s)

/- HOL4: (st_ex_bind : (α, β, γ) M -> (β -> (α, δ, γ) M) -> (α, δ, γ) M) x f =
    λs.
      case x s of
        (M_success y,s) => f y s
      | (M_failure x,s) => (M_failure x,s) -/
def st_ex_bind (x : M σ α ε) (f : α → M σ β ε) : M σ β ε := fun s =>
  match x s with
  | (.M_success y, s') => f y s'
  | (.M_failure e, s') => (.M_failure e, s')

/- HOL4: (st_ex_ignore_bind : (α, β, γ) M -> (α, δ, γ) M -> (α, δ, γ) M) x f =
    λ s .
      case x s of
        (M_success y, s) => f s
      | (M_failure x, s) => (M_failure x, s) -/
def st_ex_ignore_bind (x : M σ α ε) (f : M σ β ε) := st_ex_bind x (fun _ => f)

/- HOL4: (st_ex_return ) x =
    λs. (M_success x, s) -/
def st_ex_return (x : α) : M σ α ε := fun s => (.M_success x, s)

/- HOL4: (x otherwise y) =
    λs. case ((x : ('a, 'b, 'c) M) s) of
          (M_success y, s) => (M_success y, s)
        | (M_failure e, s) => (y : ('a, 'b, 'c) M) s -/
def otherwise (x y : M σ α ε) : M σ α ε := fun s =>
  match x s with
  | (.M_success v, s') => (.M_success v, s')
  | (.M_failure _, s') => y s'

/- HOL4: can f x = (do f x ; return T od
             otherwise return F) -/
def can (f : α → M σ β ε) (x : α) : M σ Prop ε :=
  otherwise (st_ex_ignore_bind (f x) (st_ex_return True)) (st_ex_return False)

/- HOL4: store_ref = StoreRef num -/
inductive store_ref where
  | StoreRef (n : Nat)
  deriving Inhabited

export store_ref (StoreRef)

/- HOL4: (∀a. store_ref_ABS (store_ref_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ store_ref_REP (store_ref_ABS r) = r -/
opaque store_ref_bij : HOL.Aux.DatatypeBijection Nat store_ref := {
  abs := StoreRef
  rep := fun | .StoreRef n => n
  abs_rep := by intro x; cases x; rfl
  rep_abs := by intro x; rfl
}

/- HOL4: store_ref_ABS (store_ref_REP a) = a -/
def store_ref_ABS := store_ref_bij.abs
/- HOL4: store_ref_REP (store_ref_ABS r) = r -/
def store_ref_REP := store_ref_bij.rep
/- HOL4: store_ref_CONS = store_ref_ABS -/
abbrev store_ref_CONS := store_ref_ABS

/- HOL4: Msub e (n : num) l =
    case l of
      [] => M_failure e
    | x::l' => if n = 0 then M_success x else Msub e (n-1) l' -/
def Msub (e : ε) : Nat → List α → exc α ε
  | _, [] => .M_failure e
  | 0, x :: _ => .M_success x
  | n+1, _ :: xs => Msub e n xs

/- HOL4: Mupdate e x (n : num) l =
    case l of
      [] => M_failure e
    | x'::l' =>
        if n = 0 then
          M_success (x::l')
        else
          (case Mupdate e x (n-1) l' of
             M_success l'' => M_success (x'::l'')
           | other => other) -/
def Mupdate (e : ε) (x : α) : Nat → List α → exc (List α) ε
  | _, [] => .M_failure e
  | 0, _ :: xs => .M_success (x :: xs)
  | n+1, y :: ys => match Mupdate e x n ys with
    | .M_success zs => .M_success (y :: zs)
    | .M_failure err => .M_failure err

/- HOL4: array_resize (n : num) x a =
    if n = 0 then
      []
    else
      case a of
        [] => x::array_resize (n-1) x a
      | x'::a' => x'::array_resize (n-1) x a' -/
def array_resize : Nat → α → List α → List α
  | 0, _, _ => []
  | n+1, x, [] => x :: array_resize n x []
  | n+1, x, y :: ys => y :: array_resize n x ys

/- HOL4: Marray_length get_arr =
    \s. (M_success (LENGTH (get_arr s)), s) -/
def Marray_length (get_arr : σ → List α) : M σ Nat ε := fun s => (.M_success (get_arr s).length, s)

/- HOL4: Marray_sub get_arr e n =
    \s. (Msub e n (get_arr s), s) -/
def Marray_sub (get_arr : σ → List α) (e : ε) (n : Nat) : M σ α ε := fun s =>
  (Msub e n (get_arr s), s)

/- HOL4: Marray_update get_arr set_arr e n x =
    \s. case Mupdate e x n (get_arr s) of
          M_success a => (M_success(), set_arr a s)
        | M_failure e => (M_failure e, s) -/
def Marray_update (get_arr : σ → List α) (set_arr : List α → σ → σ) (e : ε) (n : Nat) (x : α) : M σ Unit ε := fun s =>
  match Mupdate e x n (get_arr s) with
  | .M_success a => (.M_success (), set_arr a s)
  | .M_failure err => (.M_failure err, s)

/- HOL4: Marray_alloc set_arr n x =
    \s. (M_success (), set_arr (REPLICATE n x) s) -/
def Marray_alloc (set_arr : List α → σ → τ) (n : Nat) (x : α) (s : σ) : exc Unit ε × τ :=
  (.M_success (), set_arr (List.replicate n x) s)

/- HOL4: Marray_resize get_arr set_arr n x =
    \s. (M_success (), set_arr (array_resize n x (get_arr s)) s) -/
def Marray_resize (get_arr : σ → List α) (set_arr : List α → σ → τ) (n : Nat) (x : α) (s : σ) : exc Unit ε × τ :=
  (.M_success (), set_arr (array_resize n x (get_arr s)) s)

/- HOL4: Mref cons x = \s. (M_success (StoreRef (LENGTH s)), cons x::s) -/
def Mref (cons : α → β) (x : α) : M (List β) store_ref ε := fun s =>
  (.M_success (.StoreRef s.length), cons x :: s)

/- HOL4: dref n = \s. EL (LENGTH s - n - 1) s -/
def dref {α : Type} [Nonempty α] (n : Nat) (s : List α) := EL (s.length - n - 1) s

/- HOL4: Mdref_aux e (n:num) =
    \s. case s of
          [] => M_failure e
        | x::s => if n = 0 then M_success x else Mdref_aux e (n-1) s -/
def Mdref_aux (e : ε) (n : Nat) (s : List α) := Msub e n s

/- HOL4: Mdref e (StoreRef n) =
    \s. (Mdref_aux e (LENGTH s - n - 1) s, s) -/
def Mdref (e : ε) : store_ref → M (List α) α ε
  | .StoreRef n, s => (Mdref_aux e (s.length - n - 1) s, s)

/- HOL4: Mpop_ref e =
    \(r, s). case s of
               x::s => (r, s)
             | [] => (M_failure e, s) -/
def Mpop_ref (e : ε) : exc β ε × List α → exc β ε × List α
  | (_, []) => (.M_failure e, [])
  | (r, _ :: xs) => (r, xs)

/- HOL4: Mref_assign_aux e (n:num) x =
    \s. case s of
          x'::s =>
            if n = 0 then
              M_success (x::s)
            else
              (case Mref_assign_aux e (n-1) x s of
                 M_success s => M_success (x'::s)
               | other => other)
        | [] => M_failure e -/
def Mref_assign_aux (e : ε) (n : Nat) (x : α) (s : List α) := Mupdate e x n s

/- HOL4: Mref_assign e (StoreRef n) x =
    \s. case Mref_assign_aux e (LENGTH s - n - 1) x s of
          M_success s => (M_success (), s)
        | M_failure e => (M_failure e, s) -/
def Mref_assign (e : ε) : store_ref → α → M (List α) Unit ε
  | .StoreRef n, x, s => match Mref_assign_aux e (s.length - n - 1) x s with
    | .M_success s' => (.M_success (), s')
    | .M_failure err => (.M_failure err, s)

/- HOL4: ref_assign n x = \s. LUPDATE x (LENGTH s - n - 1) s -/
def ref_assign (n : Nat) (x : α) (s : List α) := LUPDATE x (s.length - n - 1) s

/- HOL4: ref_bind create f pop =
    \s. case create s of
          (M_success x, s) => pop (f x s)
        | (M_failure x, s) => (M_failure x, s) -/
def ref_bind (create : σ → exc α ε × τ) (f : α → τ → β) (pop : β → exc γ ε × τ) (s : σ) : exc γ ε × τ :=
  match create s with
  | (.M_success x, s') => pop (f x s')
  | (.M_failure e, s') => (.M_failure e, s')

/- HOL4: Mget_ref get_var = \s. (M_success (get_var s), s) -/
def Mget_ref (get_var : σ → α) : M σ α ε := fun s => (.M_success (get_var s), s)

/- HOL4: Mset_ref set_var x = \s. (M_success (), set_var x s) -/
def Mset_ref (set_var : α → σ → τ) (x : α) (s : σ) : exc Unit ε × τ :=
  (.M_success (), set_var x s)

/- HOL4: Mptr_eq (get_oracle : 's -> num -> bool) set_oracle x y : ('s,bool,'e) M =
    \s. (M_success (x = y /\ get_oracle s 0),
         set_oracle (\n. get_oracle s (SUC n)) s) -/
def Mptr_eq (get_oracle : σ → Nat → Prop) (set_oracle : (Nat → Prop) → σ → σ) (x y : α) : M σ Prop ε :=
  fun s => (.M_success (x = y ∧ get_oracle s 0), set_oracle (fun n => get_oracle s (n+1)) s)

/- HOL4: run (x : ('a, 'b, 'c) M) state = FST (x state) -/
def run (x : M σ α ε) (s : σ) := (x s).1

/- HOL4: ∀a0. store_ref_size (StoreRef a0) = 1 + a0 -/
def store_ref_size : store_ref → Nat
  | .StoreRef n => 1 + n

/- HOL4: ∀a0 f. store_ref_CASE (StoreRef a0) f = f a0 -/
def store_ref_CASE (p : store_ref) (f : Nat → α) := match p with
  | .StoreRef n => f n

/- HOL4: (∀f0 f1 a0. exc_size f0 f1 (M_success a0) = 1 + f0 a0) ∧ ∀f0 f1 a0. exc_size f0 f1 (M_failure a0) = 1 + f1 a0 -/
def exc_size (f : α → Nat) (g : β → Nat) : exc α β → Nat
  | .M_success x => 1 + f x
  | .M_failure e => 1 + g e

/- HOL4: (∀a0 f f0. exc_CASE (M_success a0) f f0 = f a0) ∧ ∀a0 f f0. exc_CASE (M_failure a0) f f0 = f0 a0 -/
def exc_CASE (r : exc α β) (f : α → γ) (g : β → γ) := match r with
  | .M_success x => f x
  | .M_failure e => g e

/- HOL4: excMAP f1 f2 (M_success a0) = M_success (f1 a0) ∧ excMAP f1 f2 (M_failure a0) = M_failure (f2 a0) -/
def excMAP (f : α → γ) (g : β → δ) : exc α β → exc γ δ
  | .M_success x => .M_success (f x)
  | .M_failure e => .M_failure (g e)

/- HOL4: excSET1 (M_success a0) = {a0} ∧ excSET1 (M_failure a0) = ∅ -/
def excSET1 : exc α β → HOL.set α
  | .M_success x => fun y => y = x
  | .M_failure _ => EMPTY

/- HOL4: excSET2 (M_success a0) = ∅ ∧ excSET2 (M_failure a0) = {a0} -/
def excSET2 : exc α β → HOL.set β
  | .M_failure e => fun y => y = e
  | .M_success _ => EMPTY

/- HOL4: excREL =
  (λR1 R2 x y.
     ∃z. (∀p. p ∈ excSET1 z ⇒ R1 (FST p) (SND p)) ∧ (∀p. p ∈ excSET2 z ⇒ R2 (FST p) (SND p)) ∧ excMAP FST FST z = x ∧
         excMAP SND SND z = y) -/
def excREL (R : α → γ → Prop) (S : β → δ → Prop) : exc α β → exc γ δ → Prop
  | .M_success x, .M_success y => R x y
  | .M_failure x, .M_failure y => S x y
  | _, _ => False

/- HOL4: ∀a1. a1 ∈ excSET1 ((λa1. exc_ABS ((λa1. INL a1) a1)) a1)
         ∀a2. a2 ∈ excSET2 ((λa2. exc_ABS ((λa2. INR a2) a2)) a2) -/
def exc_ABS : Sum α β → exc α β
  | .inl x => .M_success x
  | .inr e => .M_failure e

/- HOL4: (∀a. exc_ABS (exc_REP a) = a) ∧ ∀r. (λx. T) r ⇔ exc_REP (exc_ABS r) = r -/
def exc_REP : exc α β → Sum α β
  | .M_success x => .inl x
  | .M_failure e => .inr e

/- HOL4: exc_CONS = exc_ABS -/
abbrev exc_CONS {α β : Type} := @exc_ABS α β

/- HOL4: ∀ x s x' s' f f'.
    (x = x') ∧ (s = s') ∧
    (∀ y s''. (x' s' = (M_success y, s'')) ⇒ (f s'' = f' s''))
  ⇒ (st_ex_ignore_bind x f s =
      st_ex_ignore_bind x' f' s') -/
theorem st_ex_ignore_bind_CONG {α β γ δ : Type} :
    ∀ (x : M α β γ) s (x' : M α β γ) s' (f : M α δ γ) (f' : M α δ γ),
      x = x' ∧ s = s' ∧ (∀ y s'', x' s' = (M_success y, s'') → f s'' = f' s'') →
        st_ex_ignore_bind x f s = st_ex_ignore_bind x' f' s' := by
  rintro x s _ _ f f' ⟨rfl, rfl, h⟩
  rcases hr : x s with ⟨r, t⟩
  cases r <;> simp_all [st_ex_ignore_bind, st_ex_bind]

/- HOL4: ∀ x s x' s' f f'.
    (x = x') ∧ (s = s') ∧
    (∀ y s''. (x' s' = (M_success y, s'')) ⇒ (f y s'' = f' y s''))
  ⇒ (st_ex_bind x f s = st_ex_bind x' f' s') -/
theorem st_ex_bind_CONG {α β γ δ : Type} :
    ∀ (x : M α β γ) s (x' : M α β γ) s' (f : β → M α δ γ) (f' : β → M α δ γ),
      x = x' ∧ s = s' ∧ (∀ y s'', x' s' = (M_success y, s'') → f y s'' = f' y s'') →
        st_ex_bind x f s = st_ex_bind x' f' s' := by
  rintro x s _ _ f f' ⟨rfl, rfl, h⟩
  rcases hr : x s with ⟨r, t⟩
  cases r <;> simp_all [st_ex_ignore_bind, st_ex_bind]

/- HOL4: !l n e. n < LENGTH l ==> (Msub e n l = M_success (EL n l)) -/
theorem Msub_eq {α β : Type} [Nonempty α] :
    ∀ (l : List α) n (e : β), n < LENGTH l → Msub e n l = M_success (EL n l) := by
  intro l
  induction l with
  | nil => simp [LENGTH]
  | cons a l ih =>
    intro n e h
    cases n with
    | zero => rfl
    | succ n => exact ih n e (Nat.lt_of_succ_lt_succ h)

/- HOL4: !l n e. n >= LENGTH l ==> (Msub e n l = M_failure e) -/
theorem Msub_exn_eq {α β : Type} :
    ∀ (l : List α) n (e : β), n ≥ LENGTH l → Msub e n l = M_failure e := by
  intro l
  induction l with
  | nil => intros; simp [Msub]
  | cons a l ih =>
    intro n e h
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact ih n e (Nat.le_of_succ_le_succ h)

/- HOL4: !l n x e. n < LENGTH l ==> (Mupdate e x n l = M_success (LUPDATE x n l)) -/
theorem Mupdate_eq {α β : Type} :
    ∀ (l : List α) n x (e : β), n < LENGTH l → Mupdate e x n l = M_success (LUPDATE x n l) := by
  intro l
  induction l with
  | nil => simp [LENGTH]
  | cons a l ih =>
    intro n x e h
    cases n with
    | zero => rfl
    | succ n => simp [Mupdate, ih n x e (Nat.lt_of_succ_lt_succ h), LUPDATE]

/- HOL4: !l n x e. n >= LENGTH l ==> (Mupdate e x n l = M_failure e) -/
theorem Mupdate_exn_eq {α β : Type} :
    ∀ (l : List α) n x (e : β), n ≥ LENGTH l → Mupdate e x n l = M_failure e := by
  intro l
  induction l with
  | nil => intros; simp [Mupdate]
  | cons a l ih =>
    intro n x e h
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => simp [Mupdate, ih n x e (Nat.le_of_succ_le_succ h), LUPDATE]

/- HOL4: !a n x. array_resize n x a = TAKE n a ++ REPLICATE (n - LENGTH a) x -/
theorem array_resize_eq {α : Type} :
    ∀ (a : List α) n x, array_resize n x a = TAKE n a ++ REPLICATE (n - LENGTH a) x := by
  intro a n
  induction n generalizing a with
  | zero => simp [array_resize, REPLICATE]
  | succ n ih => cases a <;> simp [array_resize, ih, REPLICATE, LENGTH]

/- HOL4: n < LENGTH state ==> (dref n (x::state) = dref n state) -/
theorem dref_cons_state {α : Type} [Nonempty α] (n : Nat) (state : List α) (x : α) :
    n < LENGTH state → dref n (x :: state) = dref n state := by
  intro h
  change n < state.length at h
  unfold dref
  rw [List.length_cons, show state.length + 1 - n - 1 = (state.length - n - 1) + 1 by omega]
  rfl

/- HOL4: dref (LENGTH s) (r::s) = r -/
theorem dref_first {α : Type} [Nonempty α] (s : List α) (r : α) :
    dref (LENGTH s) (r :: s) = r := by
  simp [dref, LENGTH, EL, HD]

/- HOL4: !state n.
     n < LENGTH state
     ==>
     (Mdref e (StoreRef n) state = (M_success(dref n state), state)) -/
theorem Mdref_eq {α β : Type} [Nonempty α] (e : β) :
    ∀ (state : List α) n, n < LENGTH state → Mdref e (StoreRef n) state = (M_success (dref n state), state) := by
  intro st n h
  change n < st.length at h
  exact congrArg (fun r => (r, st)) (Msub_eq st (st.length - n - 1) e (by change _ < st.length; omega))

/- HOL4: !state e n x.
     n < LENGTH state
     ==>
     (Mref_assign_aux e (LENGTH state - n - 1) x state =
      M_success (ref_assign n x state)) -/
theorem Mref_assign_aux_eq {α β : Type} :
    ∀ (state : List α) (e : β) n x,
      n < LENGTH state → Mref_assign_aux e ((LENGTH state - n) - 1) x state = M_success (ref_assign n x state) := by
  intro st e n x h
  apply Mupdate_eq
  omega

/- HOL4: !state e n x.
     n < LENGTH state
     ==>
     (Mref_assign e (StoreRef n) x state = (M_success(), ref_assign n x state)) -/
theorem Mref_assign_eq {α β : Type} :
    ∀ (state : List α) (e : β) n x,
      n < LENGTH state → Mref_assign e (StoreRef n) x state = (M_success (), ref_assign n x state) := by
  intro st e n x h
  simp only [Mref_assign, Mref_assign_aux_eq st e n x h]

/- HOL4: !v st r st'.
     st_ex_return v st = (r, st')
     <=>
     r = M_success v ∧ st' = st -/
theorem st_ex_return_success {α β γ : Type} :
    ∀ (v : α) (st : β) (r : exc α γ) st', st_ex_return v st = (r, st') ↔ r = M_success v ∧ st' = st := by
  intros
  simp [st_ex_return, eq_comm]

/- HOL4: !f g st st' v.
     st_ex_bind f g st = (M_success v, st')
     <=>
     ?v' st''.
       f st = (M_success v', st'') /\
       g v' st'' = (M_success v, st') -/
theorem st_ex_bind_success {α β γ δ : Type} :
    ∀ (f : M α β γ) (g : β → M α δ γ) st st' v,
      st_ex_bind f g st = (M_success v, st') ↔
        (∃ v' st'', f st = (M_success v', st'') ∧ g v' st'' = (M_success v, st')) := by
  intro f g st st' v
  unfold st_ex_bind
  rcases h : f st with ⟨r, t⟩
  cases r <;> simp [and_assoc]

/- HOL4: (x otherwise y) s = (M_success v, s')
   <=>
   x s = (M_success v, s') \/
   ?e s''. x s = (M_failure e, s'') /\ y s'' = (M_success v, s') -/
theorem otherwise_success {α β γ : Type} (x y : M α β γ) (s : α) (v : β) (s' : α) :
    otherwise x y s = (M_success v, s') ↔
      x s = (M_success v, s') ∨ (∃ e s'', x s = (M_failure e, s'') ∧ y s'' = (M_success v, s')) := by
  unfold otherwise
  rcases h : x s with ⟨r, t⟩
  cases r <;> simp [and_assoc]

/- HOL4: (x otherwise y) s = (M_failure e, s')
   <=>
   ?e' s''. x s = (M_failure e', s'') /\ y s'' = (M_failure e, s') -/
theorem otherwise_failure {α β γ : Type} (x y : M α β γ) (s : α) (e : γ) (s' : α) :
    otherwise x y s = (M_failure e, s') ↔ (∃ e' s'', x s = (M_failure e', s'') ∧ y s'' = (M_failure e, s')) := by
  unfold otherwise
  rcases h : x s with ⟨r, t⟩
  cases r <;> simp [and_assoc]

/- HOL4: (x otherwise y) s = (r, s')
   <=>
   (?v. ((x s = (M_success v, s') /\ r = M_success v) \/
         (?e s''. x s = (M_failure e, s'') /\
                  y s'' = (M_success v, s') /\
                  r = M_success v))) \/
   (?e e' s''. x s = (M_failure e', s'') /\
               y s'' = (M_failure e, s') /\
               r = M_failure e) -/
theorem otherwise_eq {α β γ : Type} (x y : M α β γ) (s : α) (r : exc β γ) (s' : α) :
    otherwise x y s = (r, s') ↔
      (∃ v,
          x s = (M_success v, s') ∧ r = M_success v ∨
            (∃ e s'', x s = (M_failure e, s'') ∧ y s'' = (M_success v, s') ∧ r = M_success v)) ∨
        (∃ e e' s'', x s = (M_failure e', s'') ∧ y s'' = (M_failure e, s') ∧ r = M_failure e) := by
  cases r <;> simp [otherwise_success, otherwise_failure] <;> grind

/- HOL4: can f x s = (M_failure e, s') <=> F -/
theorem can_success {α β γ δ : Type} (f : α → M β γ δ) (x : α) (s : β) (e : δ) (s' : β) :
    can f x s = (M_failure e, s') ↔ False := by
  unfold can otherwise st_ex_ignore_bind st_ex_bind
  rcases h : f x s with ⟨r, t⟩
  cases r <;> simp [st_ex_return]

/- HOL4: !get_arr s r s'.
     Marray_length get_arr s = (r, s')
     <=>
     r = M_success (LENGTH (get_arr s)) /\
     s' = s -/
theorem Marray_length_success {α β γ : Type} :
    ∀ (get_arr : α → List β) s (r : exc Nat γ) s',
      Marray_length get_arr s = (r, s') ↔ r = M_success (LENGTH (get_arr s)) ∧ s' = s := by
  intros
  simp [Marray_length, eq_comm]

/- HOL4: !get_arr e n s v s'.
     Marray_sub get_arr e n s = (M_success v, s')
     <=>
     n < LENGTH (get_arr s) /\ v = EL n (get_arr s) /\ s' = s -/
theorem Marray_sub_success {α β γ : Type} [Nonempty β] :
    ∀ (get_arr : α → List β) (e : γ) n s v s',
      Marray_sub get_arr e n s = (M_success v, s') ↔ n < LENGTH (get_arr s) ∧ v = EL n (get_arr s) ∧ s' = s := by
  intro get_arr e n s v s'
  by_cases h : n < LENGTH (get_arr s)
  · simp [Marray_sub, Msub_eq _ _ _ h, h, Nat.not_le_of_lt h, eq_comm, and_comm]
  · have hn := Nat.le_of_not_gt h
    simp [Marray_sub, Msub_exn_eq _ _ _ hn, h, hn, eq_comm, and_comm]

/- HOL4: !get_arr e n s e' s'.
     Marray_sub get_arr e n s = (M_failure e', s')
     <=>
     n >= LENGTH (get_arr s) /\ e' = e /\ s' = s -/
theorem Marray_sub_failure {α β γ : Type} :
    ∀ (get_arr : α → List β) (e : γ) n s e' s',
      Marray_sub get_arr e n s = (M_failure e', s') ↔ n ≥ LENGTH (get_arr s) ∧ e' = e ∧ s' = s := by
  intro get_arr e n s e' s'
  cases ha : get_arr s with
  | nil => simp [Marray_sub, ha, Msub, LENGTH, eq_comm]
  | cons a xs =>
    letI : Nonempty β := ⟨a⟩
    by_cases h : n < LENGTH (a :: xs)
    · simp [Marray_sub, ha, Msub_eq _ _ _ h, Nat.not_le_of_lt h] <;> change n < xs.length + 1 at h <;> omega
    · have hn := Nat.le_of_not_gt h
      simp [Marray_sub, ha, Msub_exn_eq _ _ _ hn, hn, eq_comm] <;> change xs.length + 1 ≤ n at hn <;> omega

/- HOL4: Marray_sub get_arr e n s = (r, s')
   <=>
   (n < LENGTH (get_arr s) /\ s' = s /\ r = M_success (EL n (get_arr s))) \/
   (n >= LENGTH (get_arr s) /\ s' = s /\ r = M_failure e) -/
theorem Marray_sub_eq {α β γ : Type} [Nonempty β] (get_arr : α → List β) (e : γ) (n : Nat) (s : α)
    (r : exc β γ) (s' : α) :
    Marray_sub get_arr e n s = (r, s') ↔
      n < LENGTH (get_arr s) ∧ s' = s ∧ r = M_success (EL n (get_arr s)) ∨
        n ≥ LENGTH (get_arr s) ∧ s' = s ∧ r = M_failure e := by
  by_cases h : n < LENGTH (get_arr s)
  · simp [Marray_sub, Msub_eq _ _ _ h, h, Nat.not_le_of_lt h, eq_comm, and_comm]
  · have hn := Nat.le_of_not_gt h
    simp [Marray_sub, Msub_exn_eq _ _ _ hn, h, hn, eq_comm, and_comm]

/- HOL4: !get_arr set_arr e n x s s'.
     Marray_update get_arr set_arr e n x s = (M_success v, s')
     <=>
     n < LENGTH (get_arr s) /\
     v = () /\
     s' = set_arr (LUPDATE x n (get_arr s)) s -/
theorem Marray_update_success {α β γ : Type} (v : Unit) :
    ∀ (get_arr : α → List β) set_arr (e : γ) n x s s',
      Marray_update get_arr set_arr e n x s = (M_success v, s') ↔
        n < LENGTH (get_arr s) ∧ v = () ∧ s' = set_arr (LUPDATE x n (get_arr s)) s := by
  intro get_arr set_arr e n x s s'
  by_cases h : n < LENGTH (get_arr s)
  · simp [Marray_update, Mupdate_eq _ _ x _ h, h, Nat.not_le_of_lt h, eq_comm, and_comm]
  · have hn := Nat.le_of_not_gt h
    simp [Marray_update, Mupdate_exn_eq _ _ x _ hn, h, hn, eq_comm, and_comm]

/- HOL4: !get_arr set_arr e e' n x s s'.
     Marray_update get_arr set_arr e n x s = (M_failure e', s')
     <=>
     n >= LENGTH (get_arr s) /\
     e' = e /\
     s' = s -/
theorem Marray_update_failure {α β γ : Type} :
    ∀ (get_arr : α → List β) set_arr (e : γ) e' n x s s',
      Marray_update get_arr set_arr e n x s = (M_failure e', s') ↔ n ≥ LENGTH (get_arr s) ∧ e' = e ∧ s' = s := by
  intro get_arr set_arr e e' n x s s'
  by_cases h : n < LENGTH (get_arr s)
  · simp [Marray_update, Mupdate_eq _ _ x _ h, h, Nat.not_le_of_lt h, eq_comm, and_comm]
  · have hn := Nat.le_of_not_gt h
    simp [Marray_update, Mupdate_exn_eq _ _ x _ hn, h, hn, eq_comm, and_comm]

/- HOL4: Marray_update get_arr set_arr e n x s = (r, s')
   <=>
   (n < LENGTH (get_arr s) /\
    s' = set_arr (LUPDATE x n (get_arr s)) s /\
    r = M_success ()) \/
   (n >= LENGTH (get_arr s) /\
    s' = s /\
    r = M_failure e) -/
theorem Marray_update_eq {α β γ : Type} (get_arr : α → List β) (set_arr : List β → α → α) (e : γ) (n : Nat)
    (x : β) (s : α) (r : exc Unit γ) (s' : α) :
    Marray_update get_arr set_arr e n x s = (r, s') ↔
      n < LENGTH (get_arr s) ∧ s' = set_arr (LUPDATE x n (get_arr s)) s ∧ r = M_success () ∨
        n ≥ LENGTH (get_arr s) ∧ s' = s ∧ r = M_failure e := by
  by_cases h : n < LENGTH (get_arr s)
  · simp [Marray_update, Mupdate_eq _ _ x _ h, h, Nat.not_le_of_lt h, eq_comm, and_comm]
  · have hn := Nat.le_of_not_gt h
    simp [Marray_update, Mupdate_exn_eq _ _ x _ hn, h, hn, eq_comm, and_comm]

/- HOL4: Marray_alloc set_arr n x s = (r, s')
   <=>
   r = M_success () /\
   s' = set_arr (REPLICATE n x) s -/
theorem Marray_alloc_success {α β γ δ : Type} (set_arr : List β → α → δ) (n : Nat) (x : β) (s : α)
    (r : exc Unit γ) (s' : δ) :
    Marray_alloc set_arr n x s = (r, s') ↔ r = M_success () ∧ s' = set_arr (REPLICATE n x) s := by
  have rep : List.replicate n x = REPLICATE n x := by
    induction n <;> simp_all [REPLICATE, List.replicate_succ]
  simp [Marray_alloc, rep, eq_comm]

/- HOL4: (∀v st r st'. st_ex_return v st = (r,st') ⇔ r = M_success v ∧ st' = st) ∧
  (∀f g st st' v.
     st_ex_bind f g st = (M_success v,st') ⇔ ∃v' st''. f st = (M_success v',st'') ∧ g v' st'' = (M_success v,st')) ∧
  ((x otherwise y) s = (r,s') ⇔
   (∃v. x s = (M_success v,s') ∧ r = M_success v ∨
        ∃e s''. x s = (M_failure e,s'') ∧ y s'' = (M_success v,s') ∧ r = M_success v) ∨
   ∃e e' s''. x s = (M_failure e',s'') ∧ y s'' = (M_failure e,s') ∧ r = M_failure e) ∧
  (can f x s = (M_failure e,s') ⇔ F) ∧
  (∀get_arr s r s'. Marray_length get_arr s = (r,s') ⇔ r = M_success (LENGTH (get_arr s)) ∧ s' = s) ∧
  (Marray_sub get_arr e n s = (r,s') ⇔
   n < LENGTH (get_arr s) ∧ s' = s ∧ r = M_success (get_arr s)❲n❳ ∨ n ≥ LENGTH (get_arr s) ∧ s' = s ∧ r = M_failure e) ∧
  (Marray_update get_arr set_arr e n x s = (r,s') ⇔
   n < LENGTH (get_arr s) ∧ s' = set_arr (get_arr s)❲n ↦ x❳ s ∧ r = M_success () ∨
   n ≥ LENGTH (get_arr s) ∧ s' = s ∧ r = M_failure e) ∧
  (Marray_alloc set_arr n x s = (r,s') ⇔ r = M_success () ∧ s' = set_arr (REPLICATE n x) s) -/
theorem monad_eqs {α β γ δ : Type} [Nonempty α] (mx my : M γ α β) (sγ stγ : γ) (rα : exc α β)
    (f : γ → M β δ α) (x : γ) (sβ stβ : β) (eα : α) (getα : γ → List α) (eβ : β) (n : Nat)
    (getγ : β → List γ) (set_arr : List γ → β → β) (ru : exc Unit α) (alloc : List γ → δ → β) (sδ : δ) :
    (∀ (v : α) (st : β) (r : exc α γ) st', st_ex_return v st = (r, st') ↔ r = M_success v ∧ st' = st) ∧
      (∀ (f : M α β γ) (g : β → M α δ γ) st st' v,
          st_ex_bind f g st = (M_success v, st') ↔
            (∃ v' st'', f st = (M_success v', st'') ∧ g v' st'' = (M_success v, st'))) ∧
        (otherwise mx my sγ = (rα, stγ) ↔
            (∃ v,
                mx sγ = (M_success v, stγ) ∧ rα = M_success v ∨
                  (∃ e s'', mx sγ = (M_failure e, s'') ∧ my s'' = (M_success v, stγ) ∧ rα = M_success v)) ∨
              (∃ e e' s'', mx sγ = (M_failure e', s'') ∧ my s'' = (M_failure e, stγ) ∧ rα = M_failure e)) ∧
          (can f x sβ = (M_failure eα, stβ) ↔ False) ∧
            (∀ (get_arr : α → List β) s (r : exc Nat γ) s',
                Marray_length get_arr s = (r, s') ↔ r = M_success (LENGTH (get_arr s)) ∧ s' = s) ∧
              (Marray_sub getα eβ n sγ = (rα, stγ) ↔
                  n < LENGTH (getα sγ) ∧ stγ = sγ ∧ rα = M_success (EL n (getα sγ)) ∨
                    n ≥ LENGTH (getα sγ) ∧ stγ = sγ ∧ rα = M_failure eβ) ∧
                (Marray_update getγ set_arr eα n x sβ = (ru, stβ) ↔
                    n < LENGTH (getγ sβ) ∧ stβ = set_arr (LUPDATE x n (getγ sβ)) sβ ∧ ru = M_success () ∨
                      n ≥ LENGTH (getγ sβ) ∧ stβ = sβ ∧ ru = M_failure eα) ∧
                  (Marray_alloc alloc n x sδ = (ru, stβ) ↔ ru = M_success () ∧ stβ = alloc (REPLICATE n x) sδ) := by
  exact ⟨st_ex_return_success, st_ex_bind_success, otherwise_eq .., can_success ..,
    Marray_length_success, Marray_sub_eq .., Marray_update_eq .., Marray_alloc_success ..⟩

end ml_monadBase

end
