import CakeML.Basis.Pure.Mlstring
import CakeML.Prelude.Llist
import CakeML.Prelude.InferenceSizes

noncomputable section
open Classical
namespace cfFFIType
open HOL mlstring 

/- HOL4: Datatype:
  ffi_inner = iStr mlstring
            | iNum num
            | iCons ffi_inner ffi_inner
            | iList (ffi_inner list)
            | iStream (num llist) -/
inductive ffi_inner where
  | iStr : mlstring → ffi_inner
  | iNum : Nat → ffi_inner
  | iCons : ffi_inner → ffi_inner → ffi_inner
  | iList : List ffi_inner → ffi_inner
  | iStream : llist Nat → ffi_inner
  deriving Inhabited
export ffi_inner (iStr iNum iCons iList iStream)

/- HOL4: Datatype:
  ffi = FFI_TYPE (ffi_inner -> ffi_inner) -/
inductive ffi where
  | FFI_TYPE : (ffi_inner → ffi_inner) → ffi
  deriving Inhabited
export ffi (FFI_TYPE)

/- HOL4: (∀a0 f f0 f1 f2 f3. ffi_inner_CASE (iStr a0) f f0 f1 f2 f3 = f a0) ∧
  (∀a0 f f0 f1 f2 f3. ffi_inner_CASE (iNum a0) f f0 f1 f2 f3 = f0 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3. ffi_inner_CASE (iCons a0 a1) f f0 f1 f2 f3 = f1 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3. ffi_inner_CASE (iList a0) f f0 f1 f2 f3 = f2 a0) ∧
  ∀a0 f f0 f1 f2 f3. ffi_inner_CASE (iStream a0) f f0 f1 f2 f3 = f3 a0 -/
def ffi_inner_CASE {α : Type} (x : ffi_inner) (s : mlstring → α) (n : Nat → α)
    (p : ffi_inner → ffi_inner → α) (l : List ffi_inner → α) (t : llist Nat → α) : α :=
  match x with
  | .iStr a => s a
  | .iNum a => n a
  | .iCons a b => p a b
  | .iList a => l a
  | .iStream a => t a

/- HOL4: (∀a0. ffi_inner_size (iStr a0) = 1 + mlstring_size a0) ∧ (∀a0. ffi_inner_size (iNum a0) = 1 + a0) ∧
  (∀a0 a1. ffi_inner_size (iCons a0 a1) = 1 + (ffi_inner_size a0 + ffi_inner_size a1)) ∧
  (∀a0. ffi_inner_size (iList a0) = 1 + list_size ffi_inner_size a0) ∧ ∀a0. ffi_inner_size (iStream a0) = 1 -/
def ffi_inner_size : ffi_inner → Nat
  | .iStr s => 1 + mlstring_size s
  | .iNum n => 1 + n
  | .iCons a b => 1 + (ffi_inner_size a + ffi_inner_size b)
  | .iList l => 1 + (l.map (fun x => 1 + ffi_inner_size x)).sum
  | .iStream _ => 1

/- HOL4: ∀a0 f. ffi_CASE (FFI_TYPE a0) f = f a0 -/
def ffi_CASE {α : Type} (x : ffi) (f : (ffi_inner → ffi_inner) → α) : α :=
  match x with | .FFI_TYPE g => f g

/- HOL4: ∀a0. ffi_size (FFI_TYPE a0) = 1 -/
def ffi_size (_ : ffi) : Nat := 1

/- HOL4: (∀a. ffi_ABS (ffi_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_REP (ffi_ABS r) = r -/
structure Aux.Representation where
  abs : (ffi_inner → ffi_inner) → ffi
  rep : ffi → ffi_inner → ffi_inner
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.bij : Aux.Representation :=
  Classical.choice ⟨⟨FFI_TYPE, fun x => ffi_CASE x id, by intro x; cases x; rfl, fun _ => rfl⟩⟩

/- HOL4: (∀a. ffi_ABS (ffi_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_REP (ffi_ABS r) = r -/
def ffi_ABS := Aux.bij.abs
/- HOL4: (∀a. ffi_ABS (ffi_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ffi_REP (ffi_ABS r) = r -/
def ffi_REP := Aux.bij.rep
/- HOL4: ffi_CONS = ffi_ABS -/
def ffi_CONS := ffi_ABS

/- HOL4: Definition ffi_app_def:
  ffi_app x n = case x of FFI_TYPE f => f n -/
def ffi_app (x : ffi) := ffi_CASE x id

namespace Aux
-- Injectivity on this sum expresses both the seven _11 laws and ffi_distinct.
inductive Input where
  | num : Nat → Input
  | str : mlstring → Input
  | cons : ffi → ffi → Input
  | list : List ffi → Input
  | stream : llist Nat → Input
  | fn : (ffi_inner → ffi) → Input
  | inner : ffi_inner → Input

-- HOL4 deletes the concrete equations. Use them only to witness existence.
namespace Witness
/- HOL4: Definition Num_def[nocompute]:
  ((Num i):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 0 else iNum i) -/
def Num (i : Nat) := FFI_TYPE fun n => if n = iNum 0 then iNum 0 else iNum i
/- HOL4: Definition Str_def[nocompute]:
  ((Str i):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 1 else iStr i) -/
def Str (i : mlstring) := FFI_TYPE fun n => if n = iNum 0 then iNum 1 else iStr i
/- HOL4: Definition Cons_def[nocompute]:
  ((Cons (x:ffi) (y:ffi)):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 2 else
                    case n of
                    | iCons (iNum 0) m => ffi_app x m
                    | iCons (iNum 1) m => ffi_app y m
                    | _ => iNum 0) -/
def Cons (x y : ffi) := FFI_TYPE fun n =>
  if n = iNum 0 then iNum 2 else
  match n with
  | .iCons (.iNum 0) m => ffi_app x m
  | .iCons (.iNum 1) m => ffi_app y m
  | _ => iNum 0

/- HOL4: Definition List_def[nocompute]:
  ((List (xs:ffi list)):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 3 else
                  if n = iNum 1 then iNum (LENGTH xs) else
                    case n of
                    | iCons (iNum k) m => ffi_app (EL k xs) m
                    | _ => iNum 0) -/
def List (xs : _root_.List ffi) := FFI_TYPE fun n =>
  if n = iNum 0 then iNum 3 else if n = iNum 1 then iNum xs.length else
  match n with
  | .iCons (.iNum k) m => ffi_app (EL k xs) m
  | _ => iNum 0

/- HOL4: Definition Stream_def[nocompute]:
  ((Stream i):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 4 else iStream i) -/
def Stream (i : llist Nat) := FFI_TYPE fun n => if n = iNum 0 then iNum 4 else iStream i
/- HOL4: Definition Fun_def[nocompute]:
  ((Fun (f:ffi_inner -> ffi)):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 5 else
                    case n of
                    | iCons x y => ffi_app (f x) y
                    | _ => iNum 0) -/
def Fun (f : ffi_inner → ffi) := FFI_TYPE fun n =>
  if n = iNum 0 then iNum 5 else
  match n with
  | .iCons x y => ffi_app (f x) y
  | _ => iNum 0

/- HOL4: Definition Inner_def[nocompute]:
  ((Inner i):ffi) =
    FFI_TYPE (\n. if n = iNum 0 then iNum 6 else i) -/
def Inner (i : ffi_inner) := FFI_TYPE fun n => if n = iNum 0 then iNum 6 else i

def encode : Input → ffi
  | .num i => Num i
  | .str s => Str s
  | .cons x y => Cons x y
  | .list xs => List xs
  | .stream s => Stream s
  | .fn f => Fun f
  | .inner i => Inner i

private theorem ffi_ext {x y : ffi} (h : ∀ n, ffi_app x n = ffi_app y n) : x = y := by
  cases x
  cases y
  exact congrArg FFI_TYPE (funext h)

private theorem list_ext {xs ys : _root_.List ffi} (hl : xs.length = ys.length)
    (he : ∀ k, EL k xs = EL k ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have head : x = y := he 0
      have tail : xs = ys := ih (Nat.succ.inj hl) (fun k => he (k+1))
      rw [head, tail]

private theorem encode_inj (a b : Input) (h : encode a = encode b) : a = b := by
  have read (n : ffi_inner) := congrArg (fun x => ffi_app x n) h
  have tag := read (iNum 0)
  cases a <;> cases b <;>
    simp [encode, Num, Str, Cons, List, Stream, Fun, Inner, ffi_app, ffi_CASE] at tag
  · simpa [encode, Num, ffi_app, ffi_CASE] using read (iNum 1)
  · simpa [encode, Str, ffi_app, ffi_CASE] using read (iNum 1)
  · simp only [Input.cons.injEq]
    constructor
    · apply ffi_ext
      intro n
      simpa [encode, Cons, ffi_app, ffi_CASE] using read (iCons (iNum 0) n)
    · apply ffi_ext
      intro n
      simpa [encode, Cons, ffi_app, ffi_CASE] using read (iCons (iNum 1) n)
  · apply congrArg Input.list
    apply list_ext
    · simpa [encode, List, ffi_app, ffi_CASE] using read (iNum 1)
    · intro k
      apply ffi_ext
      intro n
      simpa [encode, List, ffi_app, ffi_CASE] using read (iCons (iNum k) n)
  · simpa [encode, Stream, ffi_app, ffi_CASE] using read (iNum 1)
  · apply congrArg Input.fn
    funext x
    apply ffi_ext
    intro y
    simpa [encode, Fun, ffi_app, ffi_CASE] using read (iCons x y)
  · simpa [encode, Inner, ffi_app, ffi_CASE] using read (iNum 1)
end Witness

def enc : { f : Input → ffi // ∀ a b, f a = f b → a = b } :=
  Classical.choice ⟨⟨Witness.encode, Witness.encode_inj⟩⟩
end Aux

def Num (i : Nat) := Aux.enc.val (.num i)
def Str (s : mlstring) := Aux.enc.val (.str s)
def Cons (x y : ffi) := Aux.enc.val (.cons x y)
def List (xs : _root_.List ffi) := Aux.enc.val (.list xs)
def Stream (s : llist Nat) := Aux.enc.val (.stream s)
def Fun (f : ffi_inner → ffi) := Aux.enc.val (.fn f)
def Inner (i : ffi_inner) := Aux.enc.val (.inner i)

namespace Aux
def image (x : ffi) : Prop :=
  (∃ a, Num a = x) ∨ (∃ a, Str a = x) ∨ (∃ a b, Cons a b = x) ∨
  (∃ a, List a = x) ∨ (∃ a, Stream a = x) ∨ (∃ a, Fun a = x) ∨ (∃ a, Inner a = x)

def dest {α : Type} (f : α → ffi) (x : ffi) : Option α :=
  if h : ∃ a, f a = x then some (Classical.choose h)
  else if image x then none else Classical.choice (inferInstance : Nonempty (ffi → Option α)) x
end Aux
/- HOL4: (∀n. destNum (Num n) = SOME n) ∧ (∀s. destNum (Str s) = NONE) ∧ (∀x y. destNum (Cons x y) = NONE) ∧
  (∀l. destNum (List l) = NONE) ∧ (∀ll. destNum (Stream ll) = NONE) ∧ (∀f. destNum (Fun f) = NONE) ∧
  ∀i. destNum (Inner i) = NONE -/
def destNum := Aux.dest Num
/- HOL4: (∀n. destStr (Num n) = NONE) ∧ (∀s. destStr (Str s) = SOME s) ∧ (∀x y. destStr (Cons x y) = NONE) ∧
  (∀l. destStr (List l) = NONE) ∧ (∀ll. destStr (Stream ll) = NONE) ∧ (∀f. destStr (Fun f) = NONE) ∧
  ∀i. destStr (Inner i) = NONE -/
def destStr := Aux.dest Str
/- HOL4: (∀n. destCons (Num n) = NONE) ∧ (∀s. destCons (Str s) = NONE) ∧ (∀x y. destCons (Cons x y) = SOME (x,y)) ∧
  (∀l. destCons (List l) = NONE) ∧ (∀ll. destCons (Stream ll) = NONE) ∧ (∀f. destCons (Fun f) = NONE) ∧
  ∀i. destCons (Inner i) = NONE -/
def destCons := Aux.dest (fun p : ffi × ffi => Cons p.1 p.2)
/- HOL4: (∀n. destList (Num n) = NONE) ∧ (∀s. destList (Str s) = NONE) ∧ (∀x y. destList (Cons x y) = NONE) ∧
  (∀l. destList (List l) = SOME l) ∧ (∀ll. destList (Stream ll) = NONE) ∧ (∀f. destList (Fun f) = NONE) ∧
  ∀i. destList (Inner i) = NONE -/
def destList := Aux.dest List
/- HOL4: (∀n. destStream (Num n) = NONE) ∧ (∀s. destStream (Str s) = NONE) ∧ (∀x y. destStream (Cons x y) = NONE) ∧
  (∀l. destStream (List l) = NONE) ∧ (∀ll. destStream (Stream ll) = SOME ll) ∧ (∀f. destStream (Fun f) = NONE) ∧
  ∀i. destStream (Inner i) = NONE -/
def destStream := Aux.dest Stream
/- HOL4: (∀n. destFun (Num n) = NONE) ∧ (∀s. destFun (Str s) = NONE) ∧ (∀x y. destFun (Cons x y) = NONE) ∧
  (∀l. destFun (List l) = NONE) ∧ (∀ll. destFun (Stream ll) = NONE) ∧ (∀f. destFun (Fun f) = SOME f) ∧
  ∀i. destFun (Inner i) = NONE -/
def destFun := Aux.dest Fun
/- HOL4: (∀n. destInner (Num n) = NONE) ∧ (∀s. destInner (Str s) = NONE) ∧ (∀x y. destInner (Cons x y) = NONE) ∧
  (∀l. destInner (List l) = NONE) ∧ (∀ll. destInner (Stream ll) = NONE) ∧ (∀f. destInner (Fun f) = NONE) ∧
  ∀i. destInner (Inner i) = SOME i -/
def destInner := Aux.dest Inner

/- HOL4: Definition dest_iStr_def[simp]:
  dest_iStr (iStr s) = s -/
def dest_iStr : ffi_inner → mlstring
  | .iStr s => s
  | x => Classical.choice (show Nonempty (ffi_inner → mlstring) from ⟨fun _ => implode []⟩) x

/- HOL4: !n1 n2. Num n1 = Num n2 <=> n1 = n2 -/
theorem Num_11 :
    ∀ n1 n2, Num n1 = Num n2 ↔ n1 = n2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.num _) (.num _) h
  · rintro rfl
    rfl

/- HOL4: !n1 n2. Str n1 = Str n2 <=> n1 = n2 -/
theorem Str_11 :
    ∀ n1 n2, Str n1 = Str n2 ↔ n1 = n2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.str _) (.str _) h
  · rintro rfl
    rfl

/- HOL4: !x1 x2 y1 y2. Cons x1 x2 = Cons y1 y2 <=> x1 = y1 /\ x2 = y2 -/
theorem Cons_11 :
    ∀ x1 x2 y1 y2, Cons x1 x2 = Cons y1 y2 ↔ x1 = y1 ∧ x2 = y2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.cons _ _) (.cons _ _) h
  · rintro ⟨rfl, rfl⟩
    rfl

/- HOL4: !xs ys. List xs = List ys <=> xs = ys -/
theorem List_11 :
    ∀ xs ys, List xs = List ys ↔ xs = ys := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.list _) (.list _) h
  · rintro rfl
    rfl

/- HOL4: !n1 n2. Stream n1 = Stream n2 <=> n1 = n2 -/
theorem Stream_11 :
    ∀ n1 n2, Stream n1 = Stream n2 ↔ n1 = n2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.stream _) (.stream _) h
  · rintro rfl
    rfl

/- HOL4: Fun f1 = Fun f2 <=> f1 = f2 -/
theorem Fun_11 :
    ∀ f1 f2, Fun f1 = Fun f2 ↔ f1 = f2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.fn _) (.fn _) h
  · rintro rfl
    rfl

/- HOL4: !n1 n2. Inner n1 = Inner n2 <=> n1 = n2 -/
theorem Inner_11 :
    ∀ n1 n2, Inner n1 = Inner n2 ↔ n1 = n2 := by
  intros
  constructor
  · intro h
    simpa using Aux.enc.property (.inner _) (.inner _) h
  · rintro rfl
    rfl

/- HOL4: ALL_DISTINCT [Num n; Str s; Cons x y; List l; Stream ll; Fun f; Inner i] -/
theorem ffi_distinct :
    ∀ y x s n ll l i f,
    Num n ≠ Str s ∧ Num n ≠ Cons x y ∧ Num n ≠ List l ∧ Num n ≠ Stream ll ∧ Num n ≠ Fun f ∧ Num n ≠ Inner i ∧
    Str s ≠ Cons x y ∧ Str s ≠ List l ∧ Str s ≠ Stream ll ∧ Str s ≠ Fun f ∧ Str s ≠ Inner i ∧ Cons x y ≠ List l ∧
    Cons x y ≠ Stream ll ∧ Cons x y ≠ Fun f ∧ Cons x y ≠ Inner i ∧ List l ≠ Stream ll ∧ List l ≠ Fun f ∧
    List l ≠ Inner i ∧ Stream ll ≠ Fun f ∧ Stream ll ≠ Inner i ∧ Fun f ≠ Inner i := by
  intros
  unfold Num Str Cons List Stream Fun Inner
  repeat' first | apply And.intro | intro h; cases Aux.enc.property _ _ h

/- HOL4: ?destNum.
    (!n. destNum (Num n) = SOME n) /\
    (!s. destNum (Str s) = NONE) /\
    (!x y. destNum (Cons x y) = NONE) /\
    (!l. destNum (List l) = NONE) /\
    (!ll. destNum (Stream ll) = NONE) /\
    (!f. destNum (Fun f) = NONE) /\
    (!i. destNum (Inner i) = NONE) -/
theorem destNum_exists :
    ∃ destNum : ffi → Option Nat,
    (∀ n, destNum (Num n) = some n) ∧
    (∀ s, destNum (Str s) = none) ∧
    (∀ x y, destNum (Cons x y) = none) ∧
    (∀ l, destNum (List l) = none) ∧
    (∀ ll, destNum (Stream ll) = none) ∧
    (∀ f, destNum (Fun f) = none) ∧
    (∀ i, destNum (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .num a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: ?destStr.
    (!n. destStr (Num n) = NONE) /\
    (!s. destStr (Str s) = SOME s) /\
    (!x y. destStr (Cons x y) = NONE) /\
    (!l. destStr (List l) = NONE) /\
    (!ll. destStr (Stream ll) = NONE) /\
    (!f. destStr (Fun f) = NONE) /\
    (!i. destStr (Inner i) = NONE) -/
theorem destStr_exists :
    ∃ destStr : ffi → Option mlstring,
    (∀ n, destStr (Num n) = none) ∧
    (∀ s, destStr (Str s) = some s) ∧
    (∀ x y, destStr (Cons x y) = none) ∧
    (∀ l, destStr (List l) = none) ∧
    (∀ ll, destStr (Stream ll) = none) ∧
    (∀ f, destStr (Fun f) = none) ∧
    (∀ i, destStr (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .str a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: destStr o Str = SOME -/
theorem destStr_o_Str :
    destStr ∘ Str = some := by
  funext s
  have h : ∃ a, Str a = Str s := ⟨s, rfl⟩
  simp only [Function.comp_apply, destStr, Aux.dest, dif_pos h]
  exact congrArg some ((Str_11 _ _).mp h.choose_spec)

/- HOL4: ?destCons.
    (!n. destCons (Num n) = NONE) /\
    (!s. destCons (Str s) = NONE) /\
    (!x y. destCons (Cons x y) = SOME (x,y)) /\
    (!l. destCons (List l) = NONE) /\
    (!ll. destCons (Stream ll) = NONE) /\
    (!f. destCons (Fun f) = NONE) /\
    (!i. destCons (Inner i) = NONE) -/
theorem destCons_exists :
    ∃ destCons : ffi → Option (ffi × ffi),
    (∀ n, destCons (Num n) = none) ∧
    (∀ s, destCons (Str s) = none) ∧
    (∀ x y, destCons (Cons x y) = some (x,y)) ∧
    (∀ l, destCons (List l) = none) ∧
    (∀ ll, destCons (Stream ll) = none) ∧
    (∀ f, destCons (Fun f) = none) ∧
    (∀ i, destCons (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .cons a b => some (a,b)
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: ?destList.
    (!n. destList (Num n) = NONE) /\
    (!s. destList (Str s) = NONE) /\
    (!x y. destList (Cons x y) = NONE) /\
    (!l. destList (List l) = SOME l) /\
    (!ll. destList (Stream ll) = NONE) /\
    (!f. destList (Fun f) = NONE) /\
    (!i. destList (Inner i) = NONE) -/
theorem destList_exists :
    ∃ destList : ffi → Option (_root_.List ffi),
    (∀ n, destList (Num n) = none) ∧
    (∀ s, destList (Str s) = none) ∧
    (∀ x y, destList (Cons x y) = none) ∧
    (∀ l, destList (List l) = some l) ∧
    (∀ ll, destList (Stream ll) = none) ∧
    (∀ f, destList (Fun f) = none) ∧
    (∀ i, destList (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .list a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: ?destStream.
    (!n. destStream (Num n) = NONE) /\
    (!s. destStream (Str s) = NONE) /\
    (!x y. destStream (Cons x y) = NONE) /\
    (!l. destStream (List l) = NONE) /\
    (!ll. destStream (Stream ll) = SOME ll) /\
    (!f. destStream (Fun f) = NONE) /\
    (!i. destStream (Inner i) = NONE) -/
theorem destStream_exists :
    ∃ destStream : ffi → Option (llist Nat),
    (∀ n, destStream (Num n) = none) ∧
    (∀ s, destStream (Str s) = none) ∧
    (∀ x y, destStream (Cons x y) = none) ∧
    (∀ l, destStream (List l) = none) ∧
    (∀ ll, destStream (Stream ll) = some ll) ∧
    (∀ f, destStream (Fun f) = none) ∧
    (∀ i, destStream (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .stream a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: ?destFun.
    (!n. destFun (Num n) = NONE) /\
    (!s. destFun (Str s) = NONE) /\
    (!x y. destFun (Cons x y) = NONE) /\
    (!l. destFun (List l) = NONE) /\
    (!ll. destFun (Stream ll) = NONE) /\
    (!f. destFun (Fun f) = SOME f) /\
    (!i. destFun (Inner i) = NONE) -/
theorem destFun_exists :
    ∃ destFun : ffi → Option (ffi_inner → ffi),
    (∀ n, destFun (Num n) = none) ∧
    (∀ s, destFun (Str s) = none) ∧
    (∀ x y, destFun (Cons x y) = none) ∧
    (∀ l, destFun (List l) = none) ∧
    (∀ ll, destFun (Stream ll) = none) ∧
    (∀ f, destFun (Fun f) = some f) ∧
    (∀ i, destFun (Inner i) = none) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .fn a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

/- HOL4: ?destInner.
    (!n. destInner (Num n) = NONE) /\
    (!s. destInner (Str s) = NONE) /\
    (!x y. destInner (Cons x y) = NONE) /\
    (!l. destInner (List l) = NONE) /\
    (!ll. destInner (Stream ll) = NONE) /\
    (!f. destInner (Fun f) = NONE) /\
    (!i. destInner (Inner i) = SOME i) -/
theorem destInner_exists :
    ∃ destInner : ffi → Option ffi_inner,
    (∀ n, destInner (Num n) = none) ∧
    (∀ s, destInner (Str s) = none) ∧
    (∀ x y, destInner (Cons x y) = none) ∧
    (∀ l, destInner (List l) = none) ∧
    (∀ ll, destInner (Stream ll) = none) ∧
    (∀ f, destInner (Fun f) = none) ∧
    (∀ i, destInner (Inner i) = some i) := by
  let decode (z : ffi) : Aux.Input :=
    if h : ∃ a, Aux.enc.val a = z then h.choose else .num 0
  have hd (a) : decode (Aux.enc.val a) = a := by
    have h : ∃ b, Aux.enc.val b = Aux.enc.val a := ⟨a, rfl⟩
    simp only [decode, dif_pos h]
    exact Aux.enc.property _ _ h.choose_spec
  refine ⟨fun z => match decode z with
    | .inner a => some a
    | _ => none, ?_⟩
  simp [Num, Str, Cons, List, Stream, Fun, Inner, hd]

end cfFFIType
