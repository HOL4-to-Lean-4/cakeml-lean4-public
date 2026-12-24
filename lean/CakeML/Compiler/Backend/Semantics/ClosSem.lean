import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.FlatLang
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Evaluate
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators

/-! Translation of CakeML `compiler/backend/semantics/closSemScript.sml`: the semantics of closLang.
The constructor `Thunk` of `ref` is not exported (write `.Thunk m v`). -/

open Classical
noncomputable section
namespace closSem
open HOL misc ffi fpSem backend_common closLang
open ast (thunk_mode NotEvaluated Evaluated StrLit W8 W64)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error cmp_result Cmp_val Cmp_type_error compare_int compare_lit copy_array
  xor_bytes)
open semanticPrimitivesProps (shift_lookup)

/- HOL4: ref = ValueArray ('a list)
      | ByteArray (word8 list)
      | Thunk thunk_mode 'a -/
inductive ref (α : Type) where
  | ValueArray : List α → ref α
  | ByteArray : List word8 → ref α
  | Thunk : thunk_mode → α → ref α
export ref (ValueArray ByteArray)
instance {α : Type} : Inhabited (ref α) := ⟨.ValueArray []⟩

/- HOL4: v =
    Number int
  | Word64 word64
  | Block num (v list)
  | ByteVector (word8 list)
  | RefPtr bool num
  | Closure (num option) (v list) (v list) num closLang$exp
  | Recclosure (num option) (v list) (v list) ((num # closLang$exp) list) num -/
inductive v where
  | Number : Int → v
  | Word64 : word64 → v
  | Block : Nat → List v → v
  | ByteVector : List word8 → v
  | RefPtr : Prop → Nat → v
  | Closure : Option Nat → List v → List v → Nat → exp → v
  | Recclosure : Option Nat → List v → List v → List (Nat × exp) → Nat → v
export v (Number Word64 Block ByteVector RefPtr Closure Recclosure)
instance : Inhabited v := ⟨.Number 0⟩

/- HOL4: Type clos_co = ``:num -> 'c # clos_prog`` -/
abbrev clos_co (κ : Type) := Nat → κ × clos_prog

/- HOL4: state =
    <| globals : (closSem$v option) list
     ; refs    : num |-> closSem$v ref
     ; ffi     : 'ffi ffi_state
     ; clock   : num
     ; compile : 'c clos_cc
     ; compile_oracle : 'c clos_co
     ; code    : num |-> (num # closLang$exp # metadata)
     ; max_app : num
     ; ptr_eq_oracle : num -> num -> bool
    |> -/
structure state (κ φ : Type) where
  globals : List (Option v)
  refs : fmap Nat (ref v)
  ffi : ffi_state φ
  clock : Nat
  compile : clos_cc κ
  compile_oracle : clos_co κ
  code : fmap Nat (Nat × exp × metadata)
  max_app : Nat
  ptr_eq_oracle : Nat → Nat → Prop

instance {κ φ : Type} [hk : Nonempty κ] [hf : Nonempty φ] : Nonempty (state κ φ) := by
  obtain ⟨c⟩ := hk
  obtain ⟨x⟩ := hf
  exact ⟨{ globals := [], refs := FEMPTY,
           ffi := initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) x,
           clock := 0, compile := fun _ _ => none, compile_oracle := fun _ => (c, ([], [])),
           code := FEMPTY, max_app := 0, ptr_eq_oracle := fun _ _ => False }⟩

variable {κ φ : Type}

/-! ## Case constants and sizes of the datatypes -/

/- HOL4: ref_CASE (ValueArray a0) f f0 f1 = f a0 ∧ ref_CASE (ByteArray a0) f f0 f1 = f0 a0 ∧
  ref_CASE (Thunk a0 a1) f f0 f1 = f1 a0 a1 -/
def ref_CASE {α β : Type} (x : ref α) (f : List α → β) (f0 : List word8 → β)
    (f1 : thunk_mode → α → β) : β :=
  match x with
  | .ValueArray a => f a
  | .ByteArray a => f0 a
  | .Thunk a b => f1 a b

/- HOL4: v_CASE x f f0 f1 f2 f3 f4 f5: the branches are in constructor order -/
def v_CASE {α : Type} (x : v) (f : Int → α) (f0 : word64 → α) (f1 : Nat → List v → α)
    (f2 : List word8 → α) (f3 : Prop → Nat → α)
    (f4 : Option Nat → List v → List v → Nat → exp → α)
    (f5 : Option Nat → List v → List v → List (Nat × exp) → Nat → α) : α :=
  match x with
  | .Number a => f a
  | .Word64 a => f0 a
  | .Block a b => f1 a b
  | .ByteVector a => f2 a
  | .RefPtr a b => f3 a b
  | .Closure a b c d e => f4 a b c d e
  | .Recclosure a b c d e => f5 a b c d e

/- HOL4: state_CASE (state a0 a1 a2 a3 a4 a5 a6 a7 a8) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 -/
def state_CASE {α : Type} (x : state κ φ) (f : List (Option v) → fmap Nat (ref v) → ffi_state φ → Nat →
    clos_cc κ → clos_co κ → fmap Nat (Nat × exp × metadata) → Nat → (Nat → Nat → Prop) → α) : α :=
  f x.globals x.refs x.ffi x.clock x.compile x.compile_oracle x.code x.max_app x.ptr_eq_oracle

/- HOL4: (∀f0 a0. ref_size f0 (ValueArray a0) = 1 + list_size f0 a0) ∧
  (∀f0 a0. ref_size f0 (ByteArray a0) = 1 + list_size w2n a0) ∧
  ∀f0 a0 a1. ref_size f0 (Thunk a0 a1) = 1 + (thunk_mode_size a0 + f0 a1) -/
def ref_size {α : Type} (f0 : α → Nat) : ref α → Nat
  | .ValueArray a0 => 1 + list_size f0 a0
  | .ByteArray a0 => 1 + list_size w2n a0
  | .Thunk a0 a1 => 1 + (ast.thunk_mode_size a0 + f0 a1)

/- HOL4: (∀a0. v_size (Number a0) = 1) ∧ (∀a0. v_size (Word64 a0) = 1 + w2n a0) ∧
  (∀a0 a1. v_size (Block a0 a1) = 1 + (a0 + list_size v_size a1)) ∧
  (∀a0. v_size (ByteVector a0) = 1 + list_size w2n a0) ∧ (∀a0 a1. v_size (RefPtr a0 a1) = 1 + (bool_size a0 + a1)) ∧
  (∀a0 a1 a2 a3 a4.
     v_size (Closure a0 a1 a2 a3 a4) =
     1 + (option_size (λx. x) a0 + (list_size v_size a1 + (list_size v_size a2 + (a3 + exp_size a4))))) ∧
  ∀a0 a1 a2 a3 a4.
    v_size (Recclosure a0 a1 a2 a3 a4) =
    1 +
    (option_size (λx. x) a0 +
     (list_size v_size a1 + (list_size v_size a2 + (list_size (pair_size (λx. x) exp_size) a3 + a4)))) -/
mutual
def v_size : v → Nat
  | .Number _ => 1
  | .Word64 a0 => 1 + w2n a0
  | .Block a0 a1 => 1 + (a0 + Aux.vs_size a1)
  | .ByteVector a0 => 1 + list_size w2n a0
  | .RefPtr a0 a1 => 1 + (bool_size a0 + a1)
  | .Closure a0 a1 a2 a3 a4 =>
      1 + (option_size (fun x => x) a0 + (Aux.vs_size a1 + (Aux.vs_size a2 + (a3 + exp_size a4))))
  | .Recclosure a0 a1 a2 a3 a4 =>
      1 + (option_size (fun x => x) a0 + (Aux.vs_size a1 + (Aux.vs_size a2 +
        (list_size (pair_size (fun x => x) exp_size) a3 + a4))))

/- HOL4: list_size v_size -/
def Aux.vs_size : List v → Nat
  | [] => 0
  | x :: xs => 1 + v_size x + Aux.vs_size xs
end

theorem Aux.vs_size_eq (xs : List v) : Aux.vs_size xs = list_size v_size xs := by
  induction xs with
  | nil => simp [Aux.vs_size, list_size]
  | cons x xs ih => simp [Aux.vs_size, list_size, ih]

/-! ## Helper functions -/

/- HOL4: get_global n globals =
    if n < LENGTH globals then SOME (EL n globals) else NONE -/
def get_global {α : Type} [Nonempty α] (n : Nat) (globals : List α) : Option α :=
  if n < LENGTH globals then some (EL n globals) else none

/- HOL4: (Boolv b = Block (if b then true_tag else false_tag) []) -/
def Boolv (b : Prop) : v := Block (if b then true_tag else false_tag) []

/- HOL4: (do_cmp x y =
     case x of
     | Number i =>
         (case y of
          | Number j => Cmp_val (compare_int i j)
          | _ => Cmp_type_error)
     | Word64 v =>
         (case y of
          | Word64 w => Cmp_val (compare_int (&w2n v) (&w2n w))
          | _ => Cmp_type_error)
     | Block t1 xs =>
         (case y of
          | Block t2 ys =>
              if t1 = t2 ∧ LENGTH xs = LENGTH ys then do_cmp_list xs ys
              else if is_exn_tag t1 then Cmp_val 1
              else if t1 = t2 then Cmp_val (compare_int (&LENGTH xs) (&LENGTH ys))
              else if NULL xs ∧ ¬NULL ys then Cmp_val (-1)
              else if ¬NULL xs ∧ NULL ys then Cmp_val 1
              else Cmp_val (compare_int (&t1) (&t2))
          | _ => Cmp_type_error)
     | ByteVector cs =>
         (case y of
          | ByteVector ds =>
              compare_lit (StrLit (bytes_to_mlstring cs)) (StrLit (bytes_to_mlstring ds))
          | _ => Cmp_type_error)
     | RefPtr bi i =>
         (case y of
          | RefPtr bj j =>
              if bi ∧ bj then Cmp_val (if i = j then 0 else 1) else Cmp_type_error
          | _ => Cmp_type_error)
     | _ =>
         (case y of
          | Number _ => Cmp_type_error
          | Word64 _ => Cmp_type_error
          | Block _ _ => Cmp_type_error
          | ByteVector _ => Cmp_type_error
          | RefPtr _ _ => Cmp_type_error
          | _ => Cmp_val 0)) ∧
  (do_cmp_list [] [] = Cmp_val 0) ∧
  (do_cmp_list [] (_::ys) = Cmp_val (-1)) ∧
  (do_cmp_list (_::xs) [] = Cmp_val 1) ∧
  (do_cmp_list (x::xs) (y::ys) =
     case do_cmp x y of
     | Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n
     | res => res) -/
mutual
def do_cmp : v → v → cmp_result
  | .Number i, .Number j => Cmp_val (compare_int i j)
  | .Word64 a, .Word64 b => Cmp_val (compare_int (w2n a : Int) (w2n b : Int))
  | .Block t1 xs, .Block t2 ys =>
      if t1 = t2 ∧ LENGTH xs = LENGTH ys then do_cmp_list xs ys
      else if is_exn_tag t1 then Cmp_val 1
      else if t1 = t2 then Cmp_val (compare_int (LENGTH xs : Int) (LENGTH ys : Int))
      else if NULL xs ∧ ¬NULL ys then Cmp_val (-1)
      else if ¬NULL xs ∧ NULL ys then Cmp_val 1
      else Cmp_val (compare_int (t1 : Int) (t2 : Int))
  | .ByteVector cs, .ByteVector ds =>
      compare_lit (StrLit (bytes_to_mlstring cs)) (StrLit (bytes_to_mlstring ds))
  | .RefPtr bi i, .RefPtr bj j =>
      if bi ∧ bj then Cmp_val (if i = j then 0 else 1) else Cmp_type_error
  | .Closure _ _ _ _ _, .Closure _ _ _ _ _ => Cmp_val 0
  | .Closure _ _ _ _ _, .Recclosure _ _ _ _ _ => Cmp_val 0
  | .Recclosure _ _ _ _ _, .Closure _ _ _ _ _ => Cmp_val 0
  | .Recclosure _ _ _ _ _, .Recclosure _ _ _ _ _ => Cmp_val 0
  | _, _ => Cmp_type_error

def do_cmp_list : List v → List v → cmp_result
  | [], [] => Cmp_val 0
  | [], _ :: _ => Cmp_val (-1)
  | _ :: _, [] => Cmp_val 1
  | x :: xs, y :: ys =>
      match do_cmp x y with
      | .Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n
      | res => res
end

/- HOL4: (v_to_list (Block tag []) =
     if tag = nil_tag then SOME [] else NONE) ∧
  (v_to_list (Block tag [h;bt]) =
     if tag = cons_tag then
       (case v_to_list bt of
        | SOME t => SOME (h::t)
        | _ => NONE )
     else NONE) ∧
  (v_to_list _ = NONE) -/
def v_to_list : v → Option (List v)
  | .Block tag [] => if tag = nil_tag then some [] else none
  | .Block tag [h, bt] =>
      if tag = cons_tag then
        match v_to_list bt with
        | some t => some (h :: t)
        | none => none
      else none
  | _ => none

/- HOL4: list_to_v [] = Block nil_tag [] /\
  list_to_v (x::xs) = Block cons_tag [x; list_to_v xs] -/
def list_to_v : List v → v
  | [] => Block nil_tag []
  | x :: xs => Block cons_tag [x, list_to_v xs]

/- HOL4: Unit = Block tuple_tag [] -/
def Unit : v := Block tuple_tag []

/- HOL4: v_to_mlstring lv =
    case lv of
    | ByteVector bs => SOME (bytes_to_mlstring bs)
    | _ => NONE -/
def v_to_mlstring (lv : v) : Option mlstring.mlstring :=
  match lv with
  | .ByteVector bs => some (bytes_to_mlstring bs)
  | _ => none

/- HOL4: v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns) -/
def v_to_words (lv : v) : Option (List word64) :=
  option_some (fun ns => v_to_list lv = some (MAP Word64 ns))

/- HOL4: do_install vs ^s =
      (case vs of
       | [v1;v2] =>
           (case (v_to_mlstring v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                (if DISJOINT (FDOM s.code) (set (MAP FST (SND progs))) /\
                    ALL_DISTINCT (MAP FST (SND progs)) then
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (exps,aux) =>
                      if bytes = bytes' ∧ data = data' ∧
                         FST(new_oracle 0) = cfg' ∧ exps <> [] then
                       (let s' =
                          s with <|
                             code := s.code |++ aux
                           ; compile_oracle := new_oracle
                           ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle
                           ; clock := s.clock - 1
                           |>
                        in
                          if s.clock = 0
                          then (Rerr(Rabort Rtimeout_error),s')
                          else (Rval exps, s'))
                      else ((Rerr(Rabort Rtype_error):(closLang$exp list,v)result),s)
                  | _ => (Rerr(Rabort Rtype_error),s))
                  else (Rerr(Rabort Rtype_error),s))
            | _ => (Rerr(Rabort Rtype_error),s))
       | _ => (Rerr(Rabort Rtype_error),s)) -/
def do_install (vs : List v) (s : state κ φ) : result (List exp) v × state κ φ :=
  match vs with
  | [v1, v2] =>
    match v_to_mlstring v1, v_to_words v2 with
    | some bytes, some data =>
      let cfg := (s.compile_oracle 0).1
      let progs := (s.compile_oracle 0).2
      let new_oracle := shift_seq 1 s.compile_oracle
      if DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst progs.2)) ∧
          ALL_DISTINCT (MAP Prod.fst progs.2) then
        match s.compile cfg progs with
        | some (bytes', data', cfg') =>
          if bytes = bytes' ∧ data = data' ∧ (new_oracle 0).1 = cfg' ∧ progs.1 ≠ [] then
            let s' : state κ φ :=
              { s with
                code := FUPDATE_LIST s.code progs.2
                compile_oracle := new_oracle
                ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle
                clock := s.clock - 1 }
            if s.clock = 0 then (Rerr (Rabort Rtimeout_error), s')
            else (Rval progs.1, s')
          else (Rerr (Rabort Rtype_error), s)
        | none => (Rerr (Rabort Rtype_error), s)
      else (Rerr (Rabort Rtype_error), s)
    | _, _ => (Rerr (Rabort Rtype_error), s)
  | _ => (Rerr (Rabort Rtype_error), s)

/- HOL4: make_const (ConstInt i) = Number i ∧
  make_const (ConstStr s) = ByteVector (MAP (n2w o ORD) (mlstring$explode s)) ∧
  make_const (ConstWord64 w) = Word64 w ∧
  make_const (ConstCons t cs) = Block t (MAP make_const cs) -/
def make_const : const → v
  | .ConstInt i => Number i
  | .ConstStr s => ByteVector (MAP (n2w ∘ ORD) (mlstring.explode s))
  | .ConstWord64 w => Word64 w
  | .ConstCons t cs => Block t (cs.map make_const)

/- HOL4: smallnum_witness_length refs (Block tag xs) =
    (if tag = 0 then SOME (256 * LENGTH xs) else NONE) /\
  smallnum_witness_length refs (ByteVector xs) = SOME (32 * LENGTH xs) /\
  smallnum_witness_length refs (RefPtr _ ptr) =
    (case FLOOKUP refs ptr of
       SOME (ValueArray xs) => SOME (256 * LENGTH xs)
     | SOME (ByteArray xs) => SOME (32 * LENGTH xs)
     | _ => NONE) /\
  smallnum_witness_length refs v = NONE -/
def smallnum_witness_length {α : Type} (refs : fmap Nat (ref α)) : v → Option Nat
  | .Block tag xs => if tag = 0 then some (256 * LENGTH xs) else none
  | .ByteVector xs => some (32 * LENGTH xs)
  | .RefPtr _ ptr =>
      match FLOOKUP refs ptr with
      | some (.ValueArray xs) => some (256 * LENGTH xs)
      | some (.ByteArray xs) => some (32 * LENGTH xs)
      | _ => none
  | _ => none

/- HOL4: do_int_app (Const n) [] = SOME (Number n) /\
  do_int_app (Add) [Number n1;Number n2] = SOME (Number (n1 + n2)) /\
  do_int_app (Sub) [Number n1;Number n2] = SOME (Number (n1 - n2)) /\
  do_int_app (Mult) [Number n1;Number n2] = SOME (Number (n1 * n2)) /\
  do_int_app (Div) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 / n2))) /\
  do_int_app (Mod) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 % n2))) /\
  do_int_app (Less) [Number n1;Number n2] = SOME (Boolv (n1 < n2)) /\
  do_int_app (LessEq) [Number n1;Number n2] = SOME (Boolv (n1 <= n2)) /\
  do_int_app (Greater) [Number n1;Number n2] = SOME (Boolv (n1 > n2)) /\
  do_int_app (GreaterEq) [Number n1;Number n2] = SOME (Boolv (n1 >= n2)) /\
  do_int_app (Smallnum op) [Number i; Number j] =
    OPTION_MAP (\r. case r of INL n => Number n | INR b => Boolv b)
      (backendProps$bounded_smallnum_app NONE op i j) /\
  do_int_app (op:closLang$int_op) (vs:closSem$v list) = NONE -/
def do_int_app : int_op → List v → Option v
  | .Const n, [] => some (Number n)
  | .Add, [.Number n1, .Number n2] => some (Number (n1 + n2))
  | .Sub, [.Number n1, .Number n2] => some (Number (n1 - n2))
  | .Mult, [.Number n1, .Number n2] => some (Number (n1 * n2))
  | .Div, [.Number n1, .Number n2] => if n2 = 0 then none else some (Number (int_div n1 n2))
  | .Mod, [.Number n1, .Number n2] => if n2 = 0 then none else some (Number (int_mod n1 n2))
  | .Less, [.Number n1, .Number n2] => some (Boolv (n1 < n2))
  | .LessEq, [.Number n1, .Number n2] => some (Boolv (n1 ≤ n2))
  | .Greater, [.Number n1, .Number n2] => some (Boolv (n1 > n2))
  | .GreaterEq, [.Number n1, .Number n2] => some (Boolv (n1 ≥ n2))
  | .Smallnum o, [.Number i, .Number j] =>
      OPTION_MAP (fun r : Sum Int Prop => match r with | .inl n => Number n | .inr b => Boolv b)
        (backendProps.bounded_smallnum_app none o i j)
  | _, _ => none

/- HOL4: (opw_lookup Andw = word_and) ∧
  (opw_lookup Orw = word_or) ∧
  (opw_lookup Xor = word_xor) ∧
  (opw_lookup Add = word_add) ∧
  (opw_lookup Sub = word_sub) -/
def opw_lookup {α : Type} : opw → word α → word α → word α
  | .Andw => word_and
  | .Orw => word_or
  | .Xor => word_xor
  | .Add => word_add
  | .Sub => word_sub

/- HOL4: (do_word_app (WordOpw W8 opw) [Number n1; Number n2] =
       (case some (w1:word8,w2:word8). n1 = &(w2n w1) ∧ n2 = &(w2n w2) of
        | NONE => NONE
        | SOME (w1,w2) => SOME (Number &(w2n (opw_lookup opw w1 w2))))) /\
  do_word_app (WordOpw W64 opw) [Word64 w1; Word64 w2] =
        SOME (Word64 (opw_lookup opw w1 w2)) /\
  do_word_app (WordTest W8 test) [Number n1; Number n2] =
       (if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
          (case test of
           | Equal       => SOME (Boolv (n1 = n2))
           | Compare cmp => SOME (Boolv (int_cmp cmp n1 n2))
           | _           => NONE)
        else NONE) /\
  do_word_app (WordShift W8 sh n) [Number i] =
       (case some (w:word8). i = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Number &(w2n (shift_lookup sh w n)))) /\
  do_word_app (WordShift W64 sh n) [Word64 w] =
       SOME (Word64 (shift_lookup sh w n)) /\
  do_word_app (WordShiftVar W8 sh) [Number i; Number n] =
       (case some (w:word8,count:word8). i = &(w2n w) /\ n = &(w2n count) of
        | NONE => NONE
        | SOME (w,count) => SOME (Number &(w2n (shift_lookup sh w (w2n count))))) /\
  do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 count] =
       SOME (Word64 (shift_lookup sh w (w2n count))) /\
  do_word_app (WordFromInt) [Number i] =
       SOME (Word64 (i2w i)) /\
  do_word_app WordToInt [Word64 w] =
       SOME (Number (&(w2n w))) /\
  do_word_app (WordFromWord T) [Word64 w] =
       SOME (Number (&(w2n ((w2w:word64->word8) w)))) /\
  do_word_app (WordFromWord F) [Number n] =
       (case some (w:word8). n = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Word64 (w2w w))) /\
  do_word_app (FP_top t_op) ws =
        (case ws of
         | [Word64 w1; Word64 w2; Word64 w3] =>
             (SOME (Word64 (fp_top_comp t_op w1 w2 w3)))
         | _ => NONE) /\
  do_word_app (FP_bop bop) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Word64 (fp_bop_comp bop w1 w2)))
         | _ => NONE) /\
  do_word_app (FP_uop uop) ws =
        (case ws of
         | [Word64 w] => (SOME (Word64 (fp_uop_comp uop w)))
         | _ => NONE) /\
  do_word_app (FP_cmp cmp) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Boolv (fp_cmp_comp cmp w1 w2)))
         | _ => NONE) /\
  do_word_app (op:closLang$word_op) (vs:closSem$v list) = NONE -/
def do_word_app : word_op → List v → Option v
  | .WordOpw .W8 opw, [.Number n1, .Number n2] =>
      match option_some (fun p : word8 × word8 => n1 = (w2n p.1 : Int) ∧ n2 = (w2n p.2 : Int)) with
      | none => none
      | some (w1, w2) => some (Number (w2n (opw_lookup opw w1 w2) : Int))
  | .WordOpw .W64 opw, [.Word64 w1, .Word64 w2] => some (Word64 (opw_lookup opw w1 w2))
  | .WordTest .W8 test, [.Number n1, .Number n2] =>
      if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
        match test with
        | .Equal => some (Boolv (n1 = n2))
        | .Compare cmp => some (Boolv (semanticPrimitives.int_cmp cmp n1 n2))
        | _ => none
      else none
  | .WordShift .W8 sh n, [.Number i] =>
      match option_some (fun w : word8 => i = (w2n w : Int)) with
      | none => none
      | some w => some (Number (w2n (shift_lookup sh w n) : Int))
  | .WordShift .W64 sh n, [.Word64 w] => some (Word64 (shift_lookup sh w n))
  | .WordShiftVar .W8 sh, [.Number i, .Number n] =>
      match option_some (fun p : word8 × word8 => i = (w2n p.1 : Int) ∧ n = (w2n p.2 : Int)) with
      | none => none
      | some (w, count) => some (Number (w2n (shift_lookup sh w (w2n count)) : Int))
  | .WordShiftVar .W64 sh, [.Word64 w, .Word64 count] => some (Word64 (shift_lookup sh w (w2n count)))
  | .WordFromInt, [.Number i] => some (Word64 (i2w i))
  | .WordToInt, [.Word64 w] => some (Number (w2n w : Int))
  | .WordFromWord b, [.Word64 w] =>
      if b then some (Number (w2n (w2w w : word8) : Int)) else none
  | .WordFromWord b, [.Number n] =>
      if b then none else
        match option_some (fun w : word8 => n = (w2n w : Int)) with
        | none => none
        | some w => some (Word64 (w2w w))
  | .FP_top t_op, [.Word64 w1, .Word64 w2, .Word64 w3] => some (Word64 (fp_top_comp t_op w1 w2 w3))
  | .FP_bop bop, [.Word64 w1, .Word64 w2] => some (Word64 (fp_bop_comp bop w1 w2))
  | .FP_uop uop, [.Word64 w] => some (Word64 (fp_uop_comp uop w))
  | .FP_cmp cmp, [.Word64 w1, .Word64 w2] => some (Boolv (fp_cmp_comp cmp w1 w2))
  | _, _ => none

/- HOL4: do_word_app (WordShiftVar W8 sh)
    [Number (&(w2n (w:word8))); Number (&(w2n (n:word8)))] =
  SOME (Number (&(w2n (shift_lookup sh w (w2n n))))) -/
theorem do_word_app_WordShiftVar8 {sh : ast.shift} {w n : word8} :
    do_word_app (WordShiftVar .W8 sh) [Number (w2n w : Int), Number (w2n n : Int)] =
      some (Number (w2n (shift_lookup sh w (w2n n)) : Int)) := by
  let P := fun p : word8 × word8 => (w2n w : Int) = (w2n p.1 : Int) ∧ (w2n n : Int) = (w2n p.2 : Int)
  have h : ∃ p, P p := ⟨(w,n),rfl,rfl⟩
  have he : epsilon P = (w,n) := by
    have ht := epsilon_spec h
    exact Prod.ext (BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp ht.1).symm)
      (BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp ht.2).symm)
  rw [do_word_app, show option_some P = some (w,n) by rw [option_some, dif_pos h, he]]

/- HOL4: do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 n] =
  SOME (Word64 (shift_lookup sh w (w2n n))) -/
theorem do_word_app_WordShiftVar64 {sh : ast.shift} {w n : word64} :
    do_word_app (WordShiftVar .W64 sh) [Word64 w, Word64 n] =
      some (Word64 (shift_lookup sh w (w2n n))) := by
  rfl

/- HOL4: dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v -/
inductive dest_thunk_ret where
  | BadRef
  | NotThunk
  | IsThunk : thunk_mode → v → dest_thunk_ret
  deriving Inhabited
export dest_thunk_ret (BadRef NotThunk IsThunk)

/- HOL4: (∀v v0 f. dest_thunk_ret_CASE BadRef v v0 f = v) ∧ (∀v v0 f. dest_thunk_ret_CASE NotThunk v v0 f = v0) ∧
  ∀a0 a1 v v0 f. dest_thunk_ret_CASE (IsThunk a0 a1) v v0 f = f a0 a1 -/
def dest_thunk_ret_CASE {α : Type} (x : dest_thunk_ret) (a a0 : α) (f : thunk_mode → v → α) : α :=
  match x with
  | .BadRef => a
  | .NotThunk => a0
  | .IsThunk m w => f m w

/- HOL4: dest_thunk_ret_size BadRef = 0 ∧ dest_thunk_ret_size NotThunk = 0 ∧
  ∀a0 a1. dest_thunk_ret_size (IsThunk a0 a1) = 1 + (thunk_mode_size a0 + v_size a1) -/
def dest_thunk_ret_size : dest_thunk_ret → Nat
  | .BadRef => 0
  | .NotThunk => 0
  | .IsThunk a0 a1 => 1 + (ast.thunk_mode_size a0 + v_size a1)

/- HOL4: dest_thunk [RefPtr b ptr] refs =
    (case FLOOKUP refs ptr of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs refs = NotThunk -/
def dest_thunk (vs : List v) (refs : fmap Nat (ref v)) : dest_thunk_ret :=
  match vs with
  | [.RefPtr b ptr] =>
      match FLOOKUP refs ptr with
      | none => BadRef
      | some (.Thunk .Evaluated w) => if b then BadRef else IsThunk Evaluated w
      | some (.Thunk .NotEvaluated w) => if b then BadRef else IsThunk NotEvaluated w
      | some _ => NotThunk
  | _ => NotThunk

/- HOL4: store_thunk ptr v refs =
    case FLOOKUP refs ptr of
    | SOME (Thunk NotEvaluated _) => SOME (refs |+ (ptr,v))
    | _ => NONE -/
def store_thunk {α β : Type} (ptr : α) (x : ref β) (refs : fmap α (ref β)) : Option (fmap α (ref β)) :=
  match FLOOKUP refs ptr with
  | some (.Thunk .NotEvaluated _) => some (FUPDATE refs (ptr, x))
  | _ => none

/- HOL4: update_thunk [RefPtr F ptr] refs [v] =
    (case dest_thunk [v] refs of
     | NotThunk => store_thunk ptr (Thunk Evaluated v) refs
     | _ => NONE) ∧
  update_thunk _ _ _ = NONE -/
def update_thunk (vs : List v) (refs : fmap Nat (ref v)) (ws : List v) : Option (fmap Nat (ref v)) :=
  match vs, ws with
  | [.RefPtr b ptr], [w] =>
      if b then none else
        match dest_thunk [w] refs with
        | .NotThunk => store_thunk ptr (.Thunk Evaluated w) refs
        | _ => none
  | _, _ => none

/- HOL4: bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk [v] refs ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (w : v) (refs : fmap Nat (ref v)) : Prop :=
  m = Evaluated ∧ dest_thunk [w] refs ≠ NotThunk

/- HOL4: do_app (op:closLang$op) (vs:closSem$v list) ^s =
    case (op,vs) of
    | (GlobOp (Global n),[]:closSem$v list) =>
        (case get_global n s.globals of
         | SOME (SOME v) => (Rval (v,s))
         | _ => Error)
    | (GlobOp (Global _),[Number i]) =>
        (if i < 0 then Error else
         case get_global (Num i) s.globals of
         | SOME (SOME v) => (Rval (v,s))
         | _ => Error)
    | (GlobOp (SetGlobal n),[v]) =>
        (case get_global n s.globals of
         | SOME NONE => Rval (Unit,
             s with globals := (LUPDATE (SOME v) n s.globals))
         | _ => Error)
    | (GlobOp AllocGlobal,[Number i]) =>
        (if i < 0 then Error
         else Rval (Unit, s with globals := s.globals ++ REPLICATE (Num i) NONE))
    | (BlockOp (Constant c),[]) => Rval (make_const c, s)
    | (BlockOp (Cons tag),xs) => Rval (Block tag xs, s)
    | (BlockOp (ConsExtend tag), Block _ xs'::Number lower::Number len::Number tot::xs) =>
        if lower < 0 ∨ len < 0 ∨ &LENGTH xs' < lower + len ∨
           tot = 0 ∨ tot ≠ &LENGTH xs + len then
          Error
        else
          Rval (Block tag (xs++TAKE (Num len) (DROP (Num lower) xs')), s)
    | (BlockOp (ConsExtend tag),_) => Error
    | (MemOp El,[Block tag xs; Number i]) =>
        if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | (MemOp El,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (EL (Num i) xs, s)
             else Error)
         | _ => Error)
    | (BlockOp (BoolTest test),[v1;v2]) =>
        (if (v1 ≠ Boolv T ∧ v1 ≠ Boolv F) then Error else
         if (v2 ≠ Boolv T ∧ v2 ≠ Boolv F) then Error else
           Rval (Boolv (v1 = v2), s))
    | (BlockOp BoolNot,[v1]) =>
        (if v1 = Boolv T then Rval (Boolv F, s) else
         if v1 = Boolv F then Rval (Boolv T, s) else Error)
    | (BlockOp (ElemAt n),[Block tag xs]) =>
        if n < LENGTH xs then Rval (EL n xs, s) else Error
    | (BlockOp ListAppend, [x1; x2]) =>
        (case (v_to_list x1, v_to_list x2) of
        | (SOME xs, SOME ys) => Rval (list_to_v (xs ++ ys), s)
        | _ => Error)
    | (BlockOp LengthBlock,[Block tag xs]) =>
        Rval (Number (&LENGTH xs), s)
    | (MemOp Length,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ValueArray xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp LengthByte,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ByteArray xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp (RefByte F),[Number i;Number b]) =>
         if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
           let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
             Rval (RefPtr T ptr, s with refs := s.refs |+
               (ptr,ByteArray (REPLICATE (Num i) (i2w b))))
         else Error
    | (MemOp RefArray,[Number i;v]) =>
        if 0 ≤ i then
          let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
            Rval (RefPtr T ptr, s with refs := s.refs |+
              (ptr,ValueArray (REPLICATE (Num i) v)))
         else Error
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                0 ≤ b ∧ b < 256 then
               Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                 LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                   (DROP (Num start) (TAKE (Num end) ws)))))),s)
             else Error
         | _ => Error)
    | (MemOp DerefByte,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
            (if 0 ≤ i ∧ i < &LENGTH ws
             then Rval (Number (& (w2n (EL (Num i) ws))),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateByte,[RefPtr _ ptr; Number i; Number b]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray bs) =>
            (if 0 ≤ i ∧ i < &LENGTH bs ∧ (∃w:word8. b = & (w2n w))
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray (LUPDATE (i2w b) (Num i) bs)))
             else Error)
         | _ => Error)
    | (MemOp DerefBit,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH ws
             then Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8)),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateBit,[RefPtr _ ptr; Number i; v]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray bs) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH bs ∧ (v = Boolv T ∨ v = Boolv F)
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                           (EL (Num i DIV 8) bs))
                                          (Num i DIV 8) bs)))
             else Error)
         | _ => Error)
    | (MemOp ConcatByteVec,[lv]) =>
        (case (some wss. v_to_list lv = SOME (MAP ByteVector wss)) of
         | SOME wss => Rval (ByteVector (FLAT wss), s)
         | _ => Error)
    | (BlockOp (FromList n),[lv]) =>
        (case v_to_list lv of
         | SOME vs => Rval (Block n vs, s)
         | _ => Error)
    | (MemOp FromListByte,[lv]) =>
        (case some ns. v_to_list lv = SOME (MAP (Number o $&) ns) ∧ EVERY (λn. n < 256) ns of
         | SOME ns => Rval (ByteVector (MAP n2w ns), s)
         | NONE => Error)
    | (MemOp ToListByte,[ByteVector bs]) =>
        (Rval (list_to_v (MAP (\b. Number (& (w2n b))) bs), s))
    | (MemOp LengthByteVec,[ByteVector bs]) =>
        (Rval (Number (& LENGTH bs), s))
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; ByteVector ws]) =>
        (if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                0 ≤ b ∧ b < 256 then
           Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                 LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                   (DROP (Num start) (TAKE (Num end) ws)))))),s)
         else Error)
    | (MemOp DerefByteVec,[ByteVector bs; Number i]) =>
        (if 0 ≤ i ∧ i < &LENGTH bs then
           Rval (Number (&(w2n(EL (Num i) bs))), s)
         else Error)
    | (MemOp (CopyWord F),[Block tag ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case FLOOKUP s.refs dst of
         | SOME (ValueArray ds) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ValueArray ws), SOME (ValueArray ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord T),[Block tag ws; Number srcoff; Number len]) =>
        (case copy_array (ws,srcoff) len NONE of
         | SOME ds => Rval (Block 0 ds, s)
         | NONE => Error)
    | (MemOp (CopyWord T),[RefPtr _ src; Number srcoff; Number len]) =>
        (case FLOOKUP s.refs src of
         | SOME (ValueArray ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds => Rval (Block 0 ds, s)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte F),[ByteVector ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case FLOOKUP s.refs dst of
         | SOME (ByteArray ds) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ByteArray ws), SOME (ByteArray ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte T),[ByteVector ws; Number srcoff; Number len]) =>
       (case copy_array (ws,srcoff) len NONE of
        | SOME ds => Rval (ByteVector ds, s)
        | _ => Error)
    | (MemOp (CopyByte T),[RefPtr _ src; Number srcoff; Number len]) =>
       (case FLOOKUP s.refs src of
        | SOME (ByteArray ws) =>
          (case copy_array (ws,srcoff) len NONE of
           | SOME ds => Rval (ByteVector ds, s)
           | _ => Error)
        | _ => Error)
    | (MemOp XorByte,[RefPtr _ dst; ByteVector ws]) =>
       (case FLOOKUP s.refs dst of
        | SOME (ByteArray ds) =>
          (case xor_bytes ws ds of
           | SOME ds1 => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray ds1))
           | _ => Error)
        | _ => Error)
    | (MemOp (StringCmp b cmp),[ByteVector b1; ByteVector b2]) =>
       (let s1 = implode (MAP (CHR o w2n) b1) in
        let s2 = implode (MAP (CHR o w2n) b2) in
          Rval (Boolv (semanticPrimitives$str_cmp b cmp s1 s2), s))
    | (BlockOp (TagEq n),[Block tag xs]) =>
        Rval (Boolv (tag = n), s)
    | (BlockOp (LenEq l),[Block tag xs]) =>
        Rval (Boolv (LENGTH xs = l),s)
    | (BlockOp (TagLenEq n l),[Block tag xs]) =>
        Rval (Boolv (tag = n ∧ LENGTH xs = l),s)
    | (BlockOp (EqualConst p),[x1]) =>
        (case p of
         | Int i => (case x1 of Number j => Rval (Boolv (i = j), s) | _ => Error)
         | W64 i => (case x1 of Word64 j => Rval (Boolv (i = j), s) | _ => Error)
         | Str i => (case x1 of
                     | ByteVector j => Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i)), s)
                     | _ => Error)
         | _ => Error)
    | (BlockOp PolyCompare,[x1;x2]) =>
        (case do_cmp x1 x2 of
         | Cmp_val n => Rval (Number n, s)
         | _ => Error)
    | (BlockOp Equal,[x1;x2]) =>
        (case do_cmp x1 x2 of
         | Cmp_val n => Rval (Boolv (n = 0), s)
         | _ => Error)
    | (BlockOp PtrEqual,[x1;x2]) =>
        (case do_cmp x1 x2 of
         | Cmp_val n =>
             Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
                   s with ptr_eq_oracle :=
                     (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
         | _ => Error)
    | (MemOp Ref,xs) =>
        let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
          Rval (RefPtr T ptr, s with refs := s.refs |+ (ptr,ValueArray xs))
    | (MemOp Update,[RefPtr _ ptr; Number i; x]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (Unit, s with refs := s.refs |+
                              (ptr,ValueArray (LUPDATE x (Num i) xs)))
             else Error)
         | _ => Error)
    | (IntOp (Smallnum smallop), [Number i; Number j; witness]) =>
        (case smallnum_witness_length s.refs witness of
           NONE => Error
         | SOME len =>
             case backendProps$bounded_smallnum_app (SOME len) smallop i j of
               NONE => Error
             | SOME (INL n) => Rval (Number n,s)
             | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp int_op, vs) =>
        (case do_int_app int_op vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (WordOp word_op, vs) =>
        (case do_word_app word_op vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (FFI n, [ByteVector conf; RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
           (case call_FFI s.ffi (ExtCall n) conf ws of
            | FFI_return ffi' ws' =>
                Rval (Unit,
                      s with <| refs := s.refs |+ (ptr,ByteArray ws')
                              ; ffi   := ffi'|>)
            | FFI_final outcome =>
                Rerr (Rabort (Rffi_error outcome)))
         | _ => Error)
    | (BlockOp BoundsCheckBlock,[Block tag ys; Number i]) =>
        Rval (Boolv (0 <= i /\ i < & LENGTH ys),s)
    | (MemOp (BoundsCheckByte loose),[ByteVector bs; Number i]) =>
        Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH bs)),s)
    | (MemOp (BoundsCheckByte loose),[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
             Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH ws)),s)
         | _ => Error)
    | (MemOp BoundsCheckBit,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray ws) =>
             Rval (Boolv (0 <= i /\ i < 8 * & LENGTH ws),s)
         | _ => Error)
    | (MemOp BoundsCheckArray,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray ws) =>
             Rval (Boolv (0 <= i /\ i < & LENGTH ws),s)
         | _ => Error)
    | (MemOp ConfigGC,[Number _; Number _]) => (Rval (Unit, s))
    | (ThunkOp th_op, vs) =>
        (case (th_op,vs) of
         | (AllocThunk m, [v]) =>
             (if bad_thunk_update m v s.refs then Error else
              let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
                Rval (RefPtr F ptr, s with refs := s.refs |+ (ptr,Thunk m v)))
         | (UpdateThunk m, [RefPtr F ptr; v]) =>
             (if bad_thunk_update m v s.refs then Error else
              case FLOOKUP s.refs ptr of
              | SOME (Thunk NotEvaluated _) =>
                 Rval (Unit, s with refs := s.refs |+ (ptr,Thunk m v))
              | _ => Error)
         | _ => Error)
    | _ => Error
  where Error = Rerr (Rabort Rtype_error) -/
def do_app (op : op) (vs : List v) (s : state κ φ) : result (v × state κ φ) v :=
  let Error : result (v × state κ φ) v := Rerr (Rabort Rtype_error)
  match op with
  | .GlobOp gop =>
    match gop, vs with
    | .Global n, [] =>
      match get_global n s.globals with
      | some (some x) => Rval (x, s)
      | _ => Error
    | .Global _, [.Number i] =>
      if i < 0 then Error else
        match get_global (Num i) s.globals with
        | some (some x) => Rval (x, s)
        | _ => Error
    | .SetGlobal n, [x] =>
      match get_global n s.globals with
      | some none => Rval (Unit, { s with globals := LUPDATE (some x) n s.globals })
      | _ => Error
    | .AllocGlobal, [.Number i] =>
      if i < 0 then Error
      else Rval (Unit, { s with globals := s.globals ++ REPLICATE (Num i) none })
    | _, _ => Error
  | .BlockOp bop =>
    match bop, vs with
    | .Constant c, [] => Rval (make_const c, s)
    | .Cons tag, xs => Rval (Block tag xs, s)
    | .ConsExtend tag, .Block _ xs' :: .Number lower :: .Number len :: .Number tot :: xs =>
      if lower < 0 ∨ len < 0 ∨ (LENGTH xs' : Int) < lower + len ∨
          tot = 0 ∨ tot ≠ (LENGTH xs : Int) + len then Error
      else Rval (Block tag (xs ++ TAKE (Num len) (DROP (Num lower) xs')), s)
    | .BoolTest _, [v1, v2] =>
      if v1 ≠ Boolv True ∧ v1 ≠ Boolv False then Error else
      if v2 ≠ Boolv True ∧ v2 ≠ Boolv False then Error else
        Rval (Boolv (v1 = v2), s)
    | .BoolNot, [v1] =>
      if v1 = Boolv True then Rval (Boolv False, s) else
      if v1 = Boolv False then Rval (Boolv True, s) else Error
    | .ElemAt n, [.Block _ xs] => if n < LENGTH xs then Rval (EL n xs, s) else Error
    | .ListAppend, [x1, x2] =>
      match v_to_list x1, v_to_list x2 with
      | some xs, some ys => Rval (list_to_v (xs ++ ys), s)
      | _, _ => Error
    | .LengthBlock, [.Block _ xs] => Rval (Number (LENGTH xs : Int), s)
    | .FromList n, [lv] =>
      match v_to_list lv with
      | some ws => Rval (Block n ws, s)
      | none => Error
    | .TagEq n, [.Block tag _] => Rval (Boolv (tag = n), s)
    | .LenEq l, [.Block _ xs] => Rval (Boolv (LENGTH xs = l), s)
    | .TagLenEq n l, [.Block tag xs] => Rval (Boolv (tag = n ∧ LENGTH xs = l), s)
    | .EqualConst p, [x1] =>
      match p, x1 with
      | .Int i, .Number j => Rval (Boolv (i = j), s)
      | .W64 i, .Word64 j => Rval (Boolv (i = j), s)
      | .Str i, .ByteVector j => Rval (Boolv (j = MAP (n2w ∘ ORD) (mlstring.explode i)), s)
      | _, _ => Error
    | .PolyCompare, [x1, x2] =>
      match do_cmp x1 x2 with
      | .Cmp_val n => Rval (Number n, s)
      | _ => Error
    | .Equal, [x1, x2] =>
      match do_cmp x1 x2 with
      | .Cmp_val n => Rval (Boolv (n = 0), s)
      | _ => Error
    | .PtrEqual, [x1, x2] =>
      match do_cmp x1 x2 with
      | .Cmp_val n =>
        Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
          { s with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle })
      | _ => Error
    | .BoundsCheckBlock, [.Block _ ys, .Number i] =>
      Rval (Boolv (0 ≤ i ∧ i < (LENGTH ys : Int)), s)
    | _, _ => Error
  | .MemOp mop =>
    match mop, vs with
    | .El, [.Block _ xs, .Number i] =>
      if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | .El, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) =>
        if 0 ≤ i ∧ i < (LENGTH xs : Int) then Rval (EL (Num i) xs, s) else Error
      | _ => Error
    | .Length, [.RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) => Rval (Number (LENGTH xs : Int), s)
      | _ => Error
    | .LengthByte, [.RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray xs) => Rval (Number (LENGTH xs : Int), s)
      | _ => Error
    | .RefByte immutable, [.Number i, .Number b] =>
      if immutable then Error else
      if 0 ≤ i ∧ (∃ w : word8, b = (w2n w : Int)) then
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr True ptr,
          { s with refs := FUPDATE s.refs (ptr, ByteArray (REPLICATE (Num i) (i2w b))) })
      else Error
    | .RefArray, [.Number i, x] =>
      if 0 ≤ i then
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr True ptr,
          { s with refs := FUPDATE s.refs (ptr, ValueArray (REPLICATE (Num i) x)) })
      else Error
    | .ScanByte neq, [.Number start, .Number stop, .Number b, .RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ stop ∧ stop ≤ (LENGTH ws : Int) ∧
            0 ≤ b ∧ b < 256 then
          Rval (Number ((if Num stop ≤ Num start then Num stop else Num start +
            LENGTH (SPLITP (fun w => (w = i2w b) ↔ ¬ neq)
              (DROP (Num start) (TAKE (Num stop) ws))).1 : Nat) : Int), s)
        else Error
      | _ => Error
    | .DerefByte, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) =>
        if 0 ≤ i ∧ i < (LENGTH ws : Int) then Rval (Number (w2n (EL (Num i) ws) : Int), s) else Error
      | _ => Error
    | .UpdateByte, [.RefPtr _ ptr, .Number i, .Number b] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray bs) =>
        if 0 ≤ i ∧ i < (LENGTH bs : Int) ∧ (∃ w : word8, b = (w2n w : Int)) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray (LUPDATE (i2w b) (Num i) bs)) })
        else Error
      | _ => Error
    | .DerefBit, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8)), s)
        else Error
      | _ => Error
    | .UpdateBit, [.RefPtr _ ptr, .Number i, x] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray bs) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH bs : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray
            (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) bs)) (Num i / 8) bs)) })
        else Error
      | _ => Error
    | .ConcatByteVec, [lv] =>
      match option_some (fun wss => v_to_list lv = some (MAP ByteVector wss)) with
      | some wss => Rval (ByteVector (FLAT wss), s)
      | none => Error
    | .FromListByte, [lv] =>
      match option_some (fun ns : List Nat =>
          v_to_list lv = some (MAP (fun n : Nat => Number (n : Int)) ns) ∧ EVERY (fun n => n < 256) ns) with
      | some ns => Rval (ByteVector (MAP n2w ns), s)
      | none => Error
    | .ToListByte, [.ByteVector bs] =>
      Rval (list_to_v (MAP (fun b => Number (w2n b : Int)) bs), s)
    | .LengthByteVec, [.ByteVector bs] => Rval (Number (LENGTH bs : Int), s)
    | .ScanByte neq, [.Number start, .Number stop, .Number b, .ByteVector ws] =>
      if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ stop ∧ stop ≤ (LENGTH ws : Int) ∧
          0 ≤ b ∧ b < 256 then
        Rval (Number ((if Num stop ≤ Num start then Num stop else Num start +
          LENGTH (SPLITP (fun w => (w = i2w b) ↔ ¬ neq)
            (DROP (Num start) (TAKE (Num stop) ws))).1 : Nat) : Int), s)
      else Error
    | .DerefByteVec, [.ByteVector bs, .Number i] =>
      if 0 ≤ i ∧ i < (LENGTH bs : Int) then Rval (Number (w2n (EL (Num i) bs) : Int), s) else Error
    | .CopyWord fresh, [.Block _ ws, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs dst with
      | some (.ValueArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ValueArray ds) })
        | none => Error
      | _ => Error
    | .CopyWord fresh,
        [.RefPtr _ src, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs src, FLOOKUP s.refs dst with
      | some (.ValueArray ws), some (.ValueArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ValueArray ds) })
        | none => Error
      | _, _ => Error
    | .CopyWord fresh, [.Block _ ws, .Number srcoff, .Number len] =>
      if fresh then
        match copy_array (ws, srcoff) len none with
        | some ds => Rval (Block 0 ds, s)
        | none => Error
      else Error
    | .CopyWord fresh, [.RefPtr _ src, .Number srcoff, .Number len] =>
      if fresh then
        match FLOOKUP s.refs src with
        | some (.ValueArray ws) =>
          match copy_array (ws, srcoff) len none with
          | some ds => Rval (Block 0 ds, s)
          | none => Error
        | _ => Error
      else Error
    | .CopyByte fresh, [.ByteVector ws, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs dst with
      | some (.ByteArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ByteArray ds) })
        | none => Error
      | _ => Error
    | .CopyByte fresh,
        [.RefPtr _ src, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs src, FLOOKUP s.refs dst with
      | some (.ByteArray ws), some (.ByteArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ByteArray ds) })
        | none => Error
      | _, _ => Error
    | .CopyByte fresh, [.ByteVector ws, .Number srcoff, .Number len] =>
      if fresh then
        match copy_array (ws, srcoff) len none with
        | some ds => Rval (ByteVector ds, s)
        | none => Error
      else Error
    | .CopyByte fresh, [.RefPtr _ src, .Number srcoff, .Number len] =>
      if fresh then
        match FLOOKUP s.refs src with
        | some (.ByteArray ws) =>
          match copy_array (ws, srcoff) len none with
          | some ds => Rval (ByteVector ds, s)
          | none => Error
        | _ => Error
      else Error
    | .XorByte, [.RefPtr _ dst, .ByteVector ws] =>
      match FLOOKUP s.refs dst with
      | some (.ByteArray ds) =>
        match xor_bytes ws ds with
        | some ds1 => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ByteArray ds1) })
        | none => Error
      | _ => Error
    | .StringCmp b cmp, [.ByteVector b1, .ByteVector b2] =>
      let s1 := mlstring.implode (MAP (CHR ∘ w2n) b1)
      let s2 := mlstring.implode (MAP (CHR ∘ w2n) b2)
      Rval (Boolv (semanticPrimitives.str_cmp b cmp s1 s2), s)
    | .Ref, xs =>
      let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
      Rval (RefPtr True ptr, { s with refs := FUPDATE s.refs (ptr, ValueArray xs) })
    | .Update, [.RefPtr _ ptr, .Number i, x] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) =>
        if 0 ≤ i ∧ i < (LENGTH xs : Int) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ValueArray (LUPDATE x (Num i) xs)) })
        else Error
      | _ => Error
    | .BoundsCheckByte loose, [.ByteVector bs, .Number i] =>
      Rval (Boolv (0 ≤ i ∧ (if loose then i ≤ (LENGTH bs : Int) else i < (LENGTH bs : Int))), s)
    | .BoundsCheckByte loose, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) =>
        Rval (Boolv (0 ≤ i ∧ (if loose then i ≤ (LENGTH ws : Int) else i < (LENGTH ws : Int))), s)
      | _ => Error
    | .BoundsCheckBit, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) => Rval (Boolv (0 ≤ i ∧ i < 8 * (LENGTH ws : Int)), s)
      | _ => Error
    | .BoundsCheckArray, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray ws) => Rval (Boolv (0 ≤ i ∧ i < (LENGTH ws : Int)), s)
      | _ => Error
    | .ConfigGC, [.Number _, .Number _] => Rval (Unit, s)
    | _, _ => Error
  | .IntOp (.Smallnum smallop) =>
    match vs with
    | [.Number i, .Number j, witness] =>
      match smallnum_witness_length s.refs witness with
      | none => Error
      | some len =>
        match backendProps.bounded_smallnum_app (some len) smallop i j with
        | none => Error
        | some (.inl n) => Rval (Number n, s)
        | some (.inr b) => Rval (Boolv b, s)
    | vs =>
      match do_int_app (.Smallnum smallop) vs with
      | some res => Rval (res, s)
      | none => Error
  | .IntOp iop =>
    match do_int_app iop vs with
    | some res => Rval (res, s)
    | none => Error
  | .WordOp wop =>
    match do_word_app wop vs with
    | some res => Rval (res, s)
    | none => Error
  | .FFI n =>
    match vs with
    | [.ByteVector conf, .RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray ws) =>
        match call_FFI s.ffi (ExtCall n) conf ws with
        | .FFI_return ffi' ws' =>
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray ws'), ffi := ffi' })
        | .FFI_final oc => Rerr (Rabort (Rffi_error oc))
      | _ => Error
    | _ => Error
  | .ThunkOp th_op =>
    match th_op, vs with
    | .AllocThunk m, [x] =>
      if bad_thunk_update m x s.refs then Error else
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr False ptr, { s with refs := FUPDATE s.refs (ptr, .Thunk m x) })
    | .UpdateThunk m, [.RefPtr b ptr, x] =>
      if b then Error else
      if bad_thunk_update m x s.refs then Error else
        match FLOOKUP s.refs ptr with
        | some (.Thunk .NotEvaluated _) =>
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, .Thunk m x) })
        | _ => Error
    | _, _ => Error
  | _ => Error

/- HOL4: dec_clock n ^s = s with clock := s.clock - n -/
def dec_clock (n : Nat) (s : state κ φ) : state κ φ := { s with clock := s.clock - n }

/- HOL4: (r:('c,'ffi) closSem$state).clock <= (dec_clock n s).clock ==> r.clock <= s.clock -/
theorem LESS_EQ_dec_clock {κ' φ' : Type} {r : state κ φ} {n : Nat} {s : state κ' φ'} :
    r.clock ≤ (dec_clock n s).clock → r.clock ≤ s.clock := by
  exact fun h => Nat.le_trans h (Nat.sub_le _ _)

/- HOL4: find_code p args code =
    case FLOOKUP code p of
    | NONE => NONE
    | SOME (arity,exp,md) => if LENGTH args = arity then SOME (args,exp)
                                                 else NONE -/
def find_code {α β γ δ : Type} (p : α) (args : List β) (code : fmap α (Nat × γ × δ)) :
    Option (List β × γ) :=
  match FLOOKUP code p with
  | none => none
  | some (arity, e, _) => if LENGTH args = arity then some (args, e) else none

/- HOL4: fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock) -/
def fix_clock {κ' φ' α : Type} (s : state κ φ) (x : α × state κ' φ') : α × state κ' φ' :=
  (x.1, { x.2 with clock := min s.clock x.2.clock })

/- HOL4: fix_clock s x = (res,s1) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {κ' φ' α : Type} {s : state κ φ} {x : α × state κ' φ'} {res : α}
    {s1 : state κ' φ'} : fix_clock s x = (res, s1) → s1.clock ≤ s.clock := by
  intro h
  have he := congrArg (fun p => p.2.clock) h
  simp only [fix_clock] at he
  omega

/- HOL4: (check_loc (max_app:num) NONE loc num_params num_args so_far ⇔
    num_args ≤ max_app) /\
  (check_loc max_app (SOME p) loc num_params num_args so_far ⇔
    num_params = num_args ∧ so_far = (0:num) ∧ SOME p = loc) -/
def check_loc {α : Type} (max_app : Nat) (p : Option α) (loc : Option α)
    (num_params num_args so_far : Nat) : Prop :=
  match p with
  | none => num_args ≤ max_app
  | some p => num_params = num_args ∧ so_far = 0 ∧ some p = loc

/- HOL4: app_kind =
    | Partial_app closSem$v
    | Full_app closLang$exp (closSem$v list) (closSem$v list) -/
inductive app_kind where
  | Partial_app : v → app_kind
  | Full_app : exp → List v → List v → app_kind
  deriving Inhabited
export app_kind (Partial_app Full_app)

/- HOL4: (∀a0 f f0. app_kind_CASE (Partial_app a0) f f0 = f a0) ∧
  ∀a0 a1 a2 f f0. app_kind_CASE (Full_app a0 a1 a2) f f0 = f0 a0 a1 a2 -/
def app_kind_CASE {α : Type} (x : app_kind) (f : v → α) (f0 : exp → List v → List v → α) : α :=
  match x with
  | .Partial_app a => f a
  | .Full_app a b c => f0 a b c

/- HOL4: (∀a0. app_kind_size (Partial_app a0) = 1 + v_size a0) ∧
  ∀a0 a1 a2. app_kind_size (Full_app a0 a1 a2) = 1 + (exp_size a0 + (list_size v_size a1 + list_size v_size a2)) -/
def app_kind_size : app_kind → Nat
  | .Partial_app a0 => 1 + v_size a0
  | .Full_app a0 a1 a2 => 1 + (exp_size a0 + (list_size v_size a1 + list_size v_size a2))

/- HOL4: dest_closure max_app loc_opt f args =
    case f of
    | Closure loc arg_env clo_env num_args exp =>
        if check_loc max_app loc_opt loc num_args (LENGTH args) (LENGTH arg_env) ∧ LENGTH arg_env < num_args then
          if ¬(LENGTH args + LENGTH arg_env < num_args) then
            SOME (Full_app exp
                           (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args))++
                            arg_env++clo_env)
                           (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
          else
            SOME (Partial_app (Closure loc (args++arg_env) clo_env num_args exp))
        else
          NONE
    | Recclosure loc arg_env clo_env fns i =>
        let (num_args,exp) = EL i fns in
          if LENGTH fns <= i \/
             ~check_loc max_app
                        loc_opt
                        (OPTION_MAP ((+) (2*i)) loc) num_args
                        (LENGTH args)
                        (LENGTH arg_env) ∨
             ¬(LENGTH arg_env < num_args)
          then NONE
          else
            let rs = GENLIST (Recclosure loc [] clo_env fns) (LENGTH fns) in
              if ¬(LENGTH args + LENGTH arg_env < num_args) then
                SOME (Full_app exp
                               (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args))++
                                arg_env++rs++clo_env)
                               (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
              else
                SOME (Partial_app (Recclosure loc (args++arg_env) clo_env fns i))
    | _ => NONE -/
def dest_closure (max_app : Nat) (loc_opt : Option Nat) (f : v) (args : List v) : Option app_kind :=
  match f with
  | .Closure loc arg_env clo_env num_args e =>
      if check_loc max_app loc_opt loc num_args (LENGTH args) (LENGTH arg_env) ∧
          LENGTH arg_env < num_args then
        if ¬ (LENGTH args + LENGTH arg_env < num_args) then
          some (Full_app e
            (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args)) ++ arg_env ++ clo_env)
            (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
        else some (Partial_app (Closure loc (args ++ arg_env) clo_env num_args e))
      else none
  | .Recclosure loc arg_env clo_env fns i =>
      let num_args := (EL i fns).1
      let e := (EL i fns).2
      if LENGTH fns ≤ i ∨
          ¬ check_loc max_app loc_opt (OPTION_MAP (fun n => 2 * i + n) loc) num_args (LENGTH args)
            (LENGTH arg_env) ∨
          ¬ (LENGTH arg_env < num_args) then none
      else
        let rs := GENLIST (Recclosure loc [] clo_env fns) (LENGTH fns)
        if ¬ (LENGTH args + LENGTH arg_env < num_args) then
          some (Full_app e
            (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args)) ++ arg_env ++ rs ++ clo_env)
            (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
        else some (Partial_app (Recclosure loc (args ++ arg_env) clo_env fns i))
  | _ => none

/- HOL4: ∀max_app loc_opt f args exp args1 args2 so_far.
    dest_closure max_app loc_opt f args = SOME (Full_app exp args1 args2)
    ⇒
    LENGTH args2 < LENGTH args -/
theorem dest_closure_length {α : Type} : ∀ (max_app : Nat) (loc_opt : Option Nat) (f : v) (args : List v)
    (exp : closLang.exp) (args1 args2 : List v) (so_far : α),
    dest_closure max_app loc_opt f args = some (Full_app exp args1 args2) →
    LENGTH args2 < LENGTH args := by
  intro m l f args e a b _ h
  cases f <;> simp only [dest_closure] at h <;> try (simp at h; done)
  all_goals
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at h
    rw [← h.2.2]
    simp only [LENGTH, REVERSE, DROP, List.length_reverse, List.length_drop, not_or] at *
    omega

/- HOL4: clos_env restrict names env =
    if restrict then lookup_vars names env else SOME env -/
def clos_env {α : Type} [Nonempty α] (restrict : Prop) (names : List Nat) (env : List α) :
    Option (List α) :=
  if restrict then lookup_vars names env else some env

/- HOL4: build_recc restrict loc env names fns =
    case clos_env restrict names env of
    | SOME env1 => SOME (GENLIST (Recclosure loc [] env1 fns) (LENGTH fns))
    | NONE => NONE -/
def build_recc (restrict : Prop) (loc : Option Nat) (env : List v) (names : List Nat)
    (fns : List (Nat × exp)) : Option (List v) :=
  match clos_env restrict names env with
  | some env1 => some (GENLIST (Recclosure loc [] env1 fns) (LENGTH fns))
  | none => none

/- HOL4: (const_part_CASE x f f0 f1 f2 = v ⇔
   (∃n l. x = Con n l ∧ f n l = v) ∨ (∃i. x = Int i ∧ f0 i = v) ∨ (∃m. x = Str m ∧ f1 m = v) ∨ ∃c. x = W64 c ∧ f2 c = v) ∧
  (op_CASE x f f0 f1 f2 f3 f4 f5 v f6 = v' ⇔
   (∃n. x = Label n ∧ f n = v') ∨ (∃m. x = FFI m ∧ f0 m = v') ∨ (∃i. x = IntOp i ∧ f1 i = v') ∨
   (∃w. x = WordOp w ∧ f2 w = v') ∨ (∃b. x = BlockOp b ∧ f3 b = v') ∨ (∃g. x = GlobOp g ∧ f4 g = v') ∨
   (∃m. x = MemOp m ∧ f5 m = v') ∨ x = Install ∧ v = v' ∨ ∃t. x = ThunkOp t ∧ f6 t = v') ∧
  (int_op_CASE x f v v0 v1 v2 v3 v4 v5 v6 v7 f0 f1 = v' ⇔
   (∃i. x = Const i ∧ f i = v') ∨ x = Add ∧ v = v' ∨ x = Sub ∧ v0 = v' ∨ x = Mult ∧ v1 = v' ∨ x = Div ∧ v2 = v' ∨
   x = Mod ∧ v3 = v' ∨ x = Less ∧ v4 = v' ∨ x = LessEq ∧ v5 = v' ∨ x = Greater ∧ v6 = v' ∨ x = GreaterEq ∧ v7 = v' ∨
   (∃b. x = IsSmallnum b ∧ f0 b = v') ∨ ∃s. x = Smallnum s ∧ f1 s = v') ∧
  (word_op_CASE x f f0 f1 f2 v v0 f3 f4 f5 f6 f7 = v' ⇔
   (∃w o'. x = WordOpw w o' ∧ f w o' = v') ∨ (∃w s n. x = WordShift w s n ∧ f0 w s n = v') ∨
   (∃w s. x = WordShiftVar w s ∧ f1 w s = v') ∨ (∃w t. x = WordTest w t ∧ f2 w t = v') ∨ x = WordFromInt ∧ v = v' ∨
   x = WordToInt ∧ v0 = v' ∨ (∃b. x = WordFromWord b ∧ f3 b = v') ∨ (∃f'. x = FP_cmp f' ∧ f4 f' = v') ∨
   (∃f'. x = FP_uop f' ∧ f5 f' = v') ∨ (∃f'. x = FP_bop f' ∧ f6 f' = v') ∨ ∃f'. x = FP_top f' ∧ f7 f' = v') ∧
  (block_op_CASE x f f0 f1 f2 f3 v f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9 = v' ⇔
   (∃n. x = Cons n ∧ f n = v') ∨ (∃n. x = ElemAt n ∧ f0 n = v') ∨ (∃n n0. x = TagLenEq n n0 ∧ f1 n n0 = v') ∨
   (∃n. x = LenEq n ∧ f2 n = v') ∨ (∃n. x = TagEq n ∧ f3 n = v') ∨ x = LengthBlock ∧ v = v' ∨
   (∃t. x = BoolTest t ∧ f4 t = v') ∨ x = BoolNot ∧ v0 = v' ∨ x = BoundsCheckBlock ∧ v1 = v' ∨
   (∃n. x = ConsExtend n ∧ f5 n = v') ∨ (∃n. x = FromList n ∧ f6 n = v') ∨ x = ListAppend ∧ v2 = v' ∨
   (∃c. x = Constant c ∧ f7 c = v') ∨ x = Equal ∧ v3 = v' ∨ x = PolyCompare ∧ v4 = v' ∨ x = PtrEqual ∧ v5 = v' ∨
   (∃c. x = EqualConst c ∧ f8 c = v') ∨ ∃l. x = Build l ∧ f9 l = v') ∧
  (glob_op_CASE x f f0 v v0 v1 = v' ⇔
   (∃n. x = Global n ∧ f n = v') ∨ (∃n. x = SetGlobal n ∧ f0 n = v') ∨ x = AllocGlobal ∧ v = v' ∨
   x = GlobalsPtr ∧ v0 = v' ∨ x = SetGlobalsPtr ∧ v1 = v') ∧
  (mem_op_CASE x v v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5 v17 v18 v19 = v' ⇔
   x = Ref ∧ v = v' ∨ x = Update ∧ v0 = v' ∨ x = El ∧ v1 = v' ∨ x = Length ∧ v2 = v' ∨ x = LengthByte ∧ v3 = v' ∨
   (∃b. x = RefByte b ∧ f b = v') ∨ x = RefArray ∧ v4 = v' ∨ (∃b. x = ScanByte b ∧ f0 b = v') ∨
   x = DerefByte ∧ v5 = v' ∨ x = UpdateByte ∧ v6 = v' ∨ x = DerefBit ∧ v7 = v' ∨ x = UpdateBit ∧ v8 = v' ∨
   x = ConcatByteVec ∧ v9 = v' ∨ (∃b. x = CopyWord b ∧ f1 b = v') ∨ (∃b. x = CopyByte b ∧ f2 b = v') ∨
   x = FromListByte ∧ v10 = v' ∨ x = ToListByte ∧ v11 = v' ∨ x = LengthByteVec ∧ v12 = v' ∨
   x = DerefByteVec ∧ v13 = v' ∨ (∃b o'. x = StringCmp b o' ∧ f3 b o' = v') ∨ x = XorByte ∧ v14 = v' ∨
   x = BoundsCheckArray ∧ v15 = v' ∨ x = BoundsCheckBit ∧ v16 = v' ∨ (∃b. x = BoundsCheckByte b ∧ f4 b = v') ∨
   (∃n n0. x = MutCons n n0 ∧ f5 n n0 = v') ∨ x = UpdateCons ∧ v17 = v' ∨ x = FinaliseCons ∧ v18 = v' ∨
   x = ConfigGC ∧ v19 = v') ∧
  (thunk_op_CASE x f f0 v = v' ⇔
   (∃t. x = AllocThunk t ∧ f t = v') ∨ (∃t. x = UpdateThunk t ∧ f0 t = v') ∨ x = ForceThunk ∧ v = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (v_CASE x f f0 f1 f2 f3 f4 f5 = v ⇔
   (∃i. x = Number i ∧ f i = v) ∨ (∃c. x = Word64 c ∧ f0 c = v) ∨ (∃n l. x = Block n l ∧ f1 n l = v) ∨
   (∃l. x = ByteVector l ∧ f2 l = v) ∨ (∃b n. x = RefPtr b n ∧ f3 b n = v) ∨
   (∃o' l l0 n e. x = Closure o' l l0 n e ∧ f4 o' l l0 n e = v) ∨
   ∃o' l l0 l1 n. x = Recclosure o' l l0 l1 n ∧ f5 o' l l0 l1 n = v) ∧
  (ref_CASE x f f0 f1 = v ⇔
   (∃l. x = ValueArray l ∧ f l = v) ∨ (∃l. x = ByteArray l ∧ f0 l = v) ∨ ∃t a. x = Thunk t a ∧ f1 t a = v) ∧
  (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
  (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  (app_kind_CASE x f f0 = v ⇔ (∃v'. x = Partial_app v' ∧ f v' = v) ∨ ∃e l l0. x = Full_app e l l0 ∧ f0 e l l0 = v) ∧
  ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) -/
theorem case_eq_thms {α β γ : Type} :
    (∀ (x : const_part) (f : Nat → List Nat → α) (f0 : _root_.Int → α) (f1 : mlstring.mlstring → α)
        (f2 : word64 → α) (r : α),
      const_part_CASE x f f0 f1 f2 = r ↔
        (∃ n l, x = .Con n l ∧ f n l = r) ∨ (∃ i, x = .Int i ∧ f0 i = r) ∨
        (∃ m, x = .Str m ∧ f1 m = r) ∨ ∃ c, x = .W64 c ∧ f2 c = r) ∧
    (∀ (x : op) (f : Nat → α) (f0 : mlstring.mlstring → α) (f1 : int_op → α) (f2 : word_op → α)
        (f3 : block_op → α) (f4 : glob_op → α) (f5 : mem_op → α) (w : α) (f6 : ast.thunk_op → α) (r : α),
      op_CASE x f f0 f1 f2 f3 f4 f5 w f6 = r ↔
        (∃ n, x = .Label n ∧ f n = r) ∨ (∃ m, x = .FFI m ∧ f0 m = r) ∨ (∃ i, x = .IntOp i ∧ f1 i = r) ∨
        (∃ w, x = .WordOp w ∧ f2 w = r) ∨ (∃ b, x = .BlockOp b ∧ f3 b = r) ∨
        (∃ g, x = .GlobOp g ∧ f4 g = r) ∨ (∃ m, x = .MemOp m ∧ f5 m = r) ∨ x = .Install ∧ w = r ∨
        ∃ t, x = .ThunkOp t ∧ f6 t = r) ∧
    (∀ (x : int_op) (f : _root_.Int → α) (w v0 v1 v2 v3 v4 v5 v6 v7 : α) (f0 : Prop → α)
        (f1 : smallnum_op → α) (r : α),
      int_op_CASE x f w v0 v1 v2 v3 v4 v5 v6 v7 f0 f1 = r ↔
        (∃ i, x = .Const i ∧ f i = r) ∨ x = .Add ∧ w = r ∨ x = .Sub ∧ v0 = r ∨ x = .Mult ∧ v1 = r ∨
        x = .Div ∧ v2 = r ∨ x = .Mod ∧ v3 = r ∨ x = .Less ∧ v4 = r ∨ x = .LessEq ∧ v5 = r ∨
        x = .Greater ∧ v6 = r ∨ x = .GreaterEq ∧ v7 = r ∨ (∃ b, x = .IsSmallnum b ∧ f0 b = r) ∨
        ∃ s, x = .Smallnum s ∧ f1 s = r) ∧
    (∀ (x : word_op) (f : ast.word_size → opw → α) (f0 : ast.word_size → ast.shift → Nat → α)
        (f1 : ast.word_size → ast.shift → α) (f2 : ast.word_size → ast.test → α) (w v0 : α) (f3 : Prop → α)
        (f4 : fp_cmp_t → α) (f5 : fp_uop → α) (f6 : fp_bop → α) (f7 : fp_top → α) (r : α),
      word_op_CASE x f f0 f1 f2 w v0 f3 f4 f5 f6 f7 = r ↔
        (∃ w o', x = .WordOpw w o' ∧ f w o' = r) ∨ (∃ w s n, x = .WordShift w s n ∧ f0 w s n = r) ∨
        (∃ w s, x = .WordShiftVar w s ∧ f1 w s = r) ∨ (∃ w t, x = .WordTest w t ∧ f2 w t = r) ∨
        x = .WordFromInt ∧ w = r ∨ x = .WordToInt ∧ v0 = r ∨ (∃ b, x = .WordFromWord b ∧ f3 b = r) ∨
        (∃ f', x = .FP_cmp f' ∧ f4 f' = r) ∨ (∃ f', x = .FP_uop f' ∧ f5 f' = r) ∨
        (∃ f', x = .FP_bop f' ∧ f6 f' = r) ∨ ∃ f', x = .FP_top f' ∧ f7 f' = r) ∧
    (∀ (x : block_op) (f f0 : Nat → α) (f1 : Nat → Nat → α) (f2 f3 : Nat → α) (w : α) (f4 : ast.test → α)
        (v0 v1 : α) (f5 f6 : Nat → α) (v2 : α) (f7 : const → α) (v3 v4 v5 : α) (f8 : const_part → α)
        (f9 : List const_part → α) (r : α),
      block_op_CASE x f f0 f1 f2 f3 w f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9 = r ↔
        (∃ n, x = .Cons n ∧ f n = r) ∨ (∃ n, x = .ElemAt n ∧ f0 n = r) ∨
        (∃ n n0, x = .TagLenEq n n0 ∧ f1 n n0 = r) ∨ (∃ n, x = .LenEq n ∧ f2 n = r) ∨
        (∃ n, x = .TagEq n ∧ f3 n = r) ∨ x = .LengthBlock ∧ w = r ∨ (∃ t, x = .BoolTest t ∧ f4 t = r) ∨
        x = .BoolNot ∧ v0 = r ∨ x = .BoundsCheckBlock ∧ v1 = r ∨ (∃ n, x = .ConsExtend n ∧ f5 n = r) ∨
        (∃ n, x = .FromList n ∧ f6 n = r) ∨ x = .ListAppend ∧ v2 = r ∨ (∃ c, x = .Constant c ∧ f7 c = r) ∨
        x = .Equal ∧ v3 = r ∨ x = .PolyCompare ∧ v4 = r ∨ x = .PtrEqual ∧ v5 = r ∨
        (∃ c, x = .EqualConst c ∧ f8 c = r) ∨ ∃ l, x = .Build l ∧ f9 l = r) ∧
    (∀ (x : glob_op) (f f0 : Nat → α) (w v0 v1 r : α),
      glob_op_CASE x f f0 w v0 v1 = r ↔
        (∃ n, x = .Global n ∧ f n = r) ∨ (∃ n, x = .SetGlobal n ∧ f0 n = r) ∨ x = .AllocGlobal ∧ w = r ∨
        x = .GlobalsPtr ∧ v0 = r ∨ x = .SetGlobalsPtr ∧ v1 = r) ∧
    (∀ (x : mem_op) (w v0 v1 v2 v3 : α) (f : Prop → α) (v4 : α) (f0 : Prop → α) (v5 v6 v7 v8 v9 : α)
        (f1 f2 : Prop → α) (v10 v11 v12 v13 : α) (f3 : Prop → ast.opb → α) (v14 v15 v16 : α) (f4 : Prop → α)
        (f5 : Nat → Nat → α) (v17 v18 v19 r : α),
      mem_op_CASE x w v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5
          v17 v18 v19 = r ↔
        x = .Ref ∧ w = r ∨ x = .Update ∧ v0 = r ∨ x = .El ∧ v1 = r ∨ x = .Length ∧ v2 = r ∨
        x = .LengthByte ∧ v3 = r ∨ (∃ b, x = .RefByte b ∧ f b = r) ∨ x = .RefArray ∧ v4 = r ∨
        (∃ b, x = .ScanByte b ∧ f0 b = r) ∨ x = .DerefByte ∧ v5 = r ∨ x = .UpdateByte ∧ v6 = r ∨
        x = .DerefBit ∧ v7 = r ∨ x = .UpdateBit ∧ v8 = r ∨ x = .ConcatByteVec ∧ v9 = r ∨
        (∃ b, x = .CopyWord b ∧ f1 b = r) ∨ (∃ b, x = .CopyByte b ∧ f2 b = r) ∨
        x = .FromListByte ∧ v10 = r ∨ x = .ToListByte ∧ v11 = r ∨ x = .LengthByteVec ∧ v12 = r ∨
        x = .DerefByteVec ∧ v13 = r ∨ (∃ b o', x = .StringCmp b o' ∧ f3 b o' = r) ∨
        x = .XorByte ∧ v14 = r ∨ x = .BoundsCheckArray ∧ v15 = r ∨ x = .BoundsCheckBit ∧ v16 = r ∨
        (∃ b, x = .BoundsCheckByte b ∧ f4 b = r) ∨ (∃ n n0, x = .MutCons n n0 ∧ f5 n n0 = r) ∨
        x = .UpdateCons ∧ v17 = r ∨ x = .FinaliseCons ∧ v18 = r ∨ x = .ConfigGC ∧ v19 = r) ∧
    (∀ (x : ast.thunk_op) (f f0 : thunk_mode → α) (w r : α),
      ast.thunk_op_CASE x f f0 w = r ↔
        (∃ t, x = .AllocThunk t ∧ f t = r) ∨ (∃ t, x = .UpdateThunk t ∧ f0 t = r) ∨
        x = .ForceThunk ∧ w = r) ∧
    (∀ (x : List α) (w : β) (f : α → List α → β) (r : β),
      list_CASE x w f = r ↔ x = [] ∧ w = r ∨ ∃ a l, x = a :: l ∧ f a l = r) ∧
    (∀ (x : Option α) (w : β) (f : α → β) (r : β),
      option_CASE x w f = r ↔ x = none ∧ w = r ∨ ∃ a, x = some a ∧ f a = r) ∧
    (∀ (x : v) (f : _root_.Int → α) (f0 : word64 → α) (f1 : Nat → List v → α) (f2 : List word8 → α)
        (f3 : Prop → Nat → α) (f4 : Option Nat → List v → List v → Nat → exp → α)
        (f5 : Option Nat → List v → List v → List (Nat × exp) → Nat → α) (r : α),
      v_CASE x f f0 f1 f2 f3 f4 f5 = r ↔
        (∃ i, x = .Number i ∧ f i = r) ∨ (∃ c, x = .Word64 c ∧ f0 c = r) ∨
        (∃ n l, x = .Block n l ∧ f1 n l = r) ∨ (∃ l, x = .ByteVector l ∧ f2 l = r) ∨
        (∃ b n, x = .RefPtr b n ∧ f3 b n = r) ∨
        (∃ o' l l0 n e, x = .Closure o' l l0 n e ∧ f4 o' l l0 n e = r) ∨
        ∃ o' l l0 l1 n, x = .Recclosure o' l l0 l1 n ∧ f5 o' l l0 l1 n = r) ∧
    (∀ (x : ref α) (f : List α → β) (f0 : List word8 → β) (f1 : thunk_mode → α → β) (r : β),
      ref_CASE x f f0 f1 = r ↔
        (∃ l, x = .ValueArray l ∧ f l = r) ∨ (∃ l, x = .ByteArray l ∧ f0 l = r) ∨
        ∃ t a, x = .Thunk t a ∧ f1 t a = r) ∧
    (∀ (x : result α β) (f : α → γ) (f0 : error_result β → γ) (r : γ),
      semanticPrimitives.result_CASE x f f0 = r ↔
        (∃ a, x = Rval a ∧ f a = r) ∨ ∃ e, x = Rerr e ∧ f0 e = r) ∧
    (∀ (x : error_result α) (f : α → β) (f0 : abort → β) (r : β),
      semanticPrimitives.error_result_CASE x f f0 = r ↔
        (∃ a, x = Rraise a ∧ f a = r) ∨ ∃ a, x = Rabort a ∧ f0 a = r) ∧
    (∀ (x : cmp_result) (f : _root_.Int → α) (w r : α),
      semanticPrimitives.cmp_result_CASE x f w = r ↔
        (∃ i, x = Cmp_val i ∧ f i = r) ∨ x = Cmp_type_error ∧ w = r) ∧
    (∀ (x : app_kind) (f : v → α) (f0 : exp → List v → List v → α) (r : α),
      app_kind_CASE x f f0 = r ↔
        (∃ v', x = Partial_app v' ∧ f v' = r) ∨ ∃ e l l0, x = Full_app e l l0 ∧ f0 e l l0 = r) ∧
    (∀ (x : ast.word_size) (v0 v1 r : α),
      ast.word_size_CASE x v0 v1 = r ↔ x = .W8 ∧ v0 = r ∨ x = .W64 ∧ v1 = r) := by
  repeat' apply And.intro
  · intro x; cases x <;> simp [const_part_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [int_op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [word_op_CASE, and_assoc, -eq_iff_iff]
    rename_i a
    intros
    constructor
    · exact fun h => ⟨a,h⟩
    · rintro ⟨b,h⟩
      cases a; cases b; exact h
  · intro x; cases x <;> simp [block_op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [glob_op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [mem_op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [ast.thunk_op_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [list_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [option_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [v_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [ref_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [semanticPrimitives.result_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [semanticPrimitives.error_result_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [semanticPrimitives.cmp_result_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [app_kind_CASE, and_assoc, -eq_iff_iff]
  · intro x; cases x <;> simp [ast.word_size_CASE, and_assoc, -eq_iff_iff]

/- HOL4: do_install vs s = (Rval e,s') ⇒ 0 < s.clock ∧ s'.clock = s.clock-1 -/
theorem do_install_clock {vs : List v} {s s' : state κ φ} {e : List exp} :
    do_install vs s = (Rval e, s') → 0 < s.clock ∧ s'.clock = s.clock - 1 := by
  intro h
  unfold do_install at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  dsimp only at h
  repeat' split at h
  all_goals simp at h
  all_goals obtain ⟨_,rfl⟩ := h; dsimp; omega

/- HOL4: do_install vs s = (res,s') ⇒ s'.clock <= s.clock -/
theorem do_install_clock_less_eq {vs : List v} {s s' : state κ φ} {res : result (List exp) v} :
    do_install vs s = (res, s') → s'.clock ≤ s.clock := by
  intro h
  unfold do_install at h
  dsimp only at h
  repeat' split at h
  all_goals
    have he := congrArg (fun p => p.2.clock) h
    dsimp only at he
    omega

/- HOL4: AppUnit x = closLang$App None NONE x [Op None (BlockOp (Cons 0)) []] -/
def AppUnit (x : exp) : exp :=
  closLang.App .None none x [closLang.Op .None (BlockOp (block_op.Cons 0)) []]

/- HOL4: exp_alt_size (Var a0 a1) = 1 + (tra_size a0 + a1) ∧
  exp_alt_size (If a0 a1 a2 a3) =
  1 + (tra_size a0 + (exp_alt_size a1 + (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Let a0 a1 a2) =
  1 + (tra_size a0 + (exp3_alt_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (Raise a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp_alt_size (Handle a0 a1 a2) =
  1 + (tra_size a0 + (exp_alt_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (Tick a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp_alt_size (Call a0 a1 a2 a3) =
  1 + (tra_size a0 + (a1 + (a2 + exp3_alt_size a3))) ∧
  exp_alt_size (App a0 a1 a2 a3) =
  1 +
  (tra_size a0 + (option_size (λx. x) a1 + (exp_alt_size a2 + exp3_alt_size a3))) ∧
  exp_alt_size (Fn a0 a1 a2 a3 a4) =
  1 +
  (mlstring_size a0 +
   (option_size (λx. x) a1 +
    (option_size (list_size (λx. x)) a2 + (a3 + exp_alt_size a4)))) ∧
  exp_alt_size (Letrec a0 a1 a2 a3 a4) =
  1 +
  (list_size mlstring_size a0 +
   (option_size (λx. x) a1 +
    (option_size (list_size (λx. x)) a2 + (exp1_alt_size a3 + exp_alt_size a4)))) ∧
  exp_alt_size (Op a0 a1 a2) = 1 + (tra_size a0 + (op_size a1 + exp3_alt_size a2))
    + (if a1 = ThunkOp ForceThunk then 100 else 0) ∧
  exp1_alt_size [] = 0 ∧
  exp1_alt_size (a0::a1) = 1 + (exp2_alt_size a0 + exp1_alt_size a1) ∧
  exp2_alt_size (a0,a1) = 1 + (a0 + exp_alt_size a1) ∧ exp3_alt_size [] = 0 ∧
  exp3_alt_size (a0::a1) = 1 + (exp_alt_size a0 + exp3_alt_size a1) -/
mutual
def exp_alt_size : exp → Nat
  | .Var a0 a1 => 1 + (tra_size a0 + a1)
  | .If a0 a1 a2 a3 => 1 + (tra_size a0 + (exp_alt_size a1 + (exp_alt_size a2 + exp_alt_size a3)))
  | .Let a0 a1 a2 => 1 + (tra_size a0 + (exp3_alt_size a1 + exp_alt_size a2))
  | .Raise a0 a1 => 1 + (tra_size a0 + exp_alt_size a1)
  | .Handle a0 a1 a2 => 1 + (tra_size a0 + (exp_alt_size a1 + exp_alt_size a2))
  | .Tick a0 a1 => 1 + (tra_size a0 + exp_alt_size a1)
  | .Call a0 a1 a2 a3 => 1 + (tra_size a0 + (a1 + (a2 + exp3_alt_size a3)))
  | .App a0 a1 a2 a3 =>
      1 + (tra_size a0 + (option_size (fun x => x) a1 + (exp_alt_size a2 + exp3_alt_size a3)))
  | .Fn a0 a1 a2 a3 a4 =>
      1 + (mlstring.mlstring_size a0 + (option_size (fun x => x) a1 +
        (option_size (list_size (fun x => x)) a2 + (a3 + exp_alt_size a4))))
  | .Letrec a0 a1 a2 a3 a4 =>
      1 + (list_size mlstring.mlstring_size a0 + (option_size (fun x => x) a1 +
        (option_size (list_size (fun x => x)) a2 + (exp1_alt_size a3 + exp_alt_size a4))))
  | .Op a0 a1 a2 => 1 + (tra_size a0 + (op_size a1 + exp3_alt_size a2)) +
      (if a1 = ThunkOp ast.ForceThunk then 100 else 0)

def exp1_alt_size : List (Nat × exp) → Nat
  | [] => 0
  | a0 :: a1 => 1 + (exp2_alt_size a0 + exp1_alt_size a1)

def exp2_alt_size : Nat × exp → Nat
  | (a0, a1) => 1 + (a0 + exp_alt_size a1)

def exp3_alt_size : List exp → Nat
  | [] => 0
  | a0 :: a1 => 1 + (exp_alt_size a0 + exp3_alt_size a1)
end

/- HOL4: exp3_alt_size xs = list_size exp_alt_size xs -/
theorem exp3_alt_size_thm {xs : List exp} : exp3_alt_size xs = list_size exp_alt_size xs := by
  induction xs <;> simp_all [exp3_alt_size, list_size, Nat.add_assoc]

namespace Aux

theorem clock_bound {α : Type} {s s' : state κ φ} {x : α × state κ φ} {r : α}
    (h : fix_clock s x = (r, s')) : s'.clock ≤ s.clock := by
  have he := congrArg (fun p => p.2.clock) h
  simp only [fix_clock] at he
  omega

theorem install_clock {vs : List v} {s s' : state κ φ} {e : List exp}
    (h : do_install vs s = (Rval e, s')) : 0 < s.clock ∧ s'.clock = s.clock - 1 := by
  unfold do_install at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  dsimp only at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h
  · simp at h
  · rename_i hc
    have he := congrArg (fun p => p.2.clock) h
    dsimp only at he
    omega

theorem closure_length {max_app : Nat} {loc_opt : Option Nat} {f : v} {args : List v} {e : exp}
    {args1 args2 : List v} (h : dest_closure max_app loc_opt f args = some (Full_app e args1 args2)) :
    LENGTH args2 < LENGTH args := by
  unfold dest_closure at h
  split at h
  · split at h
    · rename_i hc
      split at h
      · rename_i hl
        simp only [Option.some.injEq, app_kind.Full_app.injEq] at h
        rw [← h.2.2]
        simp only [LENGTH, REVERSE, DROP, List.length_reverse, List.length_drop] at *
        omega
      · simp at h
    · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · rename_i hc
      split at h
      · rename_i hl
        simp only [Option.some.injEq, app_kind.Full_app.injEq] at h
        rw [← h.2.2]
        simp only [LENGTH, REVERSE, DROP, List.length_reverse, List.length_drop, not_or] at *
        omega
      · simp at h
  · simp at h

theorem force_size : exp3_alt_size [AppUnit (closLang.Var .None 0)] < 100 := by
  simp only [AppUnit, exp3_alt_size, exp_alt_size, tra_size, op_size, block_op_size, option_size,
    if_neg (show BlockOp (block_op.Cons 0) ≠ ThunkOp ast.ForceThunk by intro h; cases h)]
  decide

/-- The measure of `evaluate`: clock, size of the expressions, number of arguments. -/
theorem lex3_clock {a a' b b' c c' : Nat} (h : a' < a) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a', b', c') (a, b, c) := Prod.Lex.left _ _ h

theorem lex3_size {a a' b b' c c' : Nat} (h1 : a' ≤ a) (h2 : b' < b) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a', b', c') (a, b, c) := by
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)

end Aux

set_option hygiene false in
macro "clos_eval_decr" : tactic => `(tactic| (
  all_goals
    (try have hc := Aux.clock_bound h)
    (try have hc1 := Aux.clock_bound h1)
    (try have hi := Aux.install_clock h2)
    (try have hl := Aux.closure_length h3)
    (try have hf := Aux.force_size)
    (try simp only [dec_clock, exp3_alt_size, exp_alt_size] at *)
    (try rw [if_pos ht])
    first
    | (apply Aux.lex3_clock; omega)
    | (apply Aux.lex3_size <;> omega)))

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- HOL4: (evaluate ([],env:closSem$v list,^s) = (Rval [],s)) /\
  (evaluate (x::y::xs,env,s) =
     case fix_clock s (evaluate ([x],env,s)) of
     | (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of
          | (Rval vs,s2) => (Rval (HD v1::vs),s2)
          | res => res)
     | res => res) /\
  (evaluate ([Var _ n],env,s) =
     if n < LENGTH env then (Rval [EL n env],s) else (Rerr(Rabort Rtype_error),s)) /\
  (evaluate ([If _ x1 x2 x3],env,s) =
     case fix_clock s (evaluate ([x1],env,s)) of
     | (Rval vs,s1) =>
          if Boolv T = HD vs then evaluate ([x2],env,s1) else
          if Boolv F = HD vs then evaluate ([x3],env,s1) else
            (Rerr(Rabort Rtype_error),s1)
     | res => res) /\
  (evaluate ([Let _ xs x2],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s1) => evaluate ([x2],vs++env,s1)
     | res => res) /\
  (evaluate ([Raise _ x1],env,s) =
     case evaluate ([x1],env,s) of
     | (Rval vs,s) => (Rerr(Rraise (HD vs)),s)
     | res => res) /\
  (evaluate ([Handle _ x1 x2],env,s1) =
     case fix_clock s1 (evaluate ([x1],env,s1)) of
     | (Rerr(Rraise v),s) => evaluate ([x2],v::env,s)
     | res => res) /\
  (evaluate ([Op _ op xs],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s) =>
       if op = Install then
       (case do_install (REVERSE vs) s of
        | (Rval es,s) =>
            (case evaluate (es,[],s) of
             | (Rval vs,s) => (Rval [LAST vs],s)
             | res => res)
        | (Rerr err,s) => (Rerr err,s))
       else if op = ThunkOp ForceThunk then
         (case dest_thunk vs s.refs of
          | BadRef => (Rerr (Rabort Rtype_error),s)
          | NotThunk => (Rerr (Rabort Rtype_error),s)
          | IsThunk Evaluated v => (Rval [v],s)
          | IsThunk NotEvaluated f =>
             (case evaluate ([AppUnit (Var None 0)],[f],s) of
              | (Rval vs2,s) =>
                 (case update_thunk vs s.refs vs2 of
                  | NONE => (Rerr (Rabort Rtype_error),s)
                  | SOME refs => (Rval vs2,s with refs := refs))
              | (Rerr e,s) => (Rerr e,s)))
       else
       (case do_app op (REVERSE vs) s of
        | Rerr err => (Rerr err,s)
        | Rval (v,s) => (Rval [v],s))
     | res => res) /\
  (evaluate ([Fn _ loc vsopt num_args exp],env,s) =
     if num_args ≤ s.max_app ∧ num_args ≠ 0 then
       case vsopt of
         | NONE => (Rval [Closure loc [] env num_args exp], s)
         | SOME vs =>
           (case lookup_vars vs env of
              | NONE => (Rerr(Rabort Rtype_error),s)
              | SOME env' => (Rval [Closure loc [] env' num_args exp], s))
     else
       (Rerr(Rabort Rtype_error), s)) /\
  (evaluate ([Letrec _ loc namesopt fns exp],env,s) =
     if EVERY (\(num_args,e). num_args ≤ s.max_app ∧ num_args ≠ 0) fns then
       let
         build_rc e = GENLIST (Recclosure loc [] e fns) (LENGTH fns) in
       let
         envdelta =
           case namesopt of
           | NONE => SOME (build_rc env)
           | SOME names => OPTION_MAP build_rc (lookup_vars names env)
       in
         case envdelta of
             NONE => (Rerr(Rabort Rtype_error),s)
           | SOME ed => evaluate ([exp],ed ++ env,s)
     else
       (Rerr(Rabort Rtype_error), s)) /\
  (evaluate ([App _ loc_opt x1 args],env,s) =
     if LENGTH args > 0 then
       (case fix_clock s (evaluate (args,env,s)) of
        | (Rval y2,s1) =>
          (case fix_clock s1 (evaluate ([x1],env,s1)) of
           | (Rval y1,s2) => evaluate_app loc_opt (HD y1) y2 s2
           | res => res)
        | res => res)
     else
       (Rerr(Rabort Rtype_error), s)) /\
  (evaluate ([Tick _ x],env,s) =
     if s.clock = 0 then (Rerr(Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s)) /\
  (evaluate ([Call _ ticks dest xs],env,s1) =
     case fix_clock s1 (evaluate (xs,env,s1)) of
     | (Rval vs,s) =>
         (case find_code dest vs s.code of
          | NONE => (Rerr(Rabort Rtype_error),s)
          | SOME (args,exp) =>
              if (s.clock < ticks+1) then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
                  evaluate ([exp],args,dec_clock (ticks+1) s))
     | res => res) ∧
  (evaluate_app loc_opt f [] s = (Rval [f], s)) ∧
  (evaluate_app loc_opt f args s =
     case dest_closure s.max_app loc_opt f args of
     | NONE => (Rerr(Rabort Rtype_error),s)
     | SOME (Partial_app v) =>
         if s.clock < LENGTH args
         then (Rerr(Rabort Rtimeout_error),s with clock := 0)
         else (Rval [v], dec_clock (LENGTH args) s)
     | SOME (Full_app exp env rest_args) =>
         if s.clock < (LENGTH args - LENGTH rest_args)
         then (Rerr(Rabort Rtimeout_error),s with clock := 0)
         else
             case fix_clock (dec_clock (LENGTH args - LENGTH rest_args) s)
                    (evaluate ([exp],env,dec_clock (LENGTH args - LENGTH rest_args) s)) of
           | (Rval [v], s1) =>
               evaluate_app loc_opt v rest_args s1
           | res => res) -/
mutual
def evaluate : List exp × List v × state κ φ → result (List v) v × state κ φ
  | ([], _, s) => (Rval [], s)
  | (x :: y :: xs, env, s) =>
    match h : fix_clock s (evaluate ([x], env, s)) with
    | (.Rval v1, s1) =>
      match evaluate (y :: xs, env, s1) with
      | (.Rval vs, s2) => (Rval (HD v1 :: vs), s2)
      | res => res
    | res => res
  | ([.Var _ n], env, s) =>
    if n < LENGTH env then (Rval [EL n env], s) else (Rerr (Rabort Rtype_error), s)
  | ([.If _ x1 x2 x3], env, s) =>
    match h : fix_clock s (evaluate ([x1], env, s)) with
    | (.Rval vs, s1) =>
      if Boolv True = HD vs then evaluate ([x2], env, s1) else
      if Boolv False = HD vs then evaluate ([x3], env, s1) else
        (Rerr (Rabort Rtype_error), s1)
    | res => res
  | ([.Let _ xs x2], env, s) =>
    match h : fix_clock s (evaluate (xs, env, s)) with
    | (.Rval vs, s1) => evaluate ([x2], vs ++ env, s1)
    | res => res
  | ([.Raise _ x1], env, s) =>
    match evaluate ([x1], env, s) with
    | (.Rval vs, s) => (Rerr (Rraise (HD vs)), s)
    | res => res
  | ([.Handle _ x1 x2], env, s1) =>
    match h : fix_clock s1 (evaluate ([x1], env, s1)) with
    | (.Rerr (.Rraise x), s) => evaluate ([x2], x :: env, s)
    | res => res
  | ([.Op _ op xs], env, s) =>
    match h : fix_clock s (evaluate (xs, env, s)) with
    | (.Rval vs, s) =>
      if op = Install then
        match h2 : do_install (REVERSE vs) s with
        | (.Rval es, s) =>
          match evaluate (es, [], s) with
          | (.Rval vs, s) => (Rval [LAST vs], s)
          | res => res
        | (.Rerr err, s) => (Rerr err, s)
      else if ht : op = ThunkOp ast.ForceThunk then
        match dest_thunk vs s.refs with
        | .BadRef => (Rerr (Rabort Rtype_error), s)
        | .NotThunk => (Rerr (Rabort Rtype_error), s)
        | .IsThunk .Evaluated x => (Rval [x], s)
        | .IsThunk .NotEvaluated f =>
          match evaluate ([AppUnit (closLang.Var .None 0)], [f], s) with
          | (.Rval vs2, s) =>
            match update_thunk vs s.refs vs2 with
            | none => (Rerr (Rabort Rtype_error), s)
            | some refs => (Rval vs2, { s with refs := refs })
          | (.Rerr e, s) => (Rerr e, s)
      else
        match do_app op (REVERSE vs) s with
        | .Rerr err => (Rerr err, s)
        | .Rval (x, s) => (Rval [x], s)
    | res => res
  | ([.Fn _ loc vsopt num_args e], env, s) =>
    if num_args ≤ s.max_app ∧ num_args ≠ 0 then
      match vsopt with
      | none => (Rval [Closure loc [] env num_args e], s)
      | some vs =>
        match lookup_vars vs env with
        | none => (Rerr (Rabort Rtype_error), s)
        | some env' => (Rval [Closure loc [] env' num_args e], s)
    else (Rerr (Rabort Rtype_error), s)
  | ([.Letrec _ loc namesopt fns e], env, s) =>
    if EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fns then
      let build_rc := fun e : List v => GENLIST (Recclosure loc [] e fns) (LENGTH fns)
      let envdelta :=
        match namesopt with
        | none => some (build_rc env)
        | some names => OPTION_MAP build_rc (lookup_vars names env)
      match envdelta with
      | none => (Rerr (Rabort Rtype_error), s)
      | some ed => evaluate ([e], ed ++ env, s)
    else (Rerr (Rabort Rtype_error), s)
  | ([.App _ loc_opt x1 args], env, s) =>
    if LENGTH args > 0 then
      match h : fix_clock s (evaluate (args, env, s)) with
      | (.Rval y2, s1) =>
        match h1 : fix_clock s1 (evaluate ([x1], env, s1)) with
        | (.Rval y1, s2) => evaluate_app loc_opt (HD y1) y2 s2
        | res => res
      | res => res
    else (Rerr (Rabort Rtype_error), s)
  | ([.Tick _ x], env, s) =>
    if s.clock = 0 then (Rerr (Rabort Rtimeout_error), s) else evaluate ([x], env, dec_clock 1 s)
  | ([.Call _ ticks dest xs], env, s1) =>
    match h : fix_clock s1 (evaluate (xs, env, s1)) with
    | (.Rval vs, s) =>
      match find_code dest vs s.code with
      | none => (Rerr (Rabort Rtype_error), s)
      | some (args, e) =>
        if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error), { s with clock := 0 }) else
          evaluate ([e], args, dec_clock (ticks + 1) s)
    | res => res
termination_by x => (x.2.2.clock, exp3_alt_size x.1, 0)
decreasing_by clos_eval_decr

def evaluate_app (loc_opt : Option Nat) (f : v) : List v → state κ φ →
    result (List v) v × state κ φ
  | [], s => (Rval [f], s)
  | a :: as, s =>
    match h3 : dest_closure s.max_app loc_opt f (a :: as) with
    | none => (Rerr (Rabort Rtype_error), s)
    | some (.Partial_app x) =>
      if s.clock < LENGTH (a :: as) then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
      else (Rval [x], dec_clock (LENGTH (a :: as)) s)
    | some (.Full_app e env rest_args) =>
      if s.clock < LENGTH (a :: as) - LENGTH rest_args then
        (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
      else
        match h : fix_clock (dec_clock (LENGTH (a :: as) - LENGTH rest_args) s)
            (evaluate ([e], env, dec_clock (LENGTH (a :: as) - LENGTH rest_args) s)) with
        | (.Rval [x], s1) => evaluate_app loc_opt x rest_args s1
        | res => res
termination_by args s => (s.clock, 0, LENGTH args)
decreasing_by clos_eval_decr
end

/- HOL4: evaluate_app loc v [] s = (Rval [v],s) -/
theorem evaluate_app_NIL {loc : Option Nat} {w : v} {s : state κ φ} :
    evaluate_app loc w [] s = (Rval [w], s) := by
  rw [evaluate_app]

/- HOL4: (do_app op args s1 = Rval (res,s2)) ==>
    (s2.clock = s1.clock) /\
    (s2.max_app = s1.max_app) /\
    (s2.code = s1.code) /\
    (s2.compile_oracle = s1.compile_oracle) /\
    (s2.compile = s1.compile) -/
theorem do_app_const {op : closLang.op} {args : List v} {s1 s2 : state κ φ} {res : v} :
    do_app op args s1 = Rval (res, s2) →
      s2.clock = s1.clock ∧
      s2.max_app = s1.max_app ∧
      s2.code = s1.code ∧
      s2.compile_oracle = s1.compile_oracle ∧
      s2.compile = s1.compile := by
  intro h
  unfold do_app at h
  dsimp only at h
  repeat' first
    | contradiction
    | (injection h with he; cases he; exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
    | split at h

/- HOL4: (!tup vs (s2:('c,'ffi) closSem$state).
      (evaluate tup = (vs,s2)) ==> s2.clock <= (SND (SND tup)).clock) ∧
    (!loc_opt f args (s1:('c,'ffi) closSem$state) vs s2.
      (evaluate_app loc_opt f args s1 = (vs,s2)) ==> s2.clock <= s1.clock) -/
theorem evaluate_clock_help :
    (∀ (tup : List exp × List v × state κ φ) (vs : result (List v) v) (s2 : state κ φ),
      evaluate tup = (vs, s2) → s2.clock ≤ tup.2.2.clock) ∧
    (∀ (loc_opt : Option Nat) (f : v) (args : List v) (s1 : state κ φ) (vs : result (List v) v)
        (s2 : state κ φ),
      evaluate_app loc_opt f args s1 = (vs, s2) → s2.clock ≤ s1.clock) := by
  have hd (s : state κ φ) (n : Nat) : (dec_clock n s).clock ≤ s.clock := Nat.sub_le _ _
  have hf (s : state κ φ) (x : result (List v) v × state κ φ) :
      (fix_clock s x).2.clock ≤ s.clock := Nat.min_le_left _ _
  have hi (vs : List v) (s : state κ φ) :
      (do_install vs s).2.clock ≤ s.clock := do_install_clock_less_eq rfl
  have ha (op : closLang.op) (vs : List v) (s : state κ φ) (x : v) (t : state κ φ) :
      do_app op vs s = Rval (x,t) → t.clock = s.clock := fun h => (do_app_const h).1
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have h : (∀ (t : List exp × List v × state κ φ), (evaluate t).2.clock ≤ t.2.2.clock) ∧
      (∀ l f args (s : state κ φ), (evaluate_app l f args s).2.clock ≤ s.clock) := by
    apply evaluate.mutual_induct
    all_goals
      intros
      conv => lhs; first | rw [evaluate.eq_def] | rw [evaluate_app.eq_def]
      try simp only [he] at *
      grind (splits := 12) only
  exact ⟨fun t _ _ eq => by simpa only [eq] using h.1 t, fun l f a s _ _ eq => by simpa only [eq] using h.2 l f a s⟩

/- HOL4: (!xs env s1 vs s2.
      (evaluate (xs,env,s1) = (vs,s2)) ==> s2.clock <= s1.clock) ∧
    (!loc_opt f args s1 vs s2.
      (evaluate_app loc_opt f args s1 = (vs,s2)) ==> s2.clock <= s1.clock) -/
theorem evaluate_clock {κ' φ' : Type} :
    (∀ (xs : List exp) (env : List v) (s1 : state κ φ) (vs : result (List v) v) (s2 : state κ φ),
      evaluate (xs, env, s1) = (vs, s2) → s2.clock ≤ s1.clock) ∧
    (∀ (loc_opt : Option Nat) (f : v) (args : List v) (s1 : state κ' φ') (vs : result (List v) v)
        (s2 : state κ' φ'),
      evaluate_app loc_opt f args s1 = (vs, s2) → s2.clock ≤ s1.clock) := by
  exact ⟨fun xs env s => evaluate_clock_help.1 (xs,env,s), evaluate_clock_help.2⟩

/- HOL4: fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) -/
theorem fix_clock_evaluate {xs : List exp} {env : List v} {s : state κ φ} :
    fix_clock s (evaluate (xs, env, s)) = evaluate (xs, env, s) := by
  generalize h : evaluate (xs,env,s) = p
  obtain ⟨res,t⟩ := p
  have le := evaluate_clock_help.1 _ _ _ h
  simp only [fix_clock, Nat.min_eq_right le]

/- HOL4: (∀s env. evaluate ([],env,s) = (Rval [],s)) ∧
  (∀y xs x s env.
     evaluate (x::y::xs,env,s) =
     case evaluate ([x],env,s) of
       (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of (Rval vs,s2) => (Rval (HD v1::vs),s2) | (Rerr v8,s2) => (Rerr v8,s2))
     | (Rerr v10,s1) => (Rerr v10,s1)) ∧
  (∀v0 s n env.
     evaluate ([Var v0 n],env,s) = if n < LENGTH env then (Rval [env❲n❳],s) else (Rerr (Rabort Rtype_error),s)) ∧
  (∀x3 x2 x1 v2 s env.
     evaluate ([If v2 x1 x2 x3],env,s) =
     case evaluate ([x1],env,s) of
       (Rval vs,s1) =>
         if Boolv T = HD vs then evaluate ([x2],env,s1)
         else if Boolv F = HD vs then evaluate ([x3],env,s1)
         else (Rerr (Rabort Rtype_error),s1)
     | (Rerr v7,s1) => (Rerr v7,s1)) ∧
  (∀xs x2 v3 s env.
     evaluate ([Let v3 xs x2],env,s) =
     case evaluate (xs,env,s) of (Rval vs,s1) => evaluate ([x2],vs ++ env,s1) | (Rerr v7,s1) => (Rerr v7,s1)) ∧
  (∀x1 v4 s env.
     evaluate ([Raise v4 x1],env,s) =
     case evaluate ([x1],env,s) of (Rval vs,s') => (Rerr (Rraise (HD vs)),s') | (Rerr v7,s') => (Rerr v7,s')) ∧
  (∀x2 x1 v5 s1 env.
     evaluate ([Handle v5 x1 x2],env,s1) =
     case evaluate ([x1],env,s1) of
       (Rval v7,s) => (Rval v7,s)
     | (Rerr (Rraise v),s) => evaluate ([x2],v::env,s)
     | (Rerr (Rabort v12),s) => (Rerr (Rabort v12),s)) ∧
  (∀xs v6 s op env.
     evaluate ([Op v6 op xs],env,s) =
     case evaluate (xs,env,s) of
       (Rval vs,s') =>
         if op = Install then
           case do_install (REVERSE vs) s' of
             (Rval es,s'') =>
               (case evaluate (es,[],s'') of (Rval vs,s'³') => (Rval [LAST vs],s'³') | (Rerr v7,s'³') => (Rerr v7,s'³'))
           | (Rerr err,s'') => (Rerr err,s'')
         else if op = ThunkOp ForceThunk then
           case dest_thunk vs s'.refs of
             BadRef => (Rerr (Rabort Rtype_error),s')
           | NotThunk => (Rerr (Rabort Rtype_error),s')
           | IsThunk Evaluated v => (Rval [v],s')
           | IsThunk NotEvaluated v =>
             case evaluate ([AppUnit (Var None 0)],[v],s') of
               (Rval vs2,s'') =>
                 (case update_thunk vs s''.refs vs2 of
                    NONE => (Rerr (Rabort Rtype_error),s'')
                  | SOME refs => (Rval vs2,s'' with refs := refs))
             | (Rerr e,s'') => (Rerr e,s'')
         else (case do_app op (REVERSE vs) s' of Rval (v3,v4) => (Rval [v3],v4) | Rerr err => (Rerr err,s'))
     | (Rerr v13,s') => (Rerr v13,s')) ∧
  (∀vsopt v7 s num_args loc exp env.
     evaluate ([Fn v7 loc vsopt num_args exp],env,s) =
     if num_args ≤ s.max_app ∧ num_args ≠ 0 then
       case vsopt of
         NONE => (Rval [Closure loc [] env num_args exp],s)
       | SOME vs =>
         case lookup_vars vs env of
           NONE => (Rerr (Rabort Rtype_error),s)
         | SOME env' => (Rval [Closure loc [] env' num_args exp],s)
     else (Rerr (Rabort Rtype_error),s)) ∧
  (∀v8 s namesopt loc fns exp env.
     evaluate ([Letrec v8 loc namesopt fns exp],env,s) =
     if EVERY (λ(num_args,e). num_args ≤ s.max_app ∧ num_args ≠ 0) fns then
       (let
          build_rc e = GENLIST (Recclosure loc [] e fns) (LENGTH fns);
          envdelta =
            case namesopt of NONE => SOME (build_rc env) | SOME names => OPTION_MAP build_rc (lookup_vars names env)
        in
          case envdelta of NONE => (Rerr (Rabort Rtype_error),s) | SOME ed => evaluate ([exp],ed ++ env,s))
     else (Rerr (Rabort Rtype_error),s)) ∧
  (∀x1 v9 s loc_opt env args.
     evaluate ([App v9 loc_opt x1 args],env,s) =
     if LENGTH args > 0 then
       case evaluate (args,env,s) of
         (Rval y2,s1) =>
           (case evaluate ([x1],env,s1) of
              (Rval y1,s2) => evaluate_app loc_opt (HD y1) y2 s2
            | (Rerr v7,s2) => (Rerr v7,s2))
       | (Rerr v9,s1) => (Rerr v9,s1)
     else (Rerr (Rabort Rtype_error),s)) ∧
  (∀x v10 s env.
     evaluate ([Tick v10 x],env,s) =
     if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s)) ∧
  (∀xs v11 ticks s1 env dest.
     evaluate ([Call v11 ticks dest xs],env,s1) =
     case evaluate (xs,env,s1) of
       (Rval vs,s) =>
         (case find_code dest vs s.code of
            NONE => (Rerr (Rabort Rtype_error),s)
          | SOME (args,exp) =>
            if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error),s with clock := 0)
            else evaluate ([exp],args,dec_clock (ticks + 1) s))
     | (Rerr v8,s) => (Rerr v8,s)) ∧ (∀s loc_opt f. evaluate_app loc_opt f [] s = (Rval [f],s)) ∧
  ∀v70 v69 s loc_opt f.
    evaluate_app loc_opt f (v69::v70) s =
    case dest_closure s.max_app loc_opt f (v69::v70) of
      NONE => (Rerr (Rabort Rtype_error),s)
    | SOME (Partial_app v) =>
      if s.clock < LENGTH (v69::v70) then (Rerr (Rabort Rtimeout_error),s with clock := 0)
      else (Rval [v],dec_clock (LENGTH (v69::v70)) s)
    | SOME (Full_app exp env rest_args) =>
      if s.clock < LENGTH (v69::v70) − LENGTH rest_args then (Rerr (Rabort Rtimeout_error),s with clock := 0)
      else
        case evaluate ([exp],env,dec_clock (LENGTH (v69::v70) − LENGTH rest_args) s) of
          (Rval [],s1) => (Rval [],s1)
        | (Rval [v],s1) => evaluate_app loc_opt v rest_args s1
        | (Rval (v::v15::v16),s1) => (Rval (v::v15::v16),s1)
        | (Rerr v8,s1) => (Rerr v8,s1) -/
theorem evaluate_def :
    (∀ (s : state κ φ) (env : List v), evaluate ([], env, s) = (Rval [], s)) ∧
    (∀ (y : exp) (xs : List exp) (x : exp) (s : state κ φ) (env : List v),
      evaluate (x :: y :: xs, env, s) =
        match evaluate ([x], env, s) with
        | (.Rval v1, s1) =>
          match evaluate (y :: xs, env, s1) with
          | (.Rval vs, s2) => (Rval (HD v1 :: vs), s2)
          | (.Rerr v8, s2) => (Rerr v8, s2)
        | (.Rerr v10, s1) => (Rerr v10, s1)) ∧
    (∀ (v0 : tra) (s : state κ φ) (n : Nat) (env : List v),
      evaluate ([closLang.Var v0 n], env, s) =
        if n < LENGTH env then (Rval [EL n env], s) else (Rerr (Rabort Rtype_error), s)) ∧
    (∀ (x3 x2 x1 : exp) (v2 : tra) (s : state κ φ) (env : List v),
      evaluate ([If v2 x1 x2 x3], env, s) =
        match evaluate ([x1], env, s) with
        | (.Rval vs, s1) =>
          if Boolv True = HD vs then evaluate ([x2], env, s1)
          else if Boolv False = HD vs then evaluate ([x3], env, s1)
          else (Rerr (Rabort Rtype_error), s1)
        | (.Rerr v7, s1) => (Rerr v7, s1)) ∧
    (∀ (xs : List exp) (x2 : exp) (v3 : tra) (s : state κ φ) (env : List v),
      evaluate ([Let v3 xs x2], env, s) =
        match evaluate (xs, env, s) with
        | (.Rval vs, s1) => evaluate ([x2], vs ++ env, s1)
        | (.Rerr v7, s1) => (Rerr v7, s1)) ∧
    (∀ (x1 : exp) (v4 : tra) (s : state κ φ) (env : List v),
      evaluate ([closLang.Raise v4 x1], env, s) =
        match evaluate ([x1], env, s) with
        | (.Rval vs, s') => (Rerr (Rraise (HD vs)), s')
        | (.Rerr v7, s') => (Rerr v7, s')) ∧
    (∀ (x2 x1 : exp) (v5 : tra) (s1 : state κ φ) (env : List v),
      evaluate ([closLang.Handle v5 x1 x2], env, s1) =
        match evaluate ([x1], env, s1) with
        | (.Rval v7, s) => (Rval v7, s)
        | (.Rerr (.Rraise w), s) => evaluate ([x2], w :: env, s)
        | (.Rerr (.Rabort v12), s) => (Rerr (Rabort v12), s)) ∧
    (∀ (xs : List exp) (v6 : tra) (s : state κ φ) (op : closLang.op) (env : List v),
      evaluate ([Op v6 op xs], env, s) =
        match evaluate (xs, env, s) with
        | (.Rval vs, s') =>
          if op = Install then
            match do_install (REVERSE vs) s' with
            | (.Rval es, s'') =>
              match evaluate (es, [], s'') with
              | (.Rval vs, s''') => (Rval [LAST vs], s''')
              | (.Rerr v7, s''') => (Rerr v7, s''')
            | (.Rerr err, s'') => (Rerr err, s'')
          else if op = ThunkOp ast.ForceThunk then
            match dest_thunk vs s'.refs with
            | .BadRef => (Rerr (Rabort Rtype_error), s')
            | .NotThunk => (Rerr (Rabort Rtype_error), s')
            | .IsThunk .Evaluated w => (Rval [w], s')
            | .IsThunk .NotEvaluated w =>
              match evaluate ([AppUnit (closLang.Var .None 0)], [w], s') with
              | (.Rval vs2, s'') =>
                match update_thunk vs s''.refs vs2 with
                | none => (Rerr (Rabort Rtype_error), s'')
                | some refs => (Rval vs2, { s'' with refs := refs })
              | (.Rerr e, s'') => (Rerr e, s'')
          else
            match do_app op (REVERSE vs) s' with
            | .Rval (v3, v4) => (Rval [v3], v4)
            | .Rerr err => (Rerr err, s')
        | (.Rerr v13, s') => (Rerr v13, s')) ∧
    (∀ (vsopt : Option (List Nat)) (v7 : mlstring.mlstring) (s : state κ φ) (num_args : Nat)
        (loc : Option Nat) (exp : closLang.exp) (env : List v),
      evaluate ([closLang.Fn v7 loc vsopt num_args exp], env, s) =
        if num_args ≤ s.max_app ∧ num_args ≠ 0 then
          match vsopt with
          | none => (Rval [Closure loc [] env num_args exp], s)
          | some vs =>
            match lookup_vars vs env with
            | none => (Rerr (Rabort Rtype_error), s)
            | some env' => (Rval [Closure loc [] env' num_args exp], s)
        else (Rerr (Rabort Rtype_error), s)) ∧
    (∀ (v8 : List mlstring.mlstring) (s : state κ φ) (namesopt : Option (List Nat)) (loc : Option Nat)
        (fns : List (Nat × exp)) (exp : closLang.exp) (env : List v),
      evaluate ([closLang.Letrec v8 loc namesopt fns exp], env, s) =
        if EVERY (fun p : Nat × closLang.exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fns then
          let build_rc := fun e : List v => GENLIST (Recclosure loc [] e fns) (LENGTH fns)
          let envdelta :=
            match namesopt with
            | none => some (build_rc env)
            | some names => OPTION_MAP build_rc (lookup_vars names env)
          match envdelta with
          | none => (Rerr (Rabort Rtype_error), s)
          | some ed => evaluate ([exp], ed ++ env, s)
        else (Rerr (Rabort Rtype_error), s)) ∧
    (∀ (x1 : exp) (v9 : tra) (s : state κ φ) (loc_opt : Option Nat) (env : List v) (args : List exp),
      evaluate ([closLang.App v9 loc_opt x1 args], env, s) =
        if LENGTH args > 0 then
          match evaluate (args, env, s) with
          | (.Rval y2, s1) =>
            match evaluate ([x1], env, s1) with
            | (.Rval y1, s2) => evaluate_app loc_opt (HD y1) y2 s2
            | (.Rerr v7, s2) => (Rerr v7, s2)
          | (.Rerr v9, s1) => (Rerr v9, s1)
        else (Rerr (Rabort Rtype_error), s)) ∧
    (∀ (x : exp) (v10 : tra) (s : state κ φ) (env : List v),
      evaluate ([Tick v10 x], env, s) =
        if s.clock = 0 then (Rerr (Rabort Rtimeout_error), s) else evaluate ([x], env, dec_clock 1 s)) ∧
    (∀ (xs : List exp) (v11 : tra) (ticks : Nat) (s1 : state κ φ) (env : List v) (dest : Nat),
      evaluate ([Call v11 ticks dest xs], env, s1) =
        match evaluate (xs, env, s1) with
        | (.Rval vs, s) =>
          match find_code dest vs s.code with
          | none => (Rerr (Rabort Rtype_error), s)
          | some (args, exp) =>
            if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
            else evaluate ([exp], args, dec_clock (ticks + 1) s)
        | (.Rerr v8, s) => (Rerr v8, s)) ∧
    (∀ (s : state κ φ) (loc_opt : Option Nat) (f : v), evaluate_app loc_opt f [] s = (Rval [f], s)) ∧
    (∀ (v70 : List v) (v69 : v) (s : state κ φ) (loc_opt : Option Nat) (f : v),
      evaluate_app loc_opt f (v69 :: v70) s =
        match dest_closure s.max_app loc_opt f (v69 :: v70) with
        | none => (Rerr (Rabort Rtype_error), s)
        | some (.Partial_app w) =>
          if s.clock < LENGTH (v69 :: v70) then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
          else (Rval [w], dec_clock (LENGTH (v69 :: v70)) s)
        | some (.Full_app exp env rest_args) =>
          if s.clock < LENGTH (v69 :: v70) - LENGTH rest_args then
            (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
          else
            match evaluate ([exp], env, dec_clock (LENGTH (v69 :: v70) - LENGTH rest_args) s) with
            | (.Rval [], s1) => (Rval [], s1)
            | (.Rval [w], s1) => evaluate_app loc_opt w rest_args s1
            | (.Rval (w :: v15 :: v16), s1) => (Rval (w :: v15 :: v16), s1)
            | (.Rerr v8, s1) => (Rerr v8, s1)) := by
  repeat' apply And.intro
  all_goals
    intros
    conv => lhs; first | rw [evaluate.eq_def] | rw [evaluate_app.eq_def]
    try rfl
  all_goals grind (splits := 25) only [fix_clock_evaluate]

/- HOL4: ∀P0 P1.
    (∀env s. P0 ([],env,s)) ∧
    (∀x y xs env s.
       (∀v4 s1 v1. evaluate ([x],env,s) = (v4,s1) ∧ v4 = Rval v1 ⇒ P0 (y::xs,env,s1)) ∧ P0 ([x],env,s) ⇒
       P0 (x::y::xs,env,s)) ∧ (∀v0 n env s. P0 ([Var v0 n],env,s)) ∧
    (∀v2 x1 x2 x3 env s.
       (∀v2' s1 vs.
          evaluate ([x1],env,s) = (v2',s1) ∧ v2' = Rval vs ∧ Boolv T ≠ HD vs ∧ Boolv F = HD vs ⇒ P0 ([x3],env,s1)) ∧
       (∀v2' s1 vs. evaluate ([x1],env,s) = (v2',s1) ∧ v2' = Rval vs ∧ Boolv T = HD vs ⇒ P0 ([x2],env,s1)) ∧
       P0 ([x1],env,s) ⇒
       P0 ([If v2 x1 x2 x3],env,s)) ∧
    (∀v3 xs x2 env s.
       (∀v2 s1 vs. evaluate (xs,env,s) = (v2,s1) ∧ v2 = Rval vs ⇒ P0 ([x2],vs ++ env,s1)) ∧ P0 (xs,env,s) ⇒
       P0 ([Let v3 xs x2],env,s)) ∧ (∀v4 x1 env s. P0 ([x1],env,s) ⇒ P0 ([Raise v4 x1],env,s)) ∧
    (∀v5 x1 x2 env s1.
       (∀v3 s v8 v. evaluate ([x1],env,s1) = (v3,s) ∧ v3 = Rerr v8 ∧ v8 = Rraise v ⇒ P0 ([x2],v::env,s)) ∧
       P0 ([x1],env,s1) ⇒
       P0 ([Handle v5 x1 x2],env,s1)) ∧
    (∀v6 op xs env s.
       (∀v8 s' vs v s'' es.
          evaluate (xs,env,s) = (v8,s') ∧ v8 = Rval vs ∧ op = Install ∧ do_install (REVERSE vs) s' = (v,s'') ∧
          v = Rval es ⇒
          P0 (es,[],s'')) ∧
       (∀v8 s' vs v1 v.
          evaluate (xs,env,s) = (v8,s') ∧ v8 = Rval vs ∧ op ≠ Install ∧ op = ThunkOp ForceThunk ∧
          dest_thunk vs s'.refs = IsThunk v1 v ∧ v1 = NotEvaluated ⇒
          P0 ([AppUnit (Var None 0)],[v],s')) ∧ P0 (xs,env,s) ⇒
       P0 ([Op v6 op xs],env,s)) ∧ (∀v7 loc vsopt num_args exp env s. P0 ([Fn v7 loc vsopt num_args exp],env,s)) ∧
    (∀v8 loc namesopt fns exp env s.
       (∀build_rc envdelta ed.
          EVERY (λ(num_args,e). num_args ≤ s.max_app ∧ num_args ≠ 0) fns ∧
          build_rc = (λe. GENLIST (Recclosure loc [] e fns) (LENGTH fns)) ∧
          envdelta =
          (case namesopt of NONE => SOME (build_rc env) | SOME names => OPTION_MAP build_rc (lookup_vars names env)) ∧
          envdelta = SOME ed ⇒
          P0 ([exp],ed ++ env,s)) ⇒
       P0 ([Letrec v8 loc namesopt fns exp],env,s)) ∧
    (∀v9 loc_opt x1 args env s.
       (∀v3 s1 y2 v2 s2 y1.
          LENGTH args > 0 ∧ evaluate (args,env,s) = (v3,s1) ∧ v3 = Rval y2 ∧ evaluate ([x1],env,s1) = (v2,s2) ∧
          v2 = Rval y1 ⇒
          P1 loc_opt (HD y1) y2 s2) ∧
       (∀v3 s1 y2. LENGTH args > 0 ∧ evaluate (args,env,s) = (v3,s1) ∧ v3 = Rval y2 ⇒ P0 ([x1],env,s1)) ∧
       (LENGTH args > 0 ⇒ P0 (args,env,s)) ⇒
       P0 ([App v9 loc_opt x1 args],env,s)) ∧
    (∀v10 x env s. (s.clock ≠ 0 ⇒ P0 ([x],env,dec_clock 1 s)) ⇒ P0 ([Tick v10 x],env,s)) ∧
    (∀v11 ticks dest xs env s1.
       (∀v3 s vs v args exp.
          evaluate (xs,env,s1) = (v3,s) ∧ v3 = Rval vs ∧ find_code dest vs s.code = SOME v ∧ v = (args,exp) ∧
          ¬(s.clock < ticks + 1) ⇒
          P0 ([exp],args,dec_clock (ticks + 1) s)) ∧ P0 (xs,env,s1) ⇒
       P0 ([Call v11 ticks dest xs],env,s1)) ∧ (∀loc_opt f s. P1 loc_opt f [] s) ∧
    (∀loc_opt f v69 v70 s.
       (∀v1 exp env rest_args v3 s1 v7 v v12.
          dest_closure s.max_app loc_opt f (v69::v70) = SOME v1 ∧ v1 = Full_app exp env rest_args ∧
          ¬(s.clock < LENGTH (v69::v70) − LENGTH rest_args) ∧
          evaluate ([exp],env,dec_clock (LENGTH (v69::v70) − LENGTH rest_args) s) = (v3,s1) ∧ v3 = Rval v7 ∧
          v7 = v::v12 ∧ v12 = [] ⇒
          P1 loc_opt v rest_args s1) ∧
       (∀v1 exp env rest_args.
          dest_closure s.max_app loc_opt f (v69::v70) = SOME v1 ∧ v1 = Full_app exp env rest_args ∧
          ¬(s.clock < LENGTH (v69::v70) − LENGTH rest_args) ⇒
          P0 ([exp],env,dec_clock (LENGTH (v69::v70) − LENGTH rest_args) s)) ⇒
       P1 loc_opt f (v69::v70) s) ⇒
    (∀v0. P0 v0) ∧ ∀v0 v1 v2 v3. P1 v0 v1 v2 v3 -/
theorem evaluate_ind : ∀ (P0 : List exp × List v × state κ φ → Prop)
    (P1 : Option Nat → v → List v → state κ φ → Prop),
    (∀ (env : List v) (s : state κ φ), P0 ([], env, s)) ∧
    (∀ (x y : exp) (xs : List exp) (env : List v) (s : state κ φ),
      (∀ (v4 : result (List v) v) (s1 : state κ φ) (v1 : List v),
        evaluate ([x], env, s) = (v4, s1) ∧ v4 = Rval v1 → P0 (y :: xs, env, s1)) ∧
      P0 ([x], env, s) → P0 (x :: y :: xs, env, s)) ∧
    (∀ (v0 : tra) (n : Nat) (env : List v) (s : state κ φ), P0 ([closLang.Var v0 n], env, s)) ∧
    (∀ (v2 : tra) (x1 x2 x3 : exp) (env : List v) (s : state κ φ),
      (∀ (v2' : result (List v) v) (s1 : state κ φ) (vs : List v),
        evaluate ([x1], env, s) = (v2', s1) ∧ v2' = Rval vs ∧ Boolv True ≠ HD vs ∧ Boolv False = HD vs →
        P0 ([x3], env, s1)) ∧
      (∀ (v2' : result (List v) v) (s1 : state κ φ) (vs : List v),
        evaluate ([x1], env, s) = (v2', s1) ∧ v2' = Rval vs ∧ Boolv True = HD vs → P0 ([x2], env, s1)) ∧
      P0 ([x1], env, s) → P0 ([If v2 x1 x2 x3], env, s)) ∧
    (∀ (v3 : tra) (xs : List exp) (x2 : exp) (env : List v) (s : state κ φ),
      (∀ (v2 : result (List v) v) (s1 : state κ φ) (vs : List v),
        evaluate (xs, env, s) = (v2, s1) ∧ v2 = Rval vs → P0 ([x2], vs ++ env, s1)) ∧
      P0 (xs, env, s) → P0 ([Let v3 xs x2], env, s)) ∧
    (∀ (v4 : tra) (x1 : exp) (env : List v) (s : state κ φ),
      P0 ([x1], env, s) → P0 ([closLang.Raise v4 x1], env, s)) ∧
    (∀ (v5 : tra) (x1 x2 : exp) (env : List v) (s1 : state κ φ),
      (∀ (v3 : result (List v) v) (s : state κ φ) (v8 : error_result v) (w : v),
        evaluate ([x1], env, s1) = (v3, s) ∧ v3 = Rerr v8 ∧ v8 = Rraise w → P0 ([x2], w :: env, s)) ∧
      P0 ([x1], env, s1) → P0 ([closLang.Handle v5 x1 x2], env, s1)) ∧
    (∀ (v6 : tra) (op : closLang.op) (xs : List exp) (env : List v) (s : state κ φ),
      (∀ (v8 : result (List v) v) (s' : state κ φ) (vs : List v) (w : result (List exp) v)
          (s'' : state κ φ) (es : List exp),
        evaluate (xs, env, s) = (v8, s') ∧ v8 = Rval vs ∧ op = Install ∧
          do_install (REVERSE vs) s' = (w, s'') ∧ w = Rval es → P0 (es, [], s'')) ∧
      (∀ (v8 : result (List v) v) (s' : state κ φ) (vs : List v) (v1 : thunk_mode) (w : v),
        evaluate (xs, env, s) = (v8, s') ∧ v8 = Rval vs ∧ op ≠ Install ∧ op = ThunkOp ast.ForceThunk ∧
          dest_thunk vs s'.refs = IsThunk v1 w ∧ v1 = NotEvaluated →
        P0 ([AppUnit (closLang.Var .None 0)], [w], s')) ∧
      P0 (xs, env, s) → P0 ([Op v6 op xs], env, s)) ∧
    (∀ (v7 : mlstring.mlstring) (loc : Option Nat) (vsopt : Option (List Nat)) (num_args : Nat)
        (exp : closLang.exp) (env : List v) (s : state κ φ),
      P0 ([closLang.Fn v7 loc vsopt num_args exp], env, s)) ∧
    (∀ (v8 : List mlstring.mlstring) (loc : Option Nat) (namesopt : Option (List Nat))
        (fns : List (Nat × exp)) (exp : closLang.exp) (env : List v) (s : state κ φ),
      (∀ (build_rc : List v → List v) (envdelta : Option (List v)) (ed : List v),
        EVERY (fun p : Nat × closLang.exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fns ∧
          build_rc = (fun e => GENLIST (Recclosure loc [] e fns) (LENGTH fns)) ∧
          envdelta =
            (match namesopt with
             | none => some (build_rc env)
             | some names => OPTION_MAP build_rc (lookup_vars names env)) ∧
          envdelta = some ed → P0 ([exp], ed ++ env, s)) →
      P0 ([closLang.Letrec v8 loc namesopt fns exp], env, s)) ∧
    (∀ (v9 : tra) (loc_opt : Option Nat) (x1 : exp) (args : List exp) (env : List v) (s : state κ φ),
      (∀ (v3 : result (List v) v) (s1 : state κ φ) (y2 : List v) (v2 : result (List v) v)
          (s2 : state κ φ) (y1 : List v),
        LENGTH args > 0 ∧ evaluate (args, env, s) = (v3, s1) ∧ v3 = Rval y2 ∧
          evaluate ([x1], env, s1) = (v2, s2) ∧ v2 = Rval y1 → P1 loc_opt (HD y1) y2 s2) ∧
      (∀ (v3 : result (List v) v) (s1 : state κ φ) (y2 : List v),
        LENGTH args > 0 ∧ evaluate (args, env, s) = (v3, s1) ∧ v3 = Rval y2 → P0 ([x1], env, s1)) ∧
      (LENGTH args > 0 → P0 (args, env, s)) → P0 ([closLang.App v9 loc_opt x1 args], env, s)) ∧
    (∀ (v10 : tra) (x : exp) (env : List v) (s : state κ φ),
      (s.clock ≠ 0 → P0 ([x], env, dec_clock 1 s)) → P0 ([Tick v10 x], env, s)) ∧
    (∀ (v11 : tra) (ticks dest : Nat) (xs : List exp) (env : List v) (s1 : state κ φ),
      (∀ (v3 : result (List v) v) (s : state κ φ) (vs : List v) (w : List v × exp) (args : List v)
          (exp : closLang.exp),
        evaluate (xs, env, s1) = (v3, s) ∧ v3 = Rval vs ∧ find_code dest vs s.code = some w ∧
          w = (args, exp) ∧ ¬ (s.clock < ticks + 1) → P0 ([exp], args, dec_clock (ticks + 1) s)) ∧
      P0 (xs, env, s1) → P0 ([Call v11 ticks dest xs], env, s1)) ∧
    (∀ (loc_opt : Option Nat) (f : v) (s : state κ φ), P1 loc_opt f [] s) ∧
    (∀ (loc_opt : Option Nat) (f v69 : v) (v70 : List v) (s : state κ φ),
      (∀ (v1 : app_kind) (exp : closLang.exp) (env rest_args : List v) (v3 : result (List v) v)
          (s1 : state κ φ) (v7 : List v) (w : v) (v12 : List v),
        dest_closure s.max_app loc_opt f (v69 :: v70) = some v1 ∧ v1 = Full_app exp env rest_args ∧
          ¬ (s.clock < LENGTH (v69 :: v70) - LENGTH rest_args) ∧
          evaluate ([exp], env, dec_clock (LENGTH (v69 :: v70) - LENGTH rest_args) s) = (v3, s1) ∧
          v3 = Rval v7 ∧ v7 = w :: v12 ∧ v12 = [] → P1 loc_opt w rest_args s1) ∧
      (∀ (v1 : app_kind) (exp : closLang.exp) (env rest_args : List v),
        dest_closure s.max_app loc_opt f (v69 :: v70) = some v1 ∧ v1 = Full_app exp env rest_args ∧
          ¬ (s.clock < LENGTH (v69 :: v70) - LENGTH rest_args) →
        P0 ([exp], env, dec_clock (LENGTH (v69 :: v70) - LENGTH rest_args) s)) →
      P1 loc_opt f (v69 :: v70) s) →
    (∀ v0, P0 v0) ∧ ∀ v0 v1 v2 v3, P1 v0 v1 v2 v3 := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  rintro P Q ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  apply evaluate.mutual_induct
  all_goals
    intros
    first | apply h0 | apply h1 | apply h2 | apply h3 | apply h4 | apply h5 | apply h6 | apply h7 | apply h8 | apply h9 | apply h10 | apply h11 | apply h12 | apply h13 | apply h14
  all_goals
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    try simp only [fix_clock_evaluate, he] at *
    repeat' apply And.intro
  all_goals intros; try grind only
  rename_i hn _ _ _ _ s2 y1 h
  exact False.elim (hn y1 s2 (by grind))

/- HOL4: initial_state ffi ma code co cc pe k = <|
    max_app := ma;
    clock := k;
    ffi := ffi;
    code := code;
    compile := cc;
    compile_oracle := co;
    globals := [];
    refs := FEMPTY;
    ptr_eq_oracle := pe
  |> -/
def initial_state (io : ffi_state φ) (ma : Nat) (code : fmap Nat (Nat × exp × metadata))
    (co : clos_co κ) (cc : clos_cc κ) (pe : Nat → Nat → Prop) (k : Nat) : state κ φ where
  max_app := ma
  clock := k
  ffi := io
  code := code
  compile := cc
  compile_oracle := co
  globals := []
  refs := FEMPTY
  ptr_eq_oracle := pe

/- HOL4: semantics ffi ma code co cc pe es =
    let st = initial_state ffi ma code co cc pe in
      if ∃k. FST (evaluate (es,[],st k)) = Rerr (Rabort Rtype_error)
        then Fail
      else
      case some res.
        ∃k r s outcome.
          evaluate (es,[],st k) = (r,s) ∧
          (case r of
           | Rerr (Rabort Rtimeout_error) => F
           | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
           | _ => outcome = Success) ∧
          res = Terminate outcome s.ffi.io_events
      of SOME res => res
       | NONE =>
         Diverge
           (build_lprefix_lub
             (IMAGE (λk. fromList
                (SND (evaluate (es,[],st k))).ffi.io_events) UNIV)) -/
def semantics (io : ffi_state φ) (ma : Nat) (code : fmap Nat (Nat × exp × metadata))
    (co : clos_co κ) (cc : clos_cc κ) (pe : Nat → Nat → Prop) (es : List exp) : behaviour :=
  let st := initial_state io ma code co cc pe
  if ∃ k, (evaluate (es, [], st k)).1 = Rerr (Rabort Rtype_error) then Fail
  else
    match option_some (fun res => ∃ (k : Nat) (r : result (List v) v) (s : state κ φ) (oc : outcome),
      evaluate (es, [], st k) = (r, s) ∧
      (match r with
       | .Rerr (.Rabort .Rtimeout_error) => False
       | .Rerr (.Rabort (.Rffi_error e)) => oc = FFI_outcome e
       | _ => oc = Success) ∧ res = Terminate oc s.ffi.io_events) with
    | some res => res
    | none => Diverge (build_lprefix_lub
        (IMAGE (fun k => llist.fromList (evaluate (es, [], st k)).2.ffi.io_events) UNIV))

end closSem
