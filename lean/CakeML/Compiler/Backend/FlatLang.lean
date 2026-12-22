import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.PatternMatches

open Classical
noncomputable section
namespace flatLang
open HOL backend_common mlstring
open ast (varN)

/- HOL4: op =
    Src ast$op
  (* Allocate the given number of new global variables *)
  | GlobalVarAlloc num
  (* Initialise given global variable *)
  | GlobalVarInit num
  (* Get the value of the given global variable *)
  | GlobalVarLookup num
  (* for pattern match compilation *)
  | TagLenEq num num
  | LenEq num
  | El num
  (* No-op step for a single value *)
  | Id -/
inductive op where
  | Src : ast.op → op
  | GlobalVarAlloc : Nat → op
  | GlobalVarInit : Nat → op
  | GlobalVarLookup : Nat → op
  | TagLenEq : Nat → Nat → op
  | LenEq : Nat → op
  | El : Nat → op
  | Id
  deriving Inhabited
export op (Src GlobalVarAlloc GlobalVarInit GlobalVarLookup TagLenEq LenEq El Id)

/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (Src a0) f f0 f1 f2 f3 f4 f5 v = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (GlobalVarAlloc a0) f f0 f1 f2 f3 f4 f5 v = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (GlobalVarInit a0) f f0 f1 f2 f3 f4 f5 v = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (GlobalVarLookup a0) f f0 f1 f2 f3 f4 f5 v = f2 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 v. op_CASE (TagLenEq a0 a1) f f0 f1 f2 f3 f4 f5 v = f3 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (LenEq a0) f f0 f1 f2 f3 f4 f5 v = f4 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. op_CASE (El a0) f f0 f1 f2 f3 f4 f5 v = f5 a0) ∧
  ∀f f0 f1 f2 f3 f4 f5 v. op_CASE Id f f0 f1 f2 f3 f4 f5 v = v -/
def op_CASE {α : Type} (x : op) (f : ast.op → α) (a b c : Nat → α) (d : Nat → Nat → α)
    (e g : Nat → α) (v : α) : α :=
  match x with
  | .Src o => f o
  | .GlobalVarAlloc n => a n
  | .GlobalVarInit n => b n
  | .GlobalVarLookup n => c n
  | .TagLenEq m n => d m n
  | .LenEq n => e n
  | .El n => g n
  | .Id => v

/- HOL4: (∀a0. op_size (Src a0) = 1 + op_size a0) ∧ (∀a0. op_size (GlobalVarAlloc a0) = 1 + a0) ∧
  (∀a0. op_size (GlobalVarInit a0) = 1 + a0) ∧ (∀a0. op_size (GlobalVarLookup a0) = 1 + a0) ∧
  (∀a0 a1. op_size (TagLenEq a0 a1) = 1 + (a0 + a1)) ∧ (∀a0. op_size (LenEq a0) = 1 + a0) ∧
  (∀a0. op_size (El a0) = 1 + a0) ∧ op_size Id = 0 -/
def op_size : op → Nat
  | .Src x => 1 + ast.op_size x
  | .GlobalVarAlloc n | .GlobalVarInit n | .GlobalVarLookup n | .LenEq n | .El n => 1 + n
  | .TagLenEq t n => 1 + (t + n)
  | .Id => 0

/- HOL4: Type ctor_id = ``:num`` -/
abbrev ctor_id := Nat
/- HOL4: Type type_id = ``:num option`` -/
abbrev type_id := Option Nat
/- HOL4: Type type_group_id = ``:(num # (ctor_id # num) list) option`` -/
abbrev type_group_id := Option (Nat × List (ctor_id × Nat))

/- HOL4: pat =
  | Pany
  | Pvar varN
  | Plit lit
  | Pcon ((ctor_id # type_group_id) option) (pat list)
  | Pas pat varN
  | Pref pat -/
inductive pat where
  | Pany
  | Pvar : varN → pat
  | Plit : ast.lit → pat
  | Pcon : Option (ctor_id × type_group_id) → List pat → pat
  | Pas : pat → varN → pat
  | Pref : pat → pat
  deriving Inhabited
export pat (Pany Pvar Plit Pcon Pas Pref)

/- HOL4: pat_size Pany = 0 ∧ (∀a0. pat_size (Pvar a0) = 1 + mlstring_size a0) ∧ (∀a0. pat_size (Plit a0) = 1 + lit_size a0) ∧
  (∀a0 a1.
     pat_size (Pcon a0 a1) =
     1 +
     (option_size (pair_size (λx. x) (option_size (pair_size (λx. x) (list_size (pair_size (λx. x) (λx. x)))))) a0 +
      list_size pat_size a1)) ∧ (∀a0 a1. pat_size (Pas a0 a1) = 1 + (pat_size a0 + mlstring_size a1)) ∧
  ∀a0. pat_size (Pref a0) = 1 + pat_size a0 -/
mutual
def pat_size : pat → Nat
  | .Pany => 0
  | .Pvar x => 1 + mlstring_size x
  | .Plit l => 1 + ast.lit_size l
  | .Pcon c ps => 1 + (option_size (pair_size id
      (option_size (pair_size id (list_size (pair_size id id))))) c + Aux.pats_size ps)
  | .Pas p x => 1 + (pat_size p + mlstring_size x)
  | .Pref p => 1 + pat_size p

/- HOL4: list$list_size pat_size -/
def Aux.pats_size : List pat → Nat
  | [] => 0
  | p :: ps => 1 + pat_size p + Aux.pats_size ps
end

/- HOL4: (pat_bindings Pany = []) ∧
  (pat_bindings (Pvar n) = [n]) ∧
  (pat_bindings (Plit l) = []) ∧
  (pat_bindings (Pcon _ ps) = pats_bindings ps) ∧
  (pat_bindings (Pas p i) = pat_bindings p ++ [i]) ∧
  (pat_bindings (Pref p) = pat_bindings p) ∧
  (pats_bindings [] = []) ∧
  (pats_bindings (p::ps) = pats_bindings ps ++ pat_bindings p) -/
mutual
def pat_bindings : pat → List varN
  | .Pany | .Plit _ => []
  | .Pvar n => [n]
  | .Pcon _ ps => pats_bindings ps
  | .Pas p i => pat_bindings p ++ [i]
  | .Pref p => pat_bindings p

/- HOL4: (pats_bindings [] = []) ∧
  (pats_bindings (p::ps) = pats_bindings ps ++ pat_bindings p) -/
def pats_bindings : List pat → List varN
  | [] => []
  | p :: ps => pats_bindings ps ++ pat_bindings p
end

/- HOL4: exp =
    Raise tra exp
  | Handle tra exp ((pat # exp) list)
  | Lit tra lit
  | Con tra ((ctor_id # type_id) option) (exp list)
  | Var_local tra varN
  | Fun varN varN exp
  | App tra op (exp list)
  | If tra exp exp exp
  | Mat tra exp ((pat # exp) list)
  | Let tra (varN option) exp exp
  | Letrec varN ((varN # varN # exp) list) exp
  (* evaluate the body, then consume one clock tick *)
  | Tick tra exp -/
inductive exp where
  | Raise : tra → exp → exp
  | Handle : tra → exp → List (pat × exp) → exp
  | Lit : tra → ast.lit → exp
  | Con : tra → Option (ctor_id × type_id) → List exp → exp
  | Var_local : tra → varN → exp
  | Fun : varN → varN → exp → exp
  | App : tra → op → List exp → exp
  | If : tra → exp → exp → exp → exp
  | Mat : tra → exp → List (pat × exp) → exp
  | Let : tra → Option varN → exp → exp → exp
  | Letrec : varN → List (varN × varN × exp) → exp → exp
  | Tick : tra → exp → exp
  deriving Inhabited
export exp (Raise Handle Lit Con Var_local Fun App If Mat Let Letrec Tick)

/- HOL4: bool_id = 0n -/
def bool_id : Nat := 0

/- HOL4: encode_ctor_tag (tag:num) (ty:num option) =
    case ty of
      NONE => runtime_exn_tag tag
    | SOME id => runtime_ctor_tag tag -/
def encode_ctor_tag (tag : Nat) (ty : Option Nat) :=
  match ty with
  | none => runtime_exn_tag tag
  | some _ => runtime_ctor_tag tag

/- HOL4: encode_ctor_tag tag1 ty1 = encode_ctor_tag tag2 ty2 ⇔
  tag1 = tag2 ∧ (ty1 = NONE ⇔ ty2 = NONE) -/
theorem encode_ctor_tag_eq (tag1 tag2 : ctor_id) (ty1 ty2 : type_id) :
    encode_ctor_tag tag1 ty1 = encode_ctor_tag tag2 ty2 ↔
      tag1 = tag2 ∧ (ty1 = none ↔ ty2 = none) := by
  cases ty1 <;> cases ty2 <;> simp [encode_ctor_tag, runtime_ctor_tag_eq]
  · simp [runtime_exn_tag, Nat.mul_right_inj (show 2 ≠ 0 by decide)]
  · intro h
    exact is_exn_tag_ctor tag2 (h ▸ is_exn_tag_exn tag1)
  · intro h
    exact is_exn_tag_ctor tag1 (h.symm ▸ is_exn_tag_exn tag2)

/- HOL4: is_exn_tag (encode_ctor_tag tag ty) ⇔ ty = NONE -/
theorem is_exn_tag_encode (tag : ctor_id) (ty : type_id) :
    is_exn_tag (encode_ctor_tag tag ty) ↔ ty = none := by
  cases ty <;> simp [encode_ctor_tag, is_exn_tag_ctor, is_exn_tag_exn]

/- HOL4: encode_ctor_tag 0 (SOME ty) = 0 ∧
  encode_ctor_tag 1 (SOME ty) = 1 ∧
  encode_ctor_tag 2 (SOME ty) = 2 -/
theorem encode_ctor_tag_small (ty : Nat) :
    encode_ctor_tag 0 (some ty) = 0 ∧
    encode_ctor_tag 1 (some ty) = 1 ∧
    encode_ctor_tag 2 (some ty) = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: Bool t b = Con t (SOME (backend_common$bool_to_tag b, SOME bool_id)) [] -/
def Bool (t : tra) (b : Prop) := Con t (some (bool_to_tag b, some bool_id)) []

/- HOL4: SmartIf t e p q =
    case e of
      Con _ (SOME (tag, SOME id)) [] =>
        if id = bool_id then
          if tag = backend_common$true_tag then p
          else if tag = backend_common$false_tag then q
          else If t e p q
        else If t e p q
    | _ => If t e p q -/
def SmartIf (t : tra) (e p q : exp) : exp :=
  match e with
  | .Con _ (some (tag, some i)) [] =>
      if i = bool_id then
        if tag = true_tag then p else if tag = false_tag then q else If t e p q
      else If t e p q
  | _ => If t e p q

/- HOL4: !t e p q.
    SmartIf t e p q =
      pmatch e of
        Con _ (SOME (tag, SOME id)) [] =>
          if id = bool_id then
            if tag = backend_common$true_tag then p
            else if tag = backend_common$false_tag then q
            else If t e p q
          else If t e p q
      | _ => If t e p q -/
theorem SmartIf_PMATCH :
    ∀ (t : tra) (e p q : exp),
      SmartIf t e p q =
        PMATCH e [
          PMATCH_ROW (fun (tr, tag, id) => Con tr (some (tag, some id)) []) (fun _ => True)
            (fun (_, tag, id) =>
              if id = bool_id then
                if tag = true_tag then p
                else if tag = false_tag then q
                else If t e p q
              else If t e p q),
          PMATCH_ROW (fun x => x) (fun _ => True) (fun _ => If t e p q)] := by
  intro t e p q
  have fallback : PMATCH e [PMATCH_ROW (fun x => x) (fun _ => True)
      (fun _ => If t e p q)] = If t e p q := by
    simp [PMATCH, PMATCH_ROW, option_some, PMATCH_ROW_COND, OPTION_MAP, option_CASE, I]
  rw [PMATCH, fallback]
  unfold PMATCH_ROW option_some
  split
  · rename_i h
    have he := (Classical.epsilon_spec h).1
    simp only [OPTION_MAP, option_CASE, I]
    generalize @Classical.epsilon (tra × ctor_id × Nat) _ _ = w at he ⊢
    obtain ⟨tr, tag, i⟩ := w
    dsimp at he
    subst e
    rfl
  · rename_i h
    change SmartIf t e p q = If t e p q
    unfold SmartIf
    split
    · rename_i tr tag i
      exact (h ⟨(tr, tag, i), rfl, trivial⟩).elim
    · rfl

end flatLang
