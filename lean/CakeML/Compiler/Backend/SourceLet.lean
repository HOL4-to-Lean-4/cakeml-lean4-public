import CakeML.Semantics.Ast

noncomputable section
open Classical
namespace source_let
open HOL ast

/- HOL4: Overload string_size = “list_size char_size”; -/
abbrev string_size := list_size char_size
/- HOL4: Definition dest_Let_def[simp]:
  dest_Let (Let opt x y) = SOME (opt,x,y) ∧
  dest_Let _ = NONE
End -/
def dest_Let : exp → Option (Option varN × exp × exp)
  | Let n x y => some (n,x,y)
  | _ => none
/- HOL4: Definition dest_Letrec_def[simp]:
  dest_Letrec (Letrec funs x) = SOME (funs, x) ∧
  dest_Letrec _ = NONE
End -/
def dest_Letrec : exp → Option (List (varN × varN × exp) × exp)
  | Letrec fs x => some (fs,x)
  | _ => none
/- HOL4: Definition lift_let_def:
  (lift_let (Dlet l p x) =
    case dest_Let x of
    | SOME (NONE,x,y) => SOME (Dlet l Pany x, Dlet l p y)
    | SOME (SOME m,x,y) => SOME (Dlet l (Pvar m) x, Dlet l p y)
    | NONE =>
        case dest_Letrec x of
        | SOME (funs,x) => SOME (Dletrec l funs, Dlet l p x)
        | NONE => NONE) ∧
  (lift_let _ = NONE)
End -/
def lift_let : dec → Option (dec × dec)
  | Dlet l p e =>
    match dest_Let e with
    | some (none,x,y) => some (Dlet l Pany x,Dlet l p y)
    | some (some n,x,y) => some (Dlet l (Pvar n) x,Dlet l p y)
    | none =>
      match dest_Letrec e with
      | some (fs,x) => some (Dletrec l fs,Dlet l p x)
      | none => none
  | _ => none

namespace Aux

private theorem lift_let_decreases {d first rest : dec}
    (h : lift_let d = some (first,rest)) : sizeOf rest < sizeOf d := by
  cases d <;> simp [lift_let] at h
  rename_i l p e
  cases e <;> simp [dest_Let, dest_Letrec] at h
  case Let n x y =>
    cases n <;> simp at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp <;> omega
  case Letrec =>
    obtain ⟨rfl,rfl⟩ := h
    simp
    omega

end Aux

/- HOL4: Definition lift_lets_def:
  lift_lets sofar d =
    case lift_let d of
    | NONE =>
        (case sofar of
        | [] => NONE
        | _ => SOME (REVERSE sofar, d))
    | SOME (d1, d2) => lift_lets (d1::sofar) d2 -/
def lift_lets (a : List dec) (d : dec) : Option (List dec × dec) :=
  match _h : lift_let d with
  | none =>
    match a with
    | [] => none
    | _ :: _ => some (a.reverse,d)
  | some (first,rest) => lift_lets (first :: a) rest
termination_by sizeOf d
decreasing_by exact Aux.lift_let_decreases _h
/- HOL4: Definition compile_decs_def:
  (compile_decs [] = []) ∧
  (compile_decs (d::ds) =
    case lift_lets [] d of
    | SOME (pre, d) => Dlocal pre [d] :: compile_decs ds
    | NONE =>
        case d of
        | Dmod mn ds1 =>
            Dmod mn (compile_decs ds1) :: compile_decs ds
        | Dlocal ds1 ds2 =>
            Dlocal (compile_decs ds1) (compile_decs ds2) :: compile_decs ds
        | _ => d :: compile_decs ds) -/
def compile_decs : List dec → List dec
  | [] => []
  | d::ds =>
    match lift_lets [] d with
    | some (ls,x) => Dlocal ls [x]::compile_decs ds
    | none =>
      match d with
      | Dmod m xs => Dmod m (compile_decs xs)::compile_decs ds
      | Dlocal xs ys => Dlocal (compile_decs xs) (compile_decs ys)::compile_decs ds
      | _ => d::compile_decs ds

/- HOL4: dest_Let z = SOME (opt,x,y) ⇔ z = Let opt x y -/
theorem dest_Let_SOME :
    ∀ z opt x y,
    dest_Let z = some (opt,x,y) ↔ z = Let opt x y := by
  intro z; cases z <;> simp [dest_Let]

/- HOL4: dest_Let z = NONE ⇔ ∀opt x y. z ≠ Let opt x y -/
theorem dest_Let_NONE :
    ∀ z,
    dest_Let z = none ↔ ∀ opt x y, z ≠ Let opt x y := by
  intro z; cases z <;> simp [dest_Let]

/- HOL4: dest_Letrec z = SOME (funs,x) ⇔ z = Letrec funs x -/
theorem dest_Letrec_SOME :
    ∀ z funs x,
    dest_Letrec z = some (funs,x) ↔ z = Letrec funs x := by
  intro z; cases z <;> simp [dest_Letrec]

/- HOL4: dest_Letrec z = NONE ⇔ ∀funs x. z ≠ Letrec funs x -/
theorem dest_Letrec_NONE :
    ∀ z,
    dest_Letrec z = none ↔ ∀ funs x, z ≠ Letrec funs x := by
  intro z; cases z <;> simp [dest_Letrec]

end source_let
