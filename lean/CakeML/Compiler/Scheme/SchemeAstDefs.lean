import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.M16Library
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.SemanticsSizes
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_ast
open HOL
open mlstring (mlstring mlstring_size)

inductive prim where | SAdd | SMul | SMinus | SEqv | CallCC | Cons | Car | Cdr | IsNull | IsPair
  deriving Inhabited

inductive lit where
  | LitPrim (_ : prim)
  | LitNum (_ : Int)
  | LitBool (_ : Prop)
  | LitNull
  deriving Inhabited

inductive exp where
  | Apply (_ : exp) (_ : List exp)
  | Lit (_ : lit)
  | Cond (_ : exp) (_ : exp) (_ : exp)
  | Ident (_ : mlstring)
  | Lambda (_ : List mlstring) (_ : Option mlstring) (_ : exp)
  | Begin (_ : List exp) (_ : exp)
  | Set (_ : mlstring) (_ : exp)
  | Letrec (_ : List (mlstring × exp)) (_ : exp)
  | Letrecstar (_ : List (mlstring × exp)) (_ : exp)
  deriving Inhabited

mutual
inductive cont where
  | ApplyK (_ : Option (val × List val)) (_ : List exp)
  | CondK (_ : exp) (_ : exp)
  | BeginK (_ : List exp) (_ : exp)
  | SetK (_ : mlstring)
  | LetinitK (_ : List (mlstring × val)) (_ : mlstring) (_ : List (mlstring × exp)) (_ : exp)
inductive val where
  | Prim (_ : prim)
  | SNum (_ : Int)
  | Wrong (_ : List char)
  | SBool (_ : Prop)
  | Proc (_ : fmap mlstring Nat) (_ : List mlstring) (_ : Option mlstring) (_ : exp)
  | Throw (_ : List (fmap mlstring Nat × cont))
  | PairP (_ : Nat)
  | Null
end
instance : Nonempty cont := by first | exact ⟨.ApplyK⟩ | exact ⟨.ApplyK Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.ApplyK Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩
instance : Nonempty val := by first | exact ⟨.Prim⟩ | exact ⟨.Prim Classical.ofNonempty⟩ | exact ⟨.Prim Classical.ofNonempty Classical.ofNonempty⟩ | exact ⟨.Prim Classical.ofNonempty Classical.ofNonempty Classical.ofNonempty⟩

/- HOL4: (∀p. lit_to_val (LitPrim p) = Prim p) ∧ (∀n. lit_to_val (LitNum n) = SNum n) ∧
  (∀b. lit_to_val (LitBool b) = SBool b) ∧ lit_to_val LitNull = Null -/
def lit_to_val : lit → val
  | lit.LitPrim p => val.Prim p
  | lit.LitNum n => val.SNum n
  | lit.LitBool b => val.SBool b
  | lit.LitNull => val.Null

/- HOL4: (∀lit env. static_scope env (Lit lit) ⇔ T) ∧
  (∀t f env c. static_scope env (Cond c t f) ⇔ static_scope env c ∧ static_scope env t ∧ static_scope env f) ∧
  (∀fn es env. static_scope env (Apply fn es) ⇔ static_scope env fn ∧ static_scope_list env es) ∧
  (∀es env e. static_scope env (Begin es e) ⇔ static_scope_list env es ∧ static_scope env e) ∧
  (∀xs env e. static_scope env (Lambda xs NONE e) ⇔ ALL_DISTINCT xs ∧ static_scope (env ∪ set xs) e) ∧
  (∀xs x env e. static_scope env (Lambda xs (SOME x) e) ⇔ ALL_DISTINCT (x::xs) ∧ static_scope (env ∪ set (x::xs)) e) ∧
  (∀env e bs.
     static_scope env (Letrec bs e) ⇔
     ALL_DISTINCT (MAP FST bs) ∧ static_scope_list (env ∪ set (MAP FST bs)) (MAP SND bs) ∧
     static_scope (env ∪ set (MAP FST bs)) e) ∧
  (∀env e bs.
     static_scope env (Letrecstar bs e) ⇔
     ALL_DISTINCT (MAP FST bs) ∧ static_scope_list (env ∪ set (MAP FST bs)) (MAP SND bs) ∧
     static_scope (env ∪ set (MAP FST bs)) e) ∧ (∀x env. static_scope env (Ident x) ⇔ env x) ∧
  (∀x env e. static_scope env (Set x e) ⇔ env x ∧ static_scope env e) ∧ (∀env. static_scope_list env [] ⇔ T) ∧
  ∀es env e. static_scope_list env (e::es) ⇔ static_scope env e ∧ static_scope_list env es -/
mutual
def static_scope : (mlstring → Prop) → exp → Prop
  | env, exp.Lit lit => True
  | env, exp.Cond c t f => static_scope env c ∧ static_scope env t ∧ static_scope env f
  | env, exp.Apply fn es => static_scope env fn ∧ static_scope_list env es
  | env, exp.Begin es e => static_scope_list env es ∧ static_scope env e
  | env, exp.Lambda xs none e => ALL_DISTINCT xs ∧ static_scope (UNION env (LIST_TO_SET xs)) e
  | env, exp.Lambda xs (some x) e =>
    ALL_DISTINCT (x :: xs) ∧ static_scope (UNION env (LIST_TO_SET (x :: xs))) e
  | env, exp.Letrec bs e =>
    ALL_DISTINCT (MAP Prod.fst bs : List mlstring) ∧
      static_scope_list (UNION env (LIST_TO_SET (MAP Prod.fst bs))) (MAP Prod.snd bs) ∧
        static_scope (UNION env (LIST_TO_SET (MAP Prod.fst bs))) e
  | env, exp.Letrecstar bs e =>
    ALL_DISTINCT (MAP Prod.fst bs : List mlstring) ∧
      static_scope_list (UNION env (LIST_TO_SET (MAP Prod.fst bs))) (MAP Prod.snd bs) ∧
        static_scope (UNION env (LIST_TO_SET (MAP Prod.fst bs))) e
  | env, exp.Ident x => env x
  | env, exp.Set x e => env x ∧ static_scope env e
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def static_scope_list : (mlstring → Prop) → List exp → Prop
  | env, [] => True
  | env, e :: es => static_scope env e ∧ static_scope_list env es
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
end

/- HOL4: ∀x. prim_size x = 0 -/
def prim_size (x : prim) : Nat := 0

/- HOL4: (∀a0. lit_size (LitPrim a0) = 1 + prim_size a0) ∧ (∀a0. lit_size (LitNum a0) = 1) ∧
  (∀a0. lit_size (LitBool a0) = 1 + bool_size a0) ∧ lit_size LitNull = 0 -/
def lit_size : lit → Nat
  | lit.LitPrim a0 => 1 + prim_size a0
  | lit.LitNum a0 => 1
  | lit.LitBool a0 => 1 + bool_size a0
  | lit.LitNull => 0

/- HOL4: (∀a0 a1. exp_size (Apply a0 a1) = 1 + (exp_size a0 + list_size exp_size a1)) ∧
  (∀a0. exp_size (Lit a0) = 1 + lit_size a0) ∧
  (∀a0 a1 a2. exp_size (Cond a0 a1 a2) = 1 + (exp_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0. exp_size (Ident a0) = 1 + mlstring_size a0) ∧
  (∀a0 a1 a2.
     exp_size (Lambda a0 a1 a2) = 1 + (list_size mlstring_size a0 + (option_size mlstring_size a1 + exp_size a2))) ∧
  (∀a0 a1. exp_size (Begin a0 a1) = 1 + (list_size exp_size a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (Set a0 a1) = 1 + (mlstring_size a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (Letrec a0 a1) = 1 + (list_size (pair_size mlstring_size exp_size) a0 + exp_size a1)) ∧
  ∀a0 a1. exp_size (Letrecstar a0 a1) = 1 + (list_size (pair_size mlstring_size exp_size) a0 + exp_size a1) -/
def exp_size : exp → Nat
  | exp.Apply a0 a1 => 1 + (exp_size a0 + list_size exp_size a1)
  | exp.Lit a0 => 1 + lit_size a0
  | exp.Cond a0 a1 a2 => 1 + (exp_size a0 + (exp_size a1 + exp_size a2))
  | exp.Ident a0 => 1 + mlstring_size a0
  | exp.Lambda a0 a1 a2 => 1 + (list_size mlstring_size a0 + (option_size mlstring_size a1 + exp_size a2))
  | exp.Begin a0 a1 => 1 + (list_size exp_size a0 + exp_size a1)
  | exp.Set a0 a1 => 1 + (mlstring_size a0 + exp_size a1)
  | exp.Letrec a0 a1 => 1 + (list_size (fun p => pair_size mlstring_size (fun _ => exp_size p.2) p) a0 + exp_size a1)
  | exp.Letrecstar a0 a1 => 1 + (list_size (fun p => pair_size mlstring_size (fun _ => exp_size p.2) p) a0 + exp_size a1)
  decreasing_by all_goals hol_decreasing

end scheme_ast
