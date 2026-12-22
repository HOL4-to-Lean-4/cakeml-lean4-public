import CakeML.Compiler.Backend.FlatLang

open Classical
noncomputable section
namespace flat_ticks
open HOL flatLang
open ast (varN)

/- HOL4: (remove_ticks_exp (Tick t e) = remove_ticks_exp e) ∧
  (remove_ticks_exp (Raise t e) = Raise t (remove_ticks_exp e)) ∧
  (remove_ticks_exp (Handle t e pes) =
     Handle t (remove_ticks_exp e) (remove_ticks_pes pes)) ∧
  (remove_ticks_exp (Lit t l) = Lit t l) ∧
  (remove_ticks_exp (Con t n es) = Con t n (remove_ticks_exps es)) ∧
  (remove_ticks_exp (Var_local t v) = Var_local t v) ∧
  (remove_ticks_exp (Fun t v e) = Fun t v (remove_ticks_exp e)) ∧
  (remove_ticks_exp (App t op es) = App t op (remove_ticks_exps es)) ∧
  (remove_ticks_exp (If t e1 e2 e3) =
     If t (remove_ticks_exp e1) (remove_ticks_exp e2) (remove_ticks_exp e3)) ∧
  (remove_ticks_exp (Mat t e pes) =
     Mat t (remove_ticks_exp e) (remove_ticks_pes pes)) ∧
  (remove_ticks_exp (Let t n e1 e2) =
     Let t n (remove_ticks_exp e1) (remove_ticks_exp e2)) ∧
  (remove_ticks_exp (Letrec t funs e) =
     Letrec t (remove_ticks_funs funs) (remove_ticks_exp e)) ∧
  (remove_ticks_exps [] = []) ∧
  (remove_ticks_exps (e::es) = remove_ticks_exp e :: remove_ticks_exps es) ∧
  (remove_ticks_pes [] = []) ∧
  (remove_ticks_pes ((p,e)::pes) = (p, remove_ticks_exp e) :: remove_ticks_pes pes) ∧
  (remove_ticks_funs [] = []) ∧
  (remove_ticks_funs ((f,x,e)::funs) =
     (f, x, remove_ticks_exp e) :: remove_ticks_funs funs) -/
mutual
def remove_ticks_exp : exp → exp
  | Tick _ e => remove_ticks_exp e
  | Raise t e => Raise t (remove_ticks_exp e)
  | Handle t e pes => Handle t (remove_ticks_exp e) (remove_ticks_pes pes)
  | Lit t l => Lit t l
  | Con t n es => Con t n (remove_ticks_exps es)
  | Var_local t x => Var_local t x
  | Fun t x e => Fun t x (remove_ticks_exp e)
  | App t o es => App t o (remove_ticks_exps es)
  | If t x y z => If t (remove_ticks_exp x) (remove_ticks_exp y) (remove_ticks_exp z)
  | Mat t e pes => Mat t (remove_ticks_exp e) (remove_ticks_pes pes)
  | Let t n x y => Let t n (remove_ticks_exp x) (remove_ticks_exp y)
  | Letrec t fs e => Letrec t (remove_ticks_funs fs) (remove_ticks_exp e)

/- HOL4: (remove_ticks_exps [] = []) ∧
  (remove_ticks_exps (e::es) = remove_ticks_exp e :: remove_ticks_exps es) -/
def remove_ticks_exps : List exp → List exp
  | [] => []
  | e :: es => remove_ticks_exp e :: remove_ticks_exps es

/- HOL4: (remove_ticks_pes [] = []) ∧
  (remove_ticks_pes ((p,e)::pes) = (p, remove_ticks_exp e) :: remove_ticks_pes pes) -/
def remove_ticks_pes : List (pat × exp) → List (pat × exp)
  | [] => []
  | (p, e) :: ps => (p, remove_ticks_exp e) :: remove_ticks_pes ps

/- HOL4: (remove_ticks_funs [] = []) ∧
  (remove_ticks_funs ((f,x,e)::funs) =
     (f, x, remove_ticks_exp e) :: remove_ticks_funs funs) -/
def remove_ticks_funs : List (varN × varN × exp) → List (varN × varN × exp)
  | [] => []
  | (f, x, e) :: fs => (f, x, remove_ticks_exp e) :: remove_ticks_funs fs
end

/- HOL4: remove_ticks_decs (ds:flatLang$exp list) = remove_ticks_exps ds -/
def remove_ticks_decs (ds : List exp) := remove_ticks_exps ds

/- HOL4: (∀es. remove_ticks_exps es = MAP remove_ticks_exp es) ∧
  (∀pes. remove_ticks_pes pes = MAP (λ(p,e). (p, remove_ticks_exp e)) pes) ∧
  (∀funs. remove_ticks_funs funs =
          MAP (λ(f,x,e). (f, x, remove_ticks_exp e)) funs) -/
theorem remove_ticks_exps_MAP :
    (∀ es, remove_ticks_exps es = MAP remove_ticks_exp es) ∧
    (∀ pes, remove_ticks_pes pes = MAP (fun (p, e) => (p, remove_ticks_exp e)) pes) ∧
    (∀ funs, remove_ticks_funs funs =
      MAP (fun (f, x, e) => (f, x, remove_ticks_exp e)) funs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro es
    induction es <;> simp_all [remove_ticks_exps, MAP]
  · intro pes
    induction pes with
    | nil => simp [remove_ticks_pes, MAP]
    | cons pe pes ih =>
      obtain ⟨p, e⟩ := pe
      simp [remove_ticks_pes, ih, MAP]
  · intro funs
    induction funs with
    | nil => simp [remove_ticks_funs, MAP]
    | cons fxe funs ih =>
      obtain ⟨f, x, e⟩ := fxe
      simp [remove_ticks_funs, ih, MAP]

end flat_ticks
