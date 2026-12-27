import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.WordToStack
import CakeML.Prelude.BackendMetadataSizes

noncomputable section
open HOL backend_common
open mlstring (mlstring_size)

namespace flatLang

mutual
/- HOL4: flatLang$exp_size
  (∀a0 a1. exp_size (Raise a0 a1) = 1 + (tra_size a0 + exp_size a1)) ∧
  (∀a0 a1 a2.
     exp_size (Handle a0 a1 a2) = 1 + (tra_size a0 + (exp_size a1 + list_size (pair_size pat_size exp_size) a2))) ∧
  (∀a0 a1. exp_size (Lit a0 a1) = 1 + (tra_size a0 + lit_size a1)) ∧
  (∀a0 a1 a2.
     exp_size (Con a0 a1 a2) =
     1 + (tra_size a0 + (option_size (pair_size (λx. x) (option_size (λx. x))) a1 + list_size exp_size a2))) ∧
  (∀a0 a1. exp_size (Var_local a0 a1) = 1 + (tra_size a0 + mlstring_size a1)) ∧
  (∀a0 a1 a2. exp_size (Fun a0 a1 a2) = 1 + (mlstring_size a0 + (mlstring_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2. exp_size (App a0 a1 a2) = 1 + (tra_size a0 + (op_size a1 + list_size exp_size a2))) ∧
  (∀a0 a1 a2 a3. exp_size (If a0 a1 a2 a3) = 1 + (tra_size a0 + (exp_size a1 + (exp_size a2 + exp_size a3)))) ∧
  (∀a0 a1 a2. exp_size (Mat a0 a1 a2) = 1 + (tra_size a0 + (exp_size a1 + list_size (pair_size pat_size exp_size) a2))) ∧
  (∀a0 a1 a2 a3.
     exp_size (Let a0 a1 a2 a3) = 1 + (tra_size a0 + (option_size mlstring_size a1 + (exp_size a2 + exp_size a3)))) ∧
  (∀a0 a1 a2.
     exp_size (Letrec a0 a1 a2) =
     1 + (mlstring_size a0 + (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1 + exp_size a2))) ∧
  ∀a0 a1. exp_size (Tick a0 a1) = 1 + (tra_size a0 + exp_size a1) -/
def exp_size : exp → Nat
  | .Raise t e | .Tick t e => 1 + (tra_size t + exp_size e)
  | .Handle t e ps | .Mat t e ps => 1 + (tra_size t + (exp_size e + Aux.branchesSize ps))
  | .Lit t l => 1 + (tra_size t + ast.lit_size l)
  | .Con t c es => 1 + (tra_size t + (option_size (pair_size id (option_size id)) c + Aux.expsSize es))
  | .Var_local t x => 1 + (tra_size t + mlstring_size x)
  | .Fun x y e => 1 + (mlstring_size x + (mlstring_size y + exp_size e))
  | .App t op es => 1 + (tra_size t + (op_size op + Aux.expsSize es))
  | .If t e a b => 1 + (tra_size t + (exp_size e + (exp_size a + exp_size b)))
  | .Let t x a b => 1 + (tra_size t + (option_size mlstring_size x + (exp_size a + exp_size b)))
  | .Letrec x fs e => 1 + (mlstring_size x + (Aux.functionsSize fs + exp_size e))

/- HOL4: list_size exp_size -/
def Aux.expsSize : List exp → Nat
  | [] => 0
  | e :: es => 1 + exp_size e + Aux.expsSize es

/- HOL4: list_size (pair_size pat_size exp_size) -/
def Aux.branchesSize : List (pat × exp) → Nat
  | [] => 0
  | (p,e) :: ps => 1 + (1 + (pat_size p + exp_size e)) + Aux.branchesSize ps

/- HOL4: list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) -/
def Aux.functionsSize : List (ast.varN × ast.varN × exp) → Nat
  | [] => 0
  | (x,y,e) :: fs =>
    1 + (1 + (mlstring_size x + (1 + (mlstring_size y + exp_size e)))) + Aux.functionsSize fs
end
end flatLang

/- HOL4: flat_pattern$config_size (config a0) = 1 + a0 -/
def flat_pattern.config_size (c : flat_pattern.config) := 1 + c.pat_heuristic

namespace source_to_flat

/- HOL4: source_to_flat$glob_info_size NoInfo = 0 ∧ (∀a0. glob_info_size (InfoLit a0) = 1 + lit_size a0) ∧
  ∀a0 a1. glob_info_size (InfoPrim a0 a1) = 1 + (a0 + op_size a1) -/
def glob_info_size : glob_info → Nat
  | .NoInfo => 0
  | .InfoLit l => 1 + ast.lit_size l
  | .InfoPrim n op => 1 + (n + ast.op_size op)

/- HOL4: source_to_flat$var_name_size (Glob a0 a1 a2) = 1 + (tra_size a0 + (a1 + glob_info_size a2)) ∧
  ∀a0 a1. var_name_size (Local a0 a1) = 1 + (tra_size a0 + mlstring_size a1) -/
def var_name_size : var_name → Nat
  | .Glob t n i => 1 + (tra_size t + (n + glob_info_size i))
  | .Local t x => 1 + (tra_size t + mlstring_size x)

/- HOL4: source_to_flat$environment_size (environment a0 a1) =
    1 +
    (namespace_size mlstring_size mlstring_size
       (pair_size (λx. x) (option_size (pair_size (λx. x) (list_size (pair_size (λx. x) (λx. x)))))) a0 +
     namespace_size mlstring_size mlstring_size var_name_size a1) -/
def environment_size (e : environment) : Nat :=
  1 + («namespace».namespace_size mlstring_size mlstring_size
         (pair_size id (option_size (pair_size id (list_size (pair_size id id))))) e.c +
       «namespace».namespace_size mlstring_size mlstring_size var_name_size e.v)

/- HOL4: source_to_flat$environment_store_size (environment_store a0 a1) =
    1 + (a0 + spt_size (spt_size environment_size) a1) -/
def environment_store_size (s : environment_store) :=
  1 + (s.next + sptree.spt_size (sptree.spt_size environment_size) s.env_gens)

/- HOL4: source_to_flat$next_indices_size (next_indices a0 a1 a2) = 1 + (a0 + (a1 + a2)) -/
def next_indices_size (n : next_indices) := 1 + (n.vidx + (n.tidx + n.eidx))

/- HOL4: source_to_flat$config_size (config a0 a1 a2 a3) =
    1 + (next_indices_size a0 + (environment_size a1 + (config_size a2 + environment_store_size a3))) -/
def config_size (c : config) :=
  1 + (next_indices_size c.next + (environment_size c.mod_env +
    (flat_pattern.config_size c.pattern_cfg + environment_store_size c.envs)))

end source_to_flat

/- HOL4: word_to_stack$config_size (config a0 a1) = 1 + (a0 + spt_size (λx. x) a1) -/
def word_to_stack.config_size (c : word_to_stack.config) :=
  1 + (c.bitmaps_length + sptree.spt_size id c.stack_frame_size)
