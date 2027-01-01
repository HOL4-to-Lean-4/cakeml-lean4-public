import CakeML.Candle.Standard.MlKernel.RuntimeCheck
import CakeML.Candle.Standard.Syntax.HolAxiomsSyntax
import CakeML.Candle.Standard.Monadic.HolKernelPmatch
import CakeML.Translator.MlPmatch
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MlMonadOracle
import CakeML.Characteristic.Cf
import CakeML.Characteristic.CfStore
import CakeML.Basis.BasisProg
import CakeML.Prelude.OneCase
import CakeML.Aux.M24PartC.ListMember
import CakeML.Basis.StringProgSaved
import CakeML.Aux.M24PartC.Tactic
import CakeML.Aux.MCUPartB.MonadRules

noncomputable section
open Classical
namespace Aux.M24PartC
open HOL

theorem noLeftCons {α : Type} (v k w l : List α) (a : α) (P : Prop) :
    (v = [] → k = w → v = a :: l → P) ↔ True :=
  iff_true_intro (by rintro rfl _ h; cases h)

theorem noRightCons {α : Type} (v k w l : List α) (a : α) (P : Prop) :
    (w = [] → v = k → w = a :: l → P) ↔ True :=
  iff_true_intro (by rintro rfl _ h; cases h)

theorem comparePairs {α β : Type} (c : α → α → ordering) (d : β → β → ordering)
    (a b : α) (x y : β) :
    pair_compare c d (a,x) (b,y) =
      match c a b with
      | .EQUAL => d x y
      | r => r := by
  unfold pair_compare
  cases c a b <;> rfl
end Aux.M24PartC

namespace ml_hol_kernel_funsProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep
open basisProg (basisProg_env_9)
open TextIOProg (raw_stdin_po)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/- HOL4: Type state = “:'ffi semanticPrimitives$state” -/
abbrev state := semanticPrimitives.state


/- HOL4: Definition init_type_constants_def:
  init_type_constants = [(«bool»,0); («fun»,2:num)] -/
def init_type_constants : List (mlstring × Nat) := [(mlit "bool",0),(mlit "fun",2)]



/- HOL4: Definition init_term_constants_def:
  init_term_constants = [(«=»,
    Tyapp «fun»
      [Tyvar «A»;
       Tyapp «fun»
         [Tyvar «A»;
          Tyapp «bool» []]])] -/
def init_term_constants : List (mlstring × holSyntax.type) :=
  [(mlit "=",holSyntax.Fun holKernel.aty (holSyntax.Fun holKernel.aty holSyntax.Bool))]



/- HOL4: Definition init_axioms_def:
  init_axioms = []:thm list -/
def init_axioms : List holKernel.thm := []



/- HOL4: Definition init_context_def:
  init_context = ^(rhs(concl(holSyntaxTheory.init_ctxt_def))) -/
def init_context := holSyntax.init_ctxt



/- HOL4: Definition call_type_subst_def[simp]:
  call_type_subst i ty = holKernel$type_subst i ty -/
def call_type_subst := holKernel.type_subst



/- HOL4: Definition call_frees_def[simp]:
  call_frees tm = holSyntaxExtra$frees tm -/
def call_frees := holSyntaxExtra.frees



/- HOL4: Definition call_freesin_def[simp]:
  call_freesin acc tm = freesin acc tm -/
def call_freesin := holKernel.freesin



/- HOL4: Definition call_vfree_in_def[simp]:
  call_vfree_in v tm = vfree_in v tm -/
def call_vfree_in := holSyntaxExtra.vfree_in



/- HOL4: Definition call_tyvars_def[simp]:
  call_tyvars x = holKernel$tyvars x -/
def call_tyvars := holKernel.tyvars



/- HOL4: Definition call_type_vars_in_term_def[simp]:
  call_type_vars_in_term tm = type_vars_in_term tm -/
def call_type_vars_in_term := holKernel.type_vars_in_term



/- HOL4: Definition call_variant_def[simp]:
  call_variant avoid v = variant avoid v -/
def call_variant := holSyntaxExtra.variant



/- HOL4: Definition type_compare_def:
  (type_compare t1 t2 =
     case (t1,t2) of
     | (Tyvar x1,Tyvar x2) => mlstring$compare x1 x2
     | (Tyvar x1,Tyapp _ _) => Less
     | (Tyapp x1 a1,Tyvar _) => Greater
     | (Tyapp x1 a1,Tyapp x2 a2) =>
         case mlstring$compare x1 x2 of
         | Equal => type_list_compare a1 a2
         | other => other) /\
  (type_list_compare ts1 ts2 =
     case (ts1,ts2) of
     | ([],[]) => Equal
     | ([],t2::ts2) => Less
     | (t1::ts1,[]) => Greater
     | (t1::ts1,t2::ts2) =>
         (case type_compare t1 t2 of
          | Equal => type_list_compare ts1 ts2
          | other => other)) -/
mutual
  /- HOL4: Definition type_compare_def:
  (type_compare t1 t2 =
     case (t1,t2) of
     | (Tyvar x1,Tyvar x2) => mlstring$compare x1 x2
     | (Tyvar x1,Tyapp _ _) => Less
     | (Tyapp x1 a1,Tyvar _) => Greater
     | (Tyapp x1 a1,Tyapp x2 a2) =>
         case mlstring$compare x1 x2 of
         | Equal => type_list_compare a1 a2
         | other => other) -/
def type_compare : holSyntax.type → holSyntax.type → ordering
    | .Tyvar n,.Tyvar m => mlstring.compare n m
    | .Tyvar _,_ => LESS
    | _,.Tyvar _ => GREATER
    | .Tyapp n l,.Tyapp m k =>
      match mlstring.compare n m with
      | .EQUAL => type_list_compare l k
      | r => r
  /- HOL4: 
  (type_list_compare ts1 ts2 =
     case (ts1,ts2) of
     | ([],[]) => Equal
     | ([],t2::ts2) => Less
     | (t1::ts1,[]) => Greater
     | (t1::ts1,t2::ts2) =>
         (case type_compare t1 t2 of
          | Equal => type_list_compare ts1 ts2
          | other => other)) -/
def type_list_compare : List holSyntax.type → List holSyntax.type → ordering
    | [],[] => EQUAL
    | [],_ => LESS
    | _,[] => GREATER
    | a::l,b::k =>
      match type_compare a b with
      | .EQUAL => type_list_compare l k
      | r => r
end



/- HOL4: Definition term_compare_def:
  term_compare t1 t2 =
     case (t1,t2) of
       (Var x1 ty1,Var x2 ty2) =>
         (case mlstring$compare x1 x2 of
            Less => Less
          | Equal => type_cmp ty1 ty2
          | Greater => Greater)
     | (Var x1 ty1,Const v52 v53) => Less
     | (Var x1 ty1,Comb v54 v55) => Less
     | (Var x1 ty1,Abs v56 v57) => Less
     | (Const x1' ty1',Var v66 v67) => Greater
     | (Const x1' ty1',Const x2' ty2') =>
         (case mlstring$compare x1' x2' of
            Less => Less
          | Equal => type_cmp ty1' ty2'
          | Greater => Greater)
     | (Const x1' ty1',Comb v70 v71) => Less
     | (Const x1' ty1',Abs v72 v73) => Less
     | (Comb s1 t1,Var v82 v83) => Greater
     | (Comb s1 t1,Const v84 v85) => Greater
     | (Comb s1 t1,Comb s2 t2) =>
         (case term_compare s1 s2 of
            Less => Less
          | Equal => term_compare t1 t2
          | Greater => Greater)
     | (Comb s1 t1,Abs v88 v89) => Less
     | (Abs s1' t1',Var v98 v99) => Greater
     | (Abs s1' t1',Const v100 v101) => Greater
     | (Abs s1' t1',Comb v102 v103) => Greater
     | (Abs s1' t1',Abs s2' t2') =>
         case term_compare s1' s2' of
           Less => Less
         | Equal => term_compare t1' t2'
         | Greater => Greater -/
def term_compare : holSyntax.term → holSyntax.term → ordering
  | .Var n t,.Var m u | .Const n t,.Const m u =>
    match mlstring.compare n m with
    | .EQUAL => holSyntax.type_cmp t u
    | r => r
  | .Var _ _,_ => LESS
  | _,.Var _ _ => GREATER
  | .Const _ _,_ => LESS
  | _,.Const _ _ => GREATER
  | .Comb a b,.Comb c d | .Abs a b,.Abs c d =>
    match term_compare a c with
    | .EQUAL => term_compare b d
    | r => r
  | .Comb _ _,_ => LESS
  | _,.Comb _ _ => GREATER



/- HOL4: Definition call_type_of_def[simp]:
  call_type_of tm = type_of tm -/
def call_type_of := holKernel.type_of



/- HOL4: Definition check_for_dups_def:
  check_for_dups ls cs =
    case ls of
    | [] => st_ex_return ()
    | (x::xs) => if MEMBER x cs then
                   raise_Failure
                      («add_constants: » ^ x ^
                       « appears twice or has already been declared»)
                 else check_for_dups xs (x::cs) -/
def check_for_dups : List mlstring → List mlstring → holKernel.M Unit
  | [],_ => ml_monadBase.st_ex_return ()
  | x::xs,cs =>
    if ml_translator.MEMBER x cs then
      holKernel.raise_Failure (strcat (strcat (mlit "add_constants: ") x)
        (mlit " appears twice or has already been declared"))
    else check_for_dups xs (x::cs)



/- HOL4: Definition call_new_type_def[simp]:
  call_new_type (n:mlstring, arity:int) =
    if 0 ≤ arity then new_type (n, Num (ABS arity))
    else raise_Failure «negative arity» -/
def call_new_type (p : mlstring × Int) : holKernel.M Unit :=
  if 0 ≤ p.2 then holKernel.new_type (p.1,p.2.natAbs)
  else holKernel.raise_Failure (mlit "negative arity")

/- HOL4: (∀m. TYPE_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 41 0)) [STRING_v m]) ∧
  (∀m l. TYPE_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 41 1)) [STRING_v m; TYPE_v_aux_1 l]) ∧
  TYPE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. TYPE_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [TYPE_v h; TYPE_v_aux_1 t] -/
def TYPE_v : holSyntax.type → v
  | .Tyvar n => Conv (some (TypeStamp (mlit "Tyvar") 41 0)) [STRING_v n]
  | .Tyapp n l =>
    Conv (some (TypeStamp (mlit "Tyapp") 41 1)) [STRING_v n,LIST_v id (l.map TYPE_v)]

/- HOL4: (∀m. TYPE_v (Tyvar m) = Conv (SOME (TypeStamp «Tyvar» 41 0)) [STRING_v m]) ∧
  (∀m l. TYPE_v (Tyapp m l) = Conv (SOME (TypeStamp «Tyapp» 41 1)) [STRING_v m; TYPE_v_aux_1 l]) ∧
  TYPE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. TYPE_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [TYPE_v h; TYPE_v_aux_1 t] -/
def TYPE_v_aux_1 := LIST_v TYPE_v

/- HOL4: (∀x_1_x1_1_ v.
     TYPE_TYPE (Tyvar x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 41 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    TYPE_TYPE (Tyapp x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tyapp» 41 1)) [v1_1; v1_2] ∧ STRING_TYPE x_3_x2_1_ v1_1 ∧
      LIST_TYPE TYPE_TYPE x_2_x2_2_ v1_2 -/
def TYPE_TYPE (t : holSyntax.type) (u : v) := u = TYPE_v t

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     TERM_TYPE (Var x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Var» 42 0)) [v4_1; v4_2] ∧ STRING_TYPE x_2_x1_1_ v4_1 ∧ TYPE_TYPE x_1_x1_2_ v4_2) ∧
  (∀x_4_x2_1_ x_3_x2_2_ v.
     TERM_TYPE (Const x_4_x2_1_ x_3_x2_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Const» 42 1)) [v3_1; v3_2] ∧ STRING_TYPE x_4_x2_1_ v3_1 ∧ TYPE_TYPE x_3_x2_2_ v3_2) ∧
  (∀x_6_x3_1_ x_5_x3_2_ v.
     TERM_TYPE (Comb x_6_x3_1_ x_5_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Comb» 42 2)) [v2_1; v2_2] ∧ TERM_TYPE x_6_x3_1_ v2_1 ∧ TERM_TYPE x_5_x3_2_ v2_2) ∧
  ∀x_8_x4_1_ x_7_x4_2_ v.
    TERM_TYPE (Abs x_8_x4_1_ x_7_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abs» 42 3)) [v1_1; v1_2] ∧ TERM_TYPE x_8_x4_1_ v1_1 ∧ TERM_TYPE x_7_x4_2_ v1_2 -/
def TERM_TYPE : holSyntax.term → v → Prop
  | .Var a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Var") 42 0)) [b0,b1] ∧ STRING_TYPE a0 b0 ∧ TYPE_TYPE a1 b1
  | .Const a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Const") 42 1)) [b0,b1] ∧ STRING_TYPE a0 b0 ∧ TYPE_TYPE a1 b1
  | .Comb a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Comb") 42 2)) [b0,b1] ∧ TERM_TYPE a0 b0 ∧ TERM_TYPE a1 b1
  | .Abs a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Abs") 42 3)) [b0,b1] ∧ TERM_TYPE a0 b0 ∧ TERM_TYPE a1 b1

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    THM_TYPE (Sequent x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Sequent» 43 0)) [v1_1; v1_2] ∧ LIST_TYPE TERM_TYPE x_2_x1_1_ v1_1 ∧
      TERM_TYPE x_1_x1_2_ v1_2 -/
def THM_TYPE : holKernel.thm → v → Prop
  | .Sequent a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Sequent") 43 0)) [b0,b1] ∧ LIST_TYPE TERM_TYPE a0 b0 ∧ TERM_TYPE a1 b1

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     UPDATE_TYPE (ConstSpec x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Constspec» 44 0)) [v5_1; v5_2] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE TERM_TYPE) x_2_x1_1_ v5_1 ∧ TERM_TYPE x_1_x1_2_ v5_2) ∧
  (∀x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_ v.
     UPDATE_TYPE (TypeDefn x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4.
       v = Conv (SOME (TypeStamp «Typedefn» 44 1)) [v4_1; v4_2; v4_3; v4_4] ∧ STRING_TYPE x_6_x2_1_ v4_1 ∧
       TERM_TYPE x_5_x2_2_ v4_2 ∧ STRING_TYPE x_4_x2_3_ v4_3 ∧ STRING_TYPE x_3_x2_4_ v4_4) ∧
  (∀x_8_x3_1_ x_7_x3_2_ v.
     UPDATE_TYPE (NewType x_8_x3_1_ x_7_x3_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Newtype» 44 2)) [v3_1; v3_2] ∧ STRING_TYPE x_8_x3_1_ v3_1 ∧ NUM x_7_x3_2_ v3_2) ∧
  (∀x_10_x4_1_ x_9_x4_2_ v.
     UPDATE_TYPE (NewConst x_10_x4_1_ x_9_x4_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Newconst» 44 3)) [v2_1; v2_2] ∧ STRING_TYPE x_10_x4_1_ v2_1 ∧ TYPE_TYPE x_9_x4_2_ v2_2) ∧
  ∀x_11_x5_1_ v.
    UPDATE_TYPE (NewAxiom x_11_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Newaxiom» 44 4)) [v1_1] ∧ TERM_TYPE x_11_x5_1_ v1_1 -/
def UPDATE_TYPE : holSyntax.update → v → Prop
  | .ConstSpec a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Constspec") 44 0)) [b0,b1] ∧ LIST_TYPE (PAIR_TYPE STRING_TYPE TERM_TYPE) a0 b0 ∧ TERM_TYPE a1 b1
  | .TypeDefn a0 a1 a2 a3, u => ∃ b0 b1 b2 b3, u = Conv (some (TypeStamp (mlit "Typedefn") 44 1)) [b0,b1,b2,b3] ∧ STRING_TYPE a0 b0 ∧ TERM_TYPE a1 b1 ∧ STRING_TYPE a2 b2 ∧ STRING_TYPE a3 b3
  | .NewType a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Newtype") 44 2)) [b0,b1] ∧ STRING_TYPE a0 b0 ∧ NUM a1 b1
  | .NewConst a0 a1, u => ∃ b0 b1, u = Conv (some (TypeStamp (mlit "Newconst") 44 3)) [b0,b1] ∧ STRING_TYPE a0 b0 ∧ TYPE_TYPE a1 b1
  | .NewAxiom a0, u => ∃ b0, u = Conv (some (TypeStamp (mlit "Newaxiom") 44 4)) [b0] ∧ TERM_TYPE a0 b0

/- HOL4: (∀x_1_x1_1_ v.
     HOL_EXN_TYPE (Failure x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (ExnStamp 11)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    HOL_EXN_TYPE (Clash x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (ExnStamp 12)) [v1_1] ∧ TERM_TYPE x_2_x2_1_ v1_1 -/
def HOL_EXN_TYPE : holKernel.hol_exn → v → Prop
  | .Failure a0, u => ∃ b0, u = Conv (some (ExnStamp 11)) [b0] ∧ STRING_TYPE a0 b0
  | .Clash a0, u => ∃ b0, u = Conv (some (ExnStamp 12)) [b0] ∧ TERM_TYPE a0 b0

/- HOL4: LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) init_type_constants init_type_constants_v -/
def init_type_constants_v : v := LIST_v (PAIR_v STRING_v NUM_v) init_type_constants
/- HOL4: ∀po. init_type_constants_refs po = [] -/
def init_type_constants_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$init_type_constants_po -/
opaque init_type_constants_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) init_term_constants init_term_constants_v -/
def init_term_constants_v : v := LIST_v (PAIR_v STRING_v TYPE_v) init_term_constants
/- HOL4: ∀po. init_term_constants_refs po = [] -/
def init_term_constants_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$init_term_constants_po -/
opaque init_term_constants_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: LIST_TYPE THM_TYPE init_axioms init_axioms_v -/
def init_axioms_v : v := Conv (some (TypeStamp (mlit "[]") 1 0)) []
/- HOL4: ∀po. init_axioms_refs po = [] -/
def init_axioms_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$init_axioms_po -/
opaque init_axioms_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: LIST_TYPE UPDATE_TYPE init_context init_context_v -/
def init_context_v : v := LIST_v id
    [Conv (some (TypeStamp (mlit "Newconst") 44 3)) [STRING_v (mlit "="),
       TYPE_v (holSyntax.Fun holKernel.aty (holSyntax.Fun holKernel.aty holSyntax.Bool))],
     Conv (some (TypeStamp (mlit "Newtype") 44 2)) [STRING_v (mlit "bool"),NUM_v 0],
     Conv (some (TypeStamp (mlit "Newtype") 44 2)) [STRING_v (mlit "fun"),NUM_v 2]]
/- HOL4: ∀po. init_context_refs po = [] -/
def init_context_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$init_context_po, without a saved equation; the theorem about the theory's code that HOL4 saves allows only the identity -/
def init_context_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: TYPE_TYPE aty aty_v -/
def aty_v : v := TYPE_v holKernel.aty
/- HOL4: ∀po. aty_refs po = [] -/
def aty_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$aty_po -/
opaque aty_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: TYPE_TYPE bty bty_v -/
def bty_v : v := TYPE_v holKernel.bty
/- HOL4: ∀po. bty_refs po = [] -/
def bty_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po)) -/
def bty_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: TYPE_TYPE bool_ty bool_ty_v -/
def bool_ty_v : v := TYPE_v holKernel.bool_ty
/- HOL4: ∀po. bool_ty_refs po = [] -/
def bool_ty_refs (_ : Nat → Nat → Prop) : store v := []
/- HOL4: ml_hol_kernel_funsProg$bool_ty_po -/
opaque bool_ty_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po

/- HOL4: the_type_constants = Loc T 2 -/
def the_type_constants := Loc True 2
/- HOL4: the_term_constants = Loc T 3 -/
def the_term_constants := Loc True 3
/- HOL4: the_axioms = Loc T 4 -/
def the_axioms := Loc True 4
/- HOL4: the_context = Loc T 5 -/
def the_context := Loc True 5

/- HOL4: HOL_STORE =
  (λstate.
     REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants state.the_type_constants *
     REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants state.the_term_constants *
     REF_REL (LIST_TYPE THM_TYPE) the_axioms state.the_axioms *
     REF_REL (LIST_TYPE UPDATE_TYPE) the_context state.the_context) -/
def HOL_STORE (s : holKernel.hol_refs) :=
  STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants)
    (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants)
      (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms)
        (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_9 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v]; ffi := ffi; next_type_stamp := 45;
      next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_axioms_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_9 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_axioms_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_8 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v]; ffi := ffi; next_type_stamp := 45;
      next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_term_constants_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_8 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_term_constants_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_7 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v]; ffi := ffi; next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE;
      ptr_eq_oracle := init_term_constants_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_7 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_term_constants_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v]; ffi := ffi; next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE;
      ptr_eq_oracle := init_type_constants_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_type_constants_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE;
      ptr_eq_oracle := init_type_constants_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_type_constants_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_3 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 44; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 44, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 44; next_exn_stamp := 12; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 44, next_exn_stamp := 12, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_15 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := bty_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_15 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := bty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_14 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := aty_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_14 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := aty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_13 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := bool_ty_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_13 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := bool_ty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_12 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_context_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_12 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_context_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_11 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v]; ffi := ffi; next_type_stamp := 45;
      next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_context_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_11 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_context_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_10 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v]; ffi := ffi; next_type_stamp := 45;
      next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_axioms_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_10 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_axioms_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 44; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 44, next_exn_stamp := 11, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 43; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 43, next_exn_stamp := 11, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ∀ffi po.
    ml_hol_kernel_funsProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 42; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def ml_hol_kernel_funsProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))],
    ffi := x.1, next_type_stamp := 42, next_exn_stamp := 11, eval_state := none,
    ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ml_hol_kernel_funsProg_env_77 = write «bool_ty» bool_ty_v empty_env -/
def ml_hol_kernel_funsProg_env_77 : sem_env v :=
  write (mlit "bool_ty") bool_ty_v empty_env

/- HOL4: ml_hol_kernel_funsProg_env_5 = write «init_type_constants» init_type_constants_v empty_env -/
def ml_hol_kernel_funsProg_env_5 : sem_env v :=
  write (mlit "init_type_constants") init_type_constants_v empty_env

/- HOL4: ml_hol_kernel_funsProg_env =
  write_cons «Tyapp» (2,TypeStamp «Tyapp» 41 1) (write_cons «Tyvar» (1,TypeStamp «Tyvar» 41 0) basisProg_env_9) -/
def ml_hol_kernel_funsProg_env : sem_env v :=
  write_cons (mlit "Tyapp") (2,TypeStamp (mlit "Tyapp") 41 1) (write_cons (mlit "Tyvar") (1,TypeStamp (mlit "Tyvar") 41 0) basisProg_env_9)

/- HOL4: ml_hol_kernel_funsProg_env_6 = write «the_type_constants» the_type_constants ml_hol_kernel_funsProg_env_5 -/
def ml_hol_kernel_funsProg_env_6 : sem_env v :=
  write (mlit "the_type_constants") the_type_constants ml_hol_kernel_funsProg_env_5

/- HOL4: ml_hol_kernel_funsProg_env_0 =
  write_cons «Abs» (2,TypeStamp «Abs» 42 3)
    (write_cons «Comb» (2,TypeStamp «Comb» 42 2)
       (write_cons «Const» (2,TypeStamp «Const» 42 1)
          (write_cons «Var» (2,TypeStamp «Var» 42 0) ml_hol_kernel_funsProg_env))) -/
def ml_hol_kernel_funsProg_env_0 : sem_env v :=
  write_cons (mlit "Abs") (2,TypeStamp (mlit "Abs") 42 3)
      (write_cons (mlit "Comb") (2,TypeStamp (mlit "Comb") 42 2)
         (write_cons (mlit "Const") (2,TypeStamp (mlit "Const") 42 1)
            (write_cons (mlit "Var") (2,TypeStamp (mlit "Var") 42 0) ml_hol_kernel_funsProg_env)))

/- HOL4: ml_hol_kernel_funsProg_env_7 = write «init_term_constants» init_term_constants_v ml_hol_kernel_funsProg_env_6 -/
def ml_hol_kernel_funsProg_env_7 : sem_env v :=
  write (mlit "init_term_constants") init_term_constants_v ml_hol_kernel_funsProg_env_6

/- HOL4: ml_hol_kernel_funsProg_env_1 = write_cons «Sequent» (2,TypeStamp «Sequent» 43 0) ml_hol_kernel_funsProg_env_0 -/
def ml_hol_kernel_funsProg_env_1 : sem_env v :=
  write_cons (mlit "Sequent") (2,TypeStamp (mlit "Sequent") 43 0) ml_hol_kernel_funsProg_env_0

/- HOL4: ml_hol_kernel_funsProg_env_8 = write «the_term_constants» the_term_constants ml_hol_kernel_funsProg_env_7 -/
def ml_hol_kernel_funsProg_env_8 : sem_env v :=
  write (mlit "the_term_constants") the_term_constants ml_hol_kernel_funsProg_env_7

/- HOL4: ml_hol_kernel_funsProg_env_2 =
  write_cons «Failure» (LENGTH [Atapp [] (Short «string»)],ExnStamp 11) ml_hol_kernel_funsProg_env_1 -/
def ml_hol_kernel_funsProg_env_2 : sem_env v :=
  write_cons (mlit "Failure") (LENGTH [Atapp [] («namespace».Short (mlit "string"))],ExnStamp 11) ml_hol_kernel_funsProg_env_1

/- HOL4: ml_hol_kernel_funsProg_env_9 = write «init_axioms» init_axioms_v ml_hol_kernel_funsProg_env_8 -/
def ml_hol_kernel_funsProg_env_9 : sem_env v :=
  write (mlit "init_axioms") init_axioms_v ml_hol_kernel_funsProg_env_8

/- HOL4: ml_hol_kernel_funsProg_env_3 =
  write_cons «Clash» (LENGTH [Atapp [] (Short «term»)],ExnStamp 12) ml_hol_kernel_funsProg_env_2 -/
def ml_hol_kernel_funsProg_env_3 : sem_env v :=
  write_cons (mlit "Clash") (LENGTH [Atapp [] («namespace».Short (mlit "term"))],ExnStamp 12) ml_hol_kernel_funsProg_env_2

/- HOL4: ml_hol_kernel_funsProg_env_10 = write «the_axioms» the_axioms ml_hol_kernel_funsProg_env_9 -/
def ml_hol_kernel_funsProg_env_10 : sem_env v :=
  write (mlit "the_axioms") the_axioms ml_hol_kernel_funsProg_env_9

/- HOL4: ml_hol_kernel_funsProg_env_4 =
  write_cons «Newaxiom» (1,TypeStamp «Newaxiom» 44 4)
    (write_cons «Newconst» (2,TypeStamp «Newconst» 44 3)
       (write_cons «Newtype» (2,TypeStamp «Newtype» 44 2)
          (write_cons «Typedefn» (4,TypeStamp «Typedefn» 44 1)
             (write_cons «Constspec» (2,TypeStamp «Constspec» 44 0) ml_hol_kernel_funsProg_env_3)))) -/
def ml_hol_kernel_funsProg_env_4 : sem_env v :=
  write_cons (mlit "Newaxiom") (1,TypeStamp (mlit "Newaxiom") 44 4)
      (write_cons (mlit "Newconst") (2,TypeStamp (mlit "Newconst") 44 3)
         (write_cons (mlit "Newtype") (2,TypeStamp (mlit "Newtype") 44 2)
            (write_cons (mlit "Typedefn") (4,TypeStamp (mlit "Typedefn") 44 1)
               (write_cons (mlit "Constspec") (2,TypeStamp (mlit "Constspec") 44 0) ml_hol_kernel_funsProg_env_3))))

/- HOL4: ml_hol_kernel_funsProg_env_11 = write «init_context» init_context_v ml_hol_kernel_funsProg_env_10 -/
def ml_hol_kernel_funsProg_env_11 : sem_env v :=
  write (mlit "init_context") init_context_v ml_hol_kernel_funsProg_env_10

/- HOL4: ml_hol_kernel_funsProg_env_12 = write «the_context» the_context ml_hol_kernel_funsProg_env_11 -/
def ml_hol_kernel_funsProg_env_12 : sem_env v :=
  write (mlit "the_context") the_context ml_hol_kernel_funsProg_env_11

/- HOL4: string_lt_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_12 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    [(«string_lt»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Log Orelse (App (Test (Compare Lt) CharT) [Var (Short «v2»); Var (Short «v4»)])
                   (Log Andalso (App (Test Equal CharT) [Var (Short «v2»); Var (Short «v4»)])
                      (App Opapp [App Opapp [Var (Short «string_lt»); Var (Short «v1»)]; Var (Short «v3»)])))])]))]
    «string_lt» -/
def string_lt_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_12 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      [((mlit "string_lt"),(mlit "v5"),
        Fun (mlit "v6")
          (Mat (ast.Ident («namespace».Short (mlit "v6")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
               Mat (ast.Ident («namespace».Short (mlit "v5")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                   Log Orelse (App (Test (Compare ast.Lt) CharT) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v4"))])
                     (Log Andalso (App (Test ast.Equal CharT) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v4"))])
                        (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "string_lt")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v3"))])))])]))]
      (mlit "string_lt")

/- HOL4: ml_hol_kernel_funsProg_env_13 = write «string_lt» string_lt_v ml_hol_kernel_funsProg_env_12 -/
def ml_hol_kernel_funsProg_env_13 : sem_env v :=
  write (mlit "string_lt") string_lt_v ml_hol_kernel_funsProg_env_12

/- HOL4: string_le_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_13 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v1»
    (Fun «v2»
       (Log Orelse (App Equality [Var (Short «v1»); Var (Short «v2»)])
          (App Opapp [App Opapp [Var (Short «string_lt»); Var (Short «v1»)]; Var (Short «v2»)]))) -/
def string_le_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_13 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v1")
      (Fun (mlit "v2")
         (Log Orelse (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v2"))])
            (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "string_lt")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))])))

/- HOL4: ml_hol_kernel_funsProg_env_14 = write «string_le» string_le_v ml_hol_kernel_funsProg_env_13 -/
def ml_hol_kernel_funsProg_env_14 : sem_env v :=
  write (mlit "string_le") string_le_v ml_hol_kernel_funsProg_env_13

/- HOL4: to_of_linearorder_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_14 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v1»
    (Fun «v2»
       (Fun «v3»
          (If (App Equality [Var (Short «v2»); Var (Short «v3»)]) (Con (SOME (Short «Equal»)) [])
             (If (App Opapp [App Opapp [Var (Short «v1»); Var (Short «v2»)]; Var (Short «v3»)])
                (Con (SOME (Short «Less»)) []) (Con (SOME (Short «Greater»)) []))))) -/
def to_of_linearorder_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_14 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v1")
      (Fun (mlit "v2")
         (Fun (mlit "v3")
            (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v3"))]) (Con (some («namespace».Short (mlit "Equal"))) [])
               (If (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v3"))])
                  (Con (some («namespace».Short (mlit "Less"))) []) (Con (some («namespace».Short (mlit "Greater"))) [])))))

/- HOL4: ml_hol_kernel_funsProg_env_15 = write «to_of_linearorder» to_of_linearorder_v ml_hol_kernel_funsProg_env_14 -/
def ml_hol_kernel_funsProg_env_15 : sem_env v :=
  write (mlit "to_of_linearorder") to_of_linearorder_v ml_hol_kernel_funsProg_env_14

/- HOL4: subset_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_15 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v2»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «all»));
              Fun «v1» (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)]; Var (Short «v3»)])];
           Var (Short «v2»)])) -/
def subset_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_15 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v2")
      (Fun (mlit "v3")
         (App Opapp
            [App Opapp
               [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "all"))),
                Fun (mlit "v1") (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "member"))), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v3"))])],
             ast.Ident («namespace».Short (mlit "v2"))]))

/- HOL4: ml_hol_kernel_funsProg_env_16 = write «subset» subset_v ml_hol_kernel_funsProg_env_15 -/
def ml_hol_kernel_funsProg_env_16 : sem_env v :=
  write (mlit "subset") subset_v ml_hol_kernel_funsProg_env_15

/- HOL4: subtract_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_16 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v2»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «filter»));
              Fun «v1»
                (App (Arith Not BoolT)
                   [App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)]; Var (Short «v3»)]])];
           Var (Short «v2»)])) -/
def subtract_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_16 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v2")
      (Fun (mlit "v3")
         (App Opapp
            [App Opapp
               [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "filter"))),
                Fun (mlit "v1")
                  (App (Arith ast.Not BoolT)
                     [App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "member"))), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v3"))]])],
             ast.Ident («namespace».Short (mlit "v2"))]))

/- HOL4: ml_hol_kernel_funsProg_env_17 = write «subtract» subtract_v ml_hol_kernel_funsProg_env_16 -/
def ml_hol_kernel_funsProg_env_17 : sem_env v :=
  write (mlit "subtract") subtract_v ml_hol_kernel_funsProg_env_16

/- HOL4: insert_1_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_17 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v2»
    (Fun «v1»
       (If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)]; Var (Short «v1»)])
          (Var (Short «v1»)) (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]))) -/
def insert_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_17 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v2")
      (Fun (mlit "v1")
         (If (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "member"))), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v1"))])
            (ast.Ident («namespace».Short (mlit "v1"))) (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))])))

/- HOL4: ml_hol_kernel_funsProg_env_18 = write «insert_1» insert_1_v ml_hol_kernel_funsProg_env_17 -/
def ml_hol_kernel_funsProg_env_18 : sem_env v :=
  write (mlit "insert_1") insert_1_v ml_hol_kernel_funsProg_env_17

/- HOL4: itlist_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_18 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    [(«itlist»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [Var (Short «v4»); Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «itlist»); Var (Short «v4»)]; Var (Short «v1»)];
                      Var (Short «v3»)]])])))] «itlist» -/
def itlist_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_18 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      [((mlit "itlist"),(mlit "v4"),
        Fun (mlit "v5")
          (Fun (mlit "v3")
             (Mat (ast.Ident («namespace».Short (mlit "v5")))
                [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v3"))),
                 (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                  App Opapp
                    [App Opapp [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v2"))],
                     App Opapp
                       [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "itlist")), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v1"))],
                        ast.Ident («namespace».Short (mlit "v3"))]])])))] (mlit "itlist")

/- HOL4: ml_hol_kernel_funsProg_env_19 = write «itlist» itlist_v ml_hol_kernel_funsProg_env_18 -/
def ml_hol_kernel_funsProg_env_19 : sem_env v :=
  write (mlit "itlist") itlist_v ml_hol_kernel_funsProg_env_18

/- HOL4: union_1_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_19 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «itlist»); Var (Short «insert_1»)]; Var (Short «v1»)]; Var (Short «v2»)])) -/
def union_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_19 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))
      (mlit "v1")
      (Fun (mlit "v2")
         (App Opapp
            [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "itlist")), ast.Ident («namespace».Short (mlit "insert_1"))], ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))]))

/- HOL4: ml_hol_kernel_funsProg_env_20 = write «union_1» union_1_v ml_hol_kernel_funsProg_env_19 -/
def ml_hol_kernel_funsProg_env_20 : sem_env v :=
  write (mlit "union_1") union_1_v ml_hol_kernel_funsProg_env_19

/- HOL4: mk_vartype_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
    «v1» (Let NONE (Assert (Var (Short «v1»)) (PrimA StrT)) (Con (SOME (Short «Tyvar»)) [Var (Short «v1»)])) -/
def mk_vartype_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
      (mlit "v1") (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (PrimA StrT)) (Con (some («namespace».Short (mlit "Tyvar"))) [ast.Ident («namespace».Short (mlit "v1"))]))

/- HOL4: ml_hol_kernel_funsProg_env_21 = write «mk_vartype» mk_vartype_v empty_env -/
def ml_hol_kernel_funsProg_env_21 : sem_env v :=
  write (mlit "mk_vartype") mk_vartype_v empty_env

/- HOL4: is_type_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_21
       (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
    «v4»
    (Let NONE (Assert (Var (Short «v4»)) (ConsA (Short «Tyvar»)))
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Tyapp»)) [Pvar «v3»; Pvar «v2»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_type_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_21
         (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
      (mlit "v4")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v4"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (Mat (ast.Ident («namespace».Short (mlit "v4")))
            [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_22 = write «is_type» is_type_v ml_hol_kernel_funsProg_env_21 -/
def ml_hol_kernel_funsProg_env_22 : sem_env v :=
  write (mlit "is_type") is_type_v ml_hol_kernel_funsProg_env_21

/- HOL4: is_vartype_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_22
       (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
    «v4»
    (Let NONE (Assert (Var (Short «v4»)) (ConsA (Short «Tyvar»)))
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Tyapp»)) [Pvar «v3»; Pvar «v2»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_vartype_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_22
         (merge_env ml_hol_kernel_funsProg_env_20 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))
      (mlit "v4")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v4"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (Mat (ast.Ident («namespace».Short (mlit "v4")))
            [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],
              App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_23 = write «is_vartype» is_vartype_v ml_hol_kernel_funsProg_env_22 -/
def ml_hol_kernel_funsProg_env_23 : sem_env v :=
  write (mlit "is_vartype") is_vartype_v ml_hol_kernel_funsProg_env_22

/- HOL4: rev_assocd_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_23
          (merge_env ml_hol_kernel_funsProg_env_20
             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))
    [(«rev_assocd»,«v5»,
      Fun «v7»
        (Fun «v6»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Equality [Var (Short «v1»); Var (Short «v5»)]) (Var (Short «v2»))
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v5»)]; Var (Short «v3»)];
                          Var (Short «v6»)]))])])))] «rev_assocd» -/
def rev_assocd_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_23
            (merge_env ml_hol_kernel_funsProg_env_20
               (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))
      [((mlit "rev_assocd"),(mlit "v5"),
        Fun (mlit "v7")
          (Fun (mlit "v6")
             (Mat (ast.Ident («namespace».Short (mlit "v7")))
                [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v6"))),
                 (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
                  Mat (ast.Ident («namespace».Short (mlit "v4")))
                    [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                      If (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v5"))]) (ast.Ident («namespace».Short (mlit "v2")))
                        (App Opapp
                           [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "rev_assocd")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))],
                            ast.Ident («namespace».Short (mlit "v6"))]))])])))] (mlit "rev_assocd")

/- HOL4: ml_hol_kernel_funsProg_env_24 = write «rev_assocd» rev_assocd_v empty_env -/
def ml_hol_kernel_funsProg_env_24 : sem_env v :=
  write (mlit "rev_assocd") rev_assocd_v empty_env

/- HOL4: type_subst_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_24
       (merge_env ml_hol_kernel_funsProg_env_23
          (merge_env ml_hol_kernel_funsProg_env_20
             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))
    [(«type_subst_aux»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v7»)]; Var (Short «v6»)]; Var (Short «v7»)]);
            (Pcon (SOME (Short «Tyapp»)) [Pvar «v5»; Pvar «v4»],
             Let (SOME «v2»)
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v3»
                        (App Opapp [App Opapp [Var (Short «type_subst_aux»); Var (Short «v6»)]; Var (Short «v3»)])];
                   Var (Short «v4»)])
               (If (App Equality [Var (Short «v2»); Var (Short «v4»)]) (Var (Short «v7»))
                  (Con (SOME (Short «Tyapp»)) [Var (Short «v5»); Var (Short «v2»)])))]))] «type_subst_aux» -/
def type_subst_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_24
         (merge_env ml_hol_kernel_funsProg_env_23
            (merge_env ml_hol_kernel_funsProg_env_20
               (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))
      [((mlit "type_subst_aux"),(mlit "v6"),
        Fun (mlit "v7")
          (Mat (ast.Ident («namespace».Short (mlit "v7")))
             [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],
               App Opapp
                 [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "rev_assocd")), ast.Ident («namespace».Short (mlit "v7"))], ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v7"))]),
              (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v5"), Pvar (mlit "v4")],
               Let (some (mlit "v2"))
                 (App Opapp
                    [App Opapp
                       [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                        Fun (mlit "v3")
                          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_subst_aux")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v3"))])],
                     ast.Ident («namespace».Short (mlit "v4"))])
                 (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v4"))]) (ast.Ident («namespace».Short (mlit "v7")))
                    (Con (some («namespace».Short (mlit "Tyapp"))) [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v2"))])))]))] (mlit "type_subst_aux")

/- HOL4: ml_hol_kernel_funsProg_env_25 = write «type_subst_aux» type_subst_v ml_hol_kernel_funsProg_env_24 -/
def ml_hol_kernel_funsProg_env_25 : sem_env v :=
  write (mlit "type_subst_aux") type_subst_v ml_hol_kernel_funsProg_env_24

/- HOL4: call_type_subst_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_25
          (merge_env ml_hol_kernel_funsProg_env_23
             (merge_env ml_hol_kernel_funsProg_env_20
                (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))) «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)])))
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Tyvar»)))
             (App Opapp [App Opapp [Var (Short «type_subst_aux»); Var (Short «v1»)]; Var (Short «v2»)])))) -/
def call_type_subst_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_25
            (merge_env ml_hol_kernel_funsProg_env_23
               (merge_env ml_hol_kernel_funsProg_env_20
                  (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))) (mlit "v1")
      (Fun (mlit "v2")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Tyvar")), ConsA («namespace».Short (mlit "Tyvar"))])))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Tyvar"))))
               (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_subst_aux")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))]))))

/- HOL4: ml_hol_kernel_funsProg_env_26 = write «type_subst» call_type_subst_v empty_env -/
def ml_hol_kernel_funsProg_env_26 : sem_env v :=
  write (mlit "type_subst") call_type_subst_v empty_env

/- HOL4: alphavars_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_26
          (merge_env ml_hol_kernel_funsProg_env_25
             (merge_env ml_hol_kernel_funsProg_env_23
                (merge_env ml_hol_kernel_funsProg_env_20
                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))
    [(«alphavars»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],App Equality [Var (Short «v6»); Var (Short «v7»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Equality [Var (Short «v2»); Var (Short «v6»)])
                      (App Equality [Var (Short «v1»); Var (Short «v7»)])
                      (If (App Equality [Var (Short «v1»); Var (Short «v7»)])
                         (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «alphavars»); Var (Short «v3»)]; Var (Short «v6»)];
                             Var (Short «v7»)])))])])))] «alphavars» -/
def alphavars_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_26
            (merge_env ml_hol_kernel_funsProg_env_25
               (merge_env ml_hol_kernel_funsProg_env_23
                  (merge_env ml_hol_kernel_funsProg_env_20
                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))
      [((mlit "alphavars"),(mlit "v5"),
        Fun (mlit "v6")
          (Fun (mlit "v7")
             (Mat (ast.Ident («namespace».Short (mlit "v5")))
                [(Pcon (some («namespace».Short (mlit "[]"))) [],App Equality [ast.Ident («namespace».Short (mlit "v6")), ast.Ident («namespace».Short (mlit "v7"))]),
                 (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
                  Mat (ast.Ident («namespace».Short (mlit "v4")))
                    [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                      If (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v6"))])
                        (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v7"))])
                        (If (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v7"))])
                           (App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])
                           (App Opapp
                              [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "alphavars")), ast.Ident («namespace».Short (mlit "v3"))], ast.Ident («namespace».Short (mlit "v6"))],
                               ast.Ident («namespace».Short (mlit "v7"))])))])])))] (mlit "alphavars")

/- HOL4: ml_hol_kernel_funsProg_env_27 = write «alphavars» alphavars_v empty_env -/
def ml_hol_kernel_funsProg_env_27 : sem_env v :=
  write (mlit "alphavars") alphavars_v empty_env

/- HOL4: raconv_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_27
       (merge_env ml_hol_kernel_funsProg_env_26
          (merge_env ml_hol_kernel_funsProg_env_25
             (merge_env ml_hol_kernel_funsProg_env_23
                (merge_env ml_hol_kernel_funsProg_env_20
                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))
    [(«raconv»,«v112»,
      Fun «v113»
        (Fun «v114»
           (Mat (Con NONE [Var (Short «v113»); Var (Short «v114»)])
              [(Pcon NONE
                  [Pcon (SOME (Short «Var»)) [Pvar «v20»; Pvar «v18»];
                   Pcon (SOME (Short «Var»)) [Pvar «v16»; Pvar «v15»]],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «alphavars»); Var (Short «v112»)]; Var (Short «v113»)];
                   Var (Short «v114»)]);
               (Pcon NONE
                  [Pcon (SOME (Short «Const»)) [Pvar «v41»; Pvar «v39»];
                   Pcon (SOME (Short «Const»)) [Pvar «v37»; Pvar «v36»]],
                App Equality [Var (Short «v113»); Var (Short «v114»)]);
               (Pcon NONE
                  [Pcon (SOME (Short «Comb»)) [Pvar «v62»; Pvar «v60»];
                   Pcon (SOME (Short «Comb»)) [Pvar «v58»; Pvar «v57»]],
                Log Andalso
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «raconv»); Var (Short «v112»)]; Var (Short «v62»)];
                      Var (Short «v58»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «raconv»); Var (Short «v112»)]; Var (Short «v60»)];
                      Var (Short «v57»)]));
               (Pcon NONE
                  [Pcon (SOME (Short «Abs»)) [Pvar «v107»; Pvar «v105»];
                   Pcon (SOME (Short «Abs»)) [Pvar «v103»; Pvar «v102»]],
                Mat (Con NONE [Var (Short «v107»); Var (Short «v103»)])
                  [(Pcon NONE
                      [Pcon (SOME (Short «Var»)) [Pvar «v97»; Pvar «v95»];
                       Pcon (SOME (Short «Var»)) [Pvar «v93»; Pvar «v92»]],
                    Log Andalso (App Equality [Var (Short «v95»); Var (Short «v92»)])
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [Var (Short «raconv»);
                                Con (SOME (Short «::»))
                                  [Con NONE [Var (Short «v107»); Var (Short «v103»)]; Var (Short «v112»)]];
                             Var (Short «v105»)]; Var (Short «v102»)]));
                   (Pvar «v101»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pvar «v111»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])))] «raconv» -/
def raconv_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_27
         (merge_env ml_hol_kernel_funsProg_env_26
            (merge_env ml_hol_kernel_funsProg_env_25
               (merge_env ml_hol_kernel_funsProg_env_23
                  (merge_env ml_hol_kernel_funsProg_env_20
                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))
      [((mlit "raconv"),(mlit "v112"),
        Fun (mlit "v113")
          (Fun (mlit "v114")
             (Mat (Con none [ast.Ident («namespace».Short (mlit "v113")), ast.Ident («namespace».Short (mlit "v114"))])
                [(Pcon none
                    [Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v20"), Pvar (mlit "v18")],
                     Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v16"), Pvar (mlit "v15")]],
                  App Opapp
                    [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "alphavars")), ast.Ident («namespace».Short (mlit "v112"))], ast.Ident («namespace».Short (mlit "v113"))],
                     ast.Ident («namespace».Short (mlit "v114"))]),
                 (Pcon none
                    [Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v41"), Pvar (mlit "v39")],
                     Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v37"), Pvar (mlit "v36")]],
                  App Equality [ast.Ident («namespace».Short (mlit "v113")), ast.Ident («namespace».Short (mlit "v114"))]),
                 (Pcon none
                    [Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v62"), Pvar (mlit "v60")],
                     Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v58"), Pvar (mlit "v57")]],
                  Log Andalso
                    (App Opapp
                       [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "raconv")), ast.Ident («namespace».Short (mlit "v112"))], ast.Ident («namespace».Short (mlit "v62"))],
                        ast.Ident («namespace».Short (mlit "v58"))])
                    (App Opapp
                       [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "raconv")), ast.Ident («namespace».Short (mlit "v112"))], ast.Ident («namespace».Short (mlit "v60"))],
                        ast.Ident («namespace».Short (mlit "v57"))])),
                 (Pcon none
                    [Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v107"), Pvar (mlit "v105")],
                     Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v103"), Pvar (mlit "v102")]],
                  Mat (Con none [ast.Ident («namespace».Short (mlit "v107")), ast.Ident («namespace».Short (mlit "v103"))])
                    [(Pcon none
                        [Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v97"), Pvar (mlit "v95")],
                         Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v93"), Pvar (mlit "v92")]],
                      Log Andalso (App Equality [ast.Ident («namespace».Short (mlit "v95")), ast.Ident («namespace».Short (mlit "v92"))])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [ast.Ident («namespace».Short (mlit "raconv")),
                                  Con (some («namespace».Short (mlit "::")))
                                    [Con none [ast.Ident («namespace».Short (mlit "v107")), ast.Ident («namespace».Short (mlit "v103"))], ast.Ident («namespace».Short (mlit "v112"))]],
                               ast.Ident («namespace».Short (mlit "v105"))], ast.Ident («namespace».Short (mlit "v102"))])),
                     (Pvar (mlit "v101"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]),
                 (Pvar (mlit "v111"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])])))] (mlit "raconv")

/- HOL4: ml_hol_kernel_funsProg_env_28 = write «raconv» raconv_v ml_hol_kernel_funsProg_env_27 -/
def ml_hol_kernel_funsProg_env_28 : sem_env v :=
  write (mlit "raconv") raconv_v ml_hol_kernel_funsProg_env_27

/- HOL4: aconv_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_28
       (merge_env ml_hol_kernel_funsProg_env_26
          (merge_env ml_hol_kernel_funsProg_env_25
             (merge_env ml_hol_kernel_funsProg_env_23
                (merge_env ml_hol_kernel_funsProg_env_20
                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))) «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
             (App Opapp
                [App Opapp [App Opapp [Var (Short «raconv»); Con (SOME (Short «[]»)) []]; Var (Short «v1»)];
                 Var (Short «v2»)])))) -/
def aconv_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_28
         (merge_env ml_hol_kernel_funsProg_env_26
            (merge_env ml_hol_kernel_funsProg_env_25
               (merge_env ml_hol_kernel_funsProg_env_23
                  (merge_env ml_hol_kernel_funsProg_env_20
                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))) (mlit "v1")
      (Fun (mlit "v2")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
               (App Opapp
                  [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "raconv")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v1"))],
                   ast.Ident («namespace».Short (mlit "v2"))]))))

/- HOL4: ml_hol_kernel_funsProg_env_29 = write «aconv» aconv_v ml_hol_kernel_funsProg_env_28 -/
def ml_hol_kernel_funsProg_env_29 : sem_env v :=
  write (mlit "aconv") aconv_v ml_hol_kernel_funsProg_env_28

/- HOL4: is_var_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_29
          (merge_env ml_hol_kernel_funsProg_env_26
             (merge_env ml_hol_kernel_funsProg_env_25
                (merge_env ml_hol_kernel_funsProg_env_23
                   (merge_env ml_hol_kernel_funsProg_env_20
                      (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Var»)) [Pvar «v8»; Pvar «v7»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_var_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_29
            (merge_env ml_hol_kernel_funsProg_env_26
               (merge_env ml_hol_kernel_funsProg_env_25
                  (merge_env ml_hol_kernel_funsProg_env_23
                     (merge_env ml_hol_kernel_funsProg_env_20
                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v12"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_30 = write «is_var» is_var_v empty_env -/
def ml_hol_kernel_funsProg_env_30 : sem_env v :=
  write (mlit "is_var") is_var_v empty_env

/- HOL4: is_const_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_30
       (merge_env ml_hol_kernel_funsProg_env_29
          (merge_env ml_hol_kernel_funsProg_env_26
             (merge_env ml_hol_kernel_funsProg_env_25
                (merge_env ml_hol_kernel_funsProg_env_23
                   (merge_env ml_hol_kernel_funsProg_env_20
                      (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Const»)) [Pvar «v8»; Pvar «v7»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_const_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_30
         (merge_env ml_hol_kernel_funsProg_env_29
            (merge_env ml_hol_kernel_funsProg_env_26
               (merge_env ml_hol_kernel_funsProg_env_25
                  (merge_env ml_hol_kernel_funsProg_env_23
                     (merge_env ml_hol_kernel_funsProg_env_20
                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v12"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_31 = write «is_const» is_const_v ml_hol_kernel_funsProg_env_30 -/
def ml_hol_kernel_funsProg_env_31 : sem_env v :=
  write (mlit "is_const") is_const_v ml_hol_kernel_funsProg_env_30

/- HOL4: is_abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_31
       (merge_env ml_hol_kernel_funsProg_env_29
          (merge_env ml_hol_kernel_funsProg_env_26
             (merge_env ml_hol_kernel_funsProg_env_25
                (merge_env ml_hol_kernel_funsProg_env_23
                   (merge_env ml_hol_kernel_funsProg_env_20
                      (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_abs_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_31
         (merge_env ml_hol_kernel_funsProg_env_29
            (merge_env ml_hol_kernel_funsProg_env_26
               (merge_env ml_hol_kernel_funsProg_env_25
                  (merge_env ml_hol_kernel_funsProg_env_23
                     (merge_env ml_hol_kernel_funsProg_env_20
                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v12"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_32 = write «is_abs» is_abs_v ml_hol_kernel_funsProg_env_31 -/
def ml_hol_kernel_funsProg_env_32 : sem_env v :=
  write (mlit "is_abs") is_abs_v ml_hol_kernel_funsProg_env_31

/- HOL4: is_comb_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_32
       (merge_env ml_hol_kernel_funsProg_env_29
          (merge_env ml_hol_kernel_funsProg_env_26
             (merge_env ml_hol_kernel_funsProg_env_25
                (merge_env ml_hol_kernel_funsProg_env_23
                   (merge_env ml_hol_kernel_funsProg_env_20
                      (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_comb_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_32
         (merge_env ml_hol_kernel_funsProg_env_29
            (merge_env ml_hol_kernel_funsProg_env_26
               (merge_env ml_hol_kernel_funsProg_env_25
                  (merge_env ml_hol_kernel_funsProg_env_23
                     (merge_env ml_hol_kernel_funsProg_env_20
                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v12"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_33 = write «is_comb» is_comb_v ml_hol_kernel_funsProg_env_32 -/
def ml_hol_kernel_funsProg_env_33 : sem_env v :=
  write (mlit "is_comb") is_comb_v ml_hol_kernel_funsProg_env_32

/- HOL4: mk_var_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_33
       (merge_env ml_hol_kernel_funsProg_env_29
          (merge_env ml_hol_kernel_funsProg_env_26
             (merge_env ml_hol_kernel_funsProg_env_25
                (merge_env ml_hol_kernel_funsProg_env_23
                   (merge_env ml_hol_kernel_funsProg_env_20
                      (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Let NONE (Assert (Var (Short «v2»)) (PrimA StrT))
           (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Tyvar»)))
              (Con (SOME (Short «Var»)) [Var (Short «v2»); Var (Short «v1»)])))]) -/
def mk_var_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_33
         (merge_env ml_hol_kernel_funsProg_env_29
            (merge_env ml_hol_kernel_funsProg_env_26
               (merge_env ml_hol_kernel_funsProg_env_25
                  (merge_env ml_hol_kernel_funsProg_env_23
                     (merge_env ml_hol_kernel_funsProg_env_20
                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))) (mlit "v3")
      (Mat (ast.Ident («namespace».Short (mlit "v3")))
         [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (PrimA StrT))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Tyvar"))))
                (Con (some («namespace».Short (mlit "Var"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))])))])

/- HOL4: ml_hol_kernel_funsProg_env_34 = write «mk_var» mk_var_v ml_hol_kernel_funsProg_env_33 -/
def ml_hol_kernel_funsProg_env_34 : sem_env v :=
  write (mlit "mk_var") mk_var_v ml_hol_kernel_funsProg_env_33

/- HOL4: frees_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«frees_aux»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
          App Opapp
            [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «frees_aux»); Var (Short «v6»)]];
             App Opapp [Var (Short «frees_aux»); Var (Short «v5»)]]);
         (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
          App Opapp
            [App Opapp [Var (Short «subtract»); App Opapp [Var (Short «frees_aux»); Var (Short «v7»)]];
             Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]])])] «frees_aux» -/
def frees_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "frees_aux"),(mlit "v9"),
        Mat (ast.Ident («namespace».Short (mlit "v9")))
          [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
            Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v9")), Con (some («namespace».Short (mlit "[]"))) []]),
           (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],Con (some («namespace».Short (mlit "[]"))) []),
           (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
            App Opapp
              [App Opapp [ast.Ident («namespace».Short (mlit "union_1")), App Opapp [ast.Ident («namespace».Short (mlit "frees_aux")), ast.Ident («namespace».Short (mlit "v6"))]],
               App Opapp [ast.Ident («namespace».Short (mlit "frees_aux")), ast.Ident («namespace».Short (mlit "v5"))]]),
           (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
            App Opapp
              [App Opapp [ast.Ident («namespace».Short (mlit "subtract")), App Opapp [ast.Ident («namespace».Short (mlit "frees_aux")), ast.Ident («namespace».Short (mlit "v7"))]],
               Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v8")), Con (some («namespace».Short (mlit "[]"))) []]])])] (mlit "frees_aux")

/- HOL4: ml_hol_kernel_funsProg_env_35 = write «frees_aux» frees_v empty_env -/
def ml_hol_kernel_funsProg_env_35 : sem_env v :=
  write (mlit "frees_aux") frees_v empty_env

/- HOL4: freesin_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_35
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«freesin_aux»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v9»)]; Var (Short «v10»)]);
            (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
             Log Andalso (App Opapp [App Opapp [Var (Short «freesin_aux»); Var (Short «v10»)]; Var (Short «v6»)])
               (App Opapp [App Opapp [Var (Short «freesin_aux»); Var (Short «v10»)]; Var (Short «v5»)]));
            (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
             App Opapp
               [App Opapp [Var (Short «freesin_aux»); Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v10»)]];
                Var (Short «v7»)])]))] «freesin_aux» -/
def freesin_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_35
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "freesin_aux"),(mlit "v10"),
        Fun (mlit "v9")
          (Mat (ast.Ident («namespace».Short (mlit "v9")))
             [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
               App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "member"))), ast.Ident («namespace».Short (mlit "v9"))], ast.Ident («namespace».Short (mlit "v10"))]),
              (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
               App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
              (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
               Log Andalso (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "freesin_aux")), ast.Ident («namespace».Short (mlit "v10"))], ast.Ident («namespace».Short (mlit "v6"))])
                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "freesin_aux")), ast.Ident («namespace».Short (mlit "v10"))], ast.Ident («namespace».Short (mlit "v5"))])),
              (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
               App Opapp
                 [App Opapp [ast.Ident («namespace».Short (mlit "freesin_aux")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v8")), ast.Ident («namespace».Short (mlit "v10"))]],
                  ast.Ident («namespace».Short (mlit "v7"))])]))] (mlit "freesin_aux")

/- HOL4: ml_hol_kernel_funsProg_env_36 = write «freesin_aux» freesin_v ml_hol_kernel_funsProg_env_35 -/
def ml_hol_kernel_funsProg_env_36 : sem_env v :=
  write (mlit "freesin_aux") freesin_v ml_hol_kernel_funsProg_env_35

/- HOL4: vfree_in_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_36
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«vfree_in_aux»,«v23»,
      Fun «v22»
        (Mat (Var (Short «v22»))
           [(Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
             Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v23»); Var (Short «v8»)]])
               (App Opapp [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v23»)]; Var (Short «v7»)]));
            (Pcon (SOME (Short «Comb»)) [Pvar «v17»; Pvar «v16»],
             Log Orelse (App Opapp [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v23»)]; Var (Short «v17»)])
               (App Opapp [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v23»)]; Var (Short «v16»)]));
            (Pvar «v21»,App Equality [Var (Short «v22»); Var (Short «v23»)])]))] «vfree_in_aux» -/
def vfree_in_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_36
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "vfree_in_aux"),(mlit "v23"),
        Fun (mlit "v22")
          (Mat (ast.Ident («namespace».Short (mlit "v22")))
             [(Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
               Log Andalso (App (Arith ast.Not BoolT) [App Equality [ast.Ident («namespace».Short (mlit "v23")), ast.Ident («namespace».Short (mlit "v8"))]])
                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v23"))], ast.Ident («namespace».Short (mlit "v7"))])),
              (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v17"), Pvar (mlit "v16")],
               Log Orelse (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v23"))], ast.Ident («namespace».Short (mlit "v17"))])
                 (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v23"))], ast.Ident («namespace».Short (mlit "v16"))])),
              (Pvar (mlit "v21"),App Equality [ast.Ident («namespace».Short (mlit "v22")), ast.Ident («namespace».Short (mlit "v23"))])]))] (mlit "vfree_in_aux")

/- HOL4: ml_hol_kernel_funsProg_env_37 = write «vfree_in_aux» vfree_in_v ml_hol_kernel_funsProg_env_36 -/
def ml_hol_kernel_funsProg_env_37 : sem_env v :=
  write (mlit "vfree_in_aux") vfree_in_v ml_hol_kernel_funsProg_env_36

/- HOL4: tyvars_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_37
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«tyvars_aux»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Tyapp»)) [Pvar «v4»; Pvar «v3»],
          App Opapp
            [App Opapp
               [App Opapp [Var (Short «itlist»); Var (Short «union_1»)];
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v2» (App Opapp [Var (Short «tyvars_aux»); Var (Short «v2»)])]; Var (Short «v3»)]];
             Con (SOME (Short «[]»)) []])])] «tyvars_aux» -/
def tyvars_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_37
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "tyvars_aux"),(mlit "v5"),
        Mat (ast.Ident («namespace».Short (mlit "v5")))
          [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v1")), Con (some («namespace».Short (mlit "[]"))) []]),
           (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
            App Opapp
              [App Opapp
                 [App Opapp [ast.Ident («namespace».Short (mlit "itlist")), ast.Ident («namespace».Short (mlit "union_1"))],
                  App Opapp
                    [App Opapp
                       [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                        Fun (mlit "v2") (App Opapp [ast.Ident («namespace».Short (mlit "tyvars_aux")), ast.Ident («namespace».Short (mlit "v2"))])], ast.Ident («namespace».Short (mlit "v3"))]],
               Con (some («namespace».Short (mlit "[]"))) []])])] (mlit "tyvars_aux")

/- HOL4: ml_hol_kernel_funsProg_env_38 = write «tyvars_aux» tyvars_v ml_hol_kernel_funsProg_env_37 -/
def ml_hol_kernel_funsProg_env_38 : sem_env v :=
  write (mlit "tyvars_aux") tyvars_v ml_hol_kernel_funsProg_env_37

/- HOL4: type_vars_in_term_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_38
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«type_vars_in_term_aux»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «tyvars_aux»); Var (Short «v1»)]);
         (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],App Opapp [Var (Short «tyvars_aux»); Var (Short «v3»)]);
         (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
          App Opapp
            [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v6»)]];
             App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v5»)]]);
         (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
          App Opapp
            [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v8»)]];
             App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v7»)]])])] «type_vars_in_term_aux» -/
def type_vars_in_term_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_38
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "type_vars_in_term_aux"),(mlit "v9"),
        Mat (ast.Ident («namespace».Short (mlit "v9")))
          [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],App Opapp [ast.Ident («namespace».Short (mlit "tyvars_aux")), ast.Ident («namespace».Short (mlit "v1"))]),
           (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],App Opapp [ast.Ident («namespace».Short (mlit "tyvars_aux")), ast.Ident («namespace».Short (mlit "v3"))]),
           (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
            App Opapp
              [App Opapp [ast.Ident («namespace».Short (mlit "union_1")), App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v6"))]],
               App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v5"))]]),
           (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
            App Opapp
              [App Opapp [ast.Ident («namespace».Short (mlit "union_1")), App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v8"))]],
               App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v7"))]])])] (mlit "type_vars_in_term_aux")

/- HOL4: ml_hol_kernel_funsProg_env_39 = write «type_vars_in_term_aux» type_vars_in_term_v ml_hol_kernel_funsProg_env_38 -/
def ml_hol_kernel_funsProg_env_39 : sem_env v :=
  write (mlit "type_vars_in_term_aux") type_vars_in_term_v ml_hol_kernel_funsProg_env_38

/- HOL4: variant_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_39
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«variant_aux»,«v10»,
      Fun «v9»
        (If
           (App Opapp
              [App Opapp [Var (Long «List» (Short «exists»)); App Opapp [Var (Short «vfree_in_aux»); Var (Short «v9»)]];
               Var (Short «v10»)])
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [Var (Short «variant_aux»); Var (Short «v10»)];
                   Con (SOME (Short «Var»))
                     [App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v2»)]; Lit (StrLit «'»)];
                      Var (Short «v1»)]]); (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Var (Short «v9»));
               (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],Var (Short «v9»));
               (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],Var (Short «v9»))]) (Var (Short «v9»))))] «variant_aux» -/
def variant_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_39
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "variant_aux"),(mlit "v10"),
        Fun (mlit "v9")
          (If
             (App Opapp
                [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "exists"))), App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v9"))]],
                 ast.Ident («namespace».Short (mlit "v10"))])
             (Mat (ast.Ident («namespace».Short (mlit "v9")))
                [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                  App Opapp
                    [App Opapp [ast.Ident («namespace».Short (mlit "variant_aux")), ast.Ident («namespace».Short (mlit "v10"))],
                     Con (some («namespace».Short (mlit "Var")))
                       [App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))), ast.Ident («namespace».Short (mlit "v2"))], Lit (StrLit (mlit "'"))],
                        ast.Ident («namespace».Short (mlit "v1"))]]), (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],ast.Ident («namespace».Short (mlit "v9"))),
                 (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],ast.Ident («namespace».Short (mlit "v9"))),
                 (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],ast.Ident («namespace».Short (mlit "v9")))]) (ast.Ident («namespace».Short (mlit "v9")))))] (mlit "variant_aux")

/- HOL4: ml_hol_kernel_funsProg_env_40 = write «variant_aux» variant_v ml_hol_kernel_funsProg_env_39 -/
def ml_hol_kernel_funsProg_env_40 : sem_env v :=
  write (mlit "variant_aux") variant_v ml_hol_kernel_funsProg_env_39

/- HOL4: vsubst_aux_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_40
       (merge_env ml_hol_kernel_funsProg_env_34
          (merge_env ml_hol_kernel_funsProg_env_29
             (merge_env ml_hol_kernel_funsProg_env_26
                (merge_env ml_hol_kernel_funsProg_env_25
                   (merge_env ml_hol_kernel_funsProg_env_23
                      (merge_env ml_hol_kernel_funsProg_env_20
                         (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
    [(«variant»,«v20»,
      Fun «v21»
        (Mat (Var (Short «v21»))
           [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v21»)]; Var (Short «v20»)];
                Var (Short «v21»)]); (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Var (Short «v21»));
            (Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6») (App Opapp [App Opapp [Var (Short «variant»); Var (Short «v20»)]; Var (Short «v8»)])
               (Let (SOME «v5») (App Opapp [App Opapp [Var (Short «variant»); Var (Short «v20»)]; Var (Short «v7»)])
                  (Con (SOME (Short «Comb»)) [Var (Short «v6»); Var (Short «v5»)])));
            (Pcon (SOME (Short «Abs»)) [Pvar «v19»; Pvar «v18»],
             If (App (Arith Not BoolT) [App Opapp [Var (Short «is_var»); Var (Short «v19»)]]) (Var (Short «v21»))
               (Let (SOME «v14»)
                  (App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «filter»));
                         Fun «v17»
                           (Mat (Var (Short «v17»))
                              [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                App (Arith Not BoolT) [App Equality [Var (Short «v15»); Var (Short «v19»)]])])];
                      Var (Short «v20»)])
                  (If (App Equality [Var (Short «v14»); Con (SOME (Short «[]»)) []]) (Var (Short «v21»))
                     (Let (SOME «v13»)
                        (App Opapp [App Opapp [Var (Short «variant»); Var (Short «v14»)]; Var (Short «v18»)])
                        (If
                           (App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «exists»));
                                  Fun «v11»
                                    (Mat (Var (Short «v11»))
                                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                         Log Andalso
                                           (App Opapp
                                              [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v19»)];
                                               Var (Short «v10»)])
                                           (App Opapp
                                              [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v9»)];
                                               Var (Short «v18»)]))])]; Var (Short «v14»)])
                           (Let (SOME «v12»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «variant_aux»);
                                     Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v19»)])
                              (Con (SOME (Short «Abs»))
                                 [Var (Short «v12»);
                                  App Opapp
                                    [App Opapp
                                       [Var (Short «variant»);
                                        Con (SOME (Short «::»))
                                          [Con NONE [Var (Short «v12»); Var (Short «v19»)]; Var (Short «v14»)]];
                                     Var (Short «v18»)]]))
                           (Con (SOME (Short «Abs»)) [Var (Short «v19»); Var (Short «v13»)]))))))]))] «variant» -/
def vsubst_aux_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_40
         (merge_env ml_hol_kernel_funsProg_env_34
            (merge_env ml_hol_kernel_funsProg_env_29
               (merge_env ml_hol_kernel_funsProg_env_26
                  (merge_env ml_hol_kernel_funsProg_env_25
                     (merge_env ml_hol_kernel_funsProg_env_23
                        (merge_env ml_hol_kernel_funsProg_env_20
                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))
      [((mlit "variant"),(mlit "v20"),
        Fun (mlit "v21")
          (Mat (ast.Ident («namespace».Short (mlit "v21")))
             [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
               App Opapp
                 [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "rev_assocd")), ast.Ident («namespace».Short (mlit "v21"))], ast.Ident («namespace».Short (mlit "v20"))],
                  ast.Ident («namespace».Short (mlit "v21"))]), (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],ast.Ident («namespace».Short (mlit "v21"))),
              (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
               Let (some (mlit "v6")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant")), ast.Ident («namespace».Short (mlit "v20"))], ast.Ident («namespace».Short (mlit "v8"))])
                 (Let (some (mlit "v5")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant")), ast.Ident («namespace».Short (mlit "v20"))], ast.Ident («namespace».Short (mlit "v7"))])
                    (Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v6")), ast.Ident («namespace».Short (mlit "v5"))]))),
              (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v19"), Pvar (mlit "v18")],
               If (App (Arith ast.Not BoolT) [App Opapp [ast.Ident («namespace».Short (mlit "is_var")), ast.Ident («namespace».Short (mlit "v19"))]]) (ast.Ident («namespace».Short (mlit "v21")))
                 (Let (some (mlit "v14"))
                    (App Opapp
                       [App Opapp
                          [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "filter"))),
                           Fun (mlit "v17")
                             (Mat (ast.Ident («namespace».Short (mlit "v17")))
                                [(Pcon none [Pvar (mlit "v16"), Pvar (mlit "v15")],
                                  App (Arith ast.Not BoolT) [App Equality [ast.Ident («namespace».Short (mlit "v15")), ast.Ident («namespace».Short (mlit "v19"))]])])],
                        ast.Ident («namespace».Short (mlit "v20"))])
                    (If (App Equality [ast.Ident («namespace».Short (mlit "v14")), Con (some («namespace».Short (mlit "[]"))) []]) (ast.Ident («namespace».Short (mlit "v21")))
                       (Let (some (mlit "v13"))
                          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant")), ast.Ident («namespace».Short (mlit "v14"))], ast.Ident («namespace».Short (mlit "v18"))])
                          (If
                             (App Opapp
                                [App Opapp
                                   [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "exists"))),
                                    Fun (mlit "v11")
                                      (Mat (ast.Ident («namespace».Short (mlit "v11")))
                                         [(Pcon none [Pvar (mlit "v10"), Pvar (mlit "v9")],
                                           Log Andalso
                                             (App Opapp
                                                [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v19"))],
                                                 ast.Ident («namespace».Short (mlit "v10"))])
                                             (App Opapp
                                                [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v9"))],
                                                 ast.Ident («namespace».Short (mlit "v18"))]))])], ast.Ident («namespace».Short (mlit "v14"))])
                             (Let (some (mlit "v12"))
                                (App Opapp
                                   [App Opapp
                                      [ast.Ident («namespace».Short (mlit "variant_aux")),
                                       Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v13")), Con (some («namespace».Short (mlit "[]"))) []]],
                                    ast.Ident («namespace».Short (mlit "v19"))])
                                (Con (some («namespace».Short (mlit "Abs")))
                                   [ast.Ident («namespace».Short (mlit "v12")),
                                    App Opapp
                                      [App Opapp
                                         [ast.Ident («namespace».Short (mlit "variant")),
                                          Con (some («namespace».Short (mlit "::")))
                                            [Con none [ast.Ident («namespace».Short (mlit "v12")), ast.Ident («namespace».Short (mlit "v19"))], ast.Ident («namespace».Short (mlit "v14"))]],
                                       ast.Ident («namespace».Short (mlit "v18"))]]))
                             (Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v19")), ast.Ident («namespace».Short (mlit "v13"))]))))))]))] (mlit "variant")

/- HOL4: ml_hol_kernel_funsProg_env_41 = write «variant» vsubst_aux_v ml_hol_kernel_funsProg_env_40 -/
def ml_hol_kernel_funsProg_env_41 : sem_env v :=
  write (mlit "variant") vsubst_aux_v ml_hol_kernel_funsProg_env_40

/- HOL4: call_vfree_in_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v2»
    (Fun «v1»
       (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
          (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
             (App Opapp [App Opapp [Var (Short «vfree_in_aux»); Var (Short «v2»)]; Var (Short «v1»)])))) -/
def call_vfree_in_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v2")
      (Fun (mlit "v1")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
               (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v1"))]))))

/- HOL4: ml_hol_kernel_funsProg_env_42 = write «call_vfree_in» call_vfree_in_v empty_env -/
def ml_hol_kernel_funsProg_env_42 : sem_env v :=
  write (mlit "call_vfree_in") call_vfree_in_v empty_env

/- HOL4: call_freesin_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_42
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (ListA (ConsA (Short «Const»))))
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
             (App Opapp [App Opapp [Var (Short «freesin_aux»); Var (Short «v1»)]; Var (Short «v2»)])))) -/
def call_freesin_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_42
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Fun (mlit "v2")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ListA (ConsA («namespace».Short (mlit "Const")))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
               (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "freesin_aux")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))]))))

/- HOL4: ml_hol_kernel_funsProg_env_43 = write «call_freesin» call_freesin_v ml_hol_kernel_funsProg_env_42 -/
def ml_hol_kernel_funsProg_env_43 : sem_env v :=
  write (mlit "call_freesin") call_freesin_v ml_hol_kernel_funsProg_env_42

/- HOL4: call_frees_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_43
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
       (App Opapp [Var (Short «frees_aux»); Var (Short «v1»)])) -/
def call_frees_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_43
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
         (App Opapp [ast.Ident («namespace».Short (mlit "frees_aux")), ast.Ident («namespace».Short (mlit "v1"))]))

/- HOL4: ml_hol_kernel_funsProg_env_44 = write «call_frees» call_frees_v ml_hol_kernel_funsProg_env_43 -/
def ml_hol_kernel_funsProg_env_44 : sem_env v :=
  write (mlit "call_frees") call_frees_v ml_hol_kernel_funsProg_env_43

/- HOL4: freesl_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_44
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ListA (ConsA (Short «Const»))))
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «itlist»);
                 App Opapp [App Opapp [Var (Short «o»); Var (Short «union_1»)]; Var (Short «frees_aux»)]];
              Var (Short «v1»)]; Con (SOME (Short «[]»)) []])) -/
def freesl_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_44
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ListA (ConsA («namespace».Short (mlit "Const")))))
         (App Opapp
            [App Opapp
               [App Opapp
                  [ast.Ident («namespace».Short (mlit "itlist")),
                   App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "o")), ast.Ident («namespace».Short (mlit "union_1"))], ast.Ident («namespace».Short (mlit "frees_aux"))]],
                ast.Ident («namespace».Short (mlit "v1"))], Con (some («namespace».Short (mlit "[]"))) []]))

/- HOL4: ml_hol_kernel_funsProg_env_45 = write «freesl» freesl_v ml_hol_kernel_funsProg_env_44 -/
def ml_hol_kernel_funsProg_env_45 : sem_env v :=
  write (mlit "freesl") freesl_v ml_hol_kernel_funsProg_env_44

/- HOL4: call_tyvars_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_45
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Tyvar»)))
       (App Opapp [Var (Short «tyvars_aux»); Var (Short «v1»)])) -/
def call_tyvars_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_45
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (App Opapp [ast.Ident («namespace».Short (mlit "tyvars_aux")), ast.Ident («namespace».Short (mlit "v1"))]))

/- HOL4: ml_hol_kernel_funsProg_env_46 = write «call_tyvars» call_tyvars_v ml_hol_kernel_funsProg_env_45 -/
def ml_hol_kernel_funsProg_env_46 : sem_env v :=
  write (mlit "call_tyvars") call_tyvars_v ml_hol_kernel_funsProg_env_45

/- HOL4: call_type_vars_in_term_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_46
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
       (App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v1»)])) -/
def call_type_vars_in_term_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_46
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
         (App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v1"))]))

/- HOL4: ml_hol_kernel_funsProg_env_47 = write «call_type_vars_in_term» call_type_vars_in_term_v ml_hol_kernel_funsProg_env_46 -/
def ml_hol_kernel_funsProg_env_47 : sem_env v :=
  write (mlit "call_type_vars_in_term") call_type_vars_in_term_v ml_hol_kernel_funsProg_env_46

/- HOL4: call_variant_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_47
       (merge_env ml_hol_kernel_funsProg_env_41
          (merge_env ml_hol_kernel_funsProg_env_34
             (merge_env ml_hol_kernel_funsProg_env_29
                (merge_env ml_hol_kernel_funsProg_env_26
                   (merge_env ml_hol_kernel_funsProg_env_25
                      (merge_env ml_hol_kernel_funsProg_env_23
                         (merge_env ml_hol_kernel_funsProg_env_20
                            (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (ListA (ConsA (Short «Const»))))
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
             (App Opapp [App Opapp [Var (Short «variant_aux»); Var (Short «v1»)]; Var (Short «v2»)])))) -/
def call_variant_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_47
         (merge_env ml_hol_kernel_funsProg_env_41
            (merge_env ml_hol_kernel_funsProg_env_34
               (merge_env ml_hol_kernel_funsProg_env_29
                  (merge_env ml_hol_kernel_funsProg_env_26
                     (merge_env ml_hol_kernel_funsProg_env_25
                        (merge_env ml_hol_kernel_funsProg_env_23
                           (merge_env ml_hol_kernel_funsProg_env_20
                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (mlit "v1")
      (Fun (mlit "v2")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ListA (ConsA («namespace».Short (mlit "Const")))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
               (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant_aux")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))]))))

/- HOL4: ml_hol_kernel_funsProg_env_48 = write «call_variant» call_variant_v ml_hol_kernel_funsProg_env_47 -/
def ml_hol_kernel_funsProg_env_48 : sem_env v :=
  write (mlit "call_variant") call_variant_v ml_hol_kernel_funsProg_env_47

/- HOL4: is_eq_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_48
          (merge_env ml_hol_kernel_funsProg_env_41
             (merge_env ml_hol_kernel_funsProg_env_34
                (merge_env ml_hol_kernel_funsProg_env_29
                   (merge_env ml_hol_kernel_funsProg_env_26
                      (merge_env ml_hol_kernel_funsProg_env_25
                         (merge_env ml_hol_kernel_funsProg_env_23
                            (merge_env ml_hol_kernel_funsProg_env_20
                               (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))) «v19»
    (Let NONE (Assert (Var (Short «v19»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v19»))
          [(Pcon (SOME (Short «Comb»))
              [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v14»]; Pvar «v12»];
               Pvar «v11»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v18»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def is_eq_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_48
            (merge_env ml_hol_kernel_funsProg_env_41
               (merge_env ml_hol_kernel_funsProg_env_34
                  (merge_env ml_hol_kernel_funsProg_env_29
                     (merge_env ml_hol_kernel_funsProg_env_26
                        (merge_env ml_hol_kernel_funsProg_env_25
                           (merge_env ml_hol_kernel_funsProg_env_23
                              (merge_env ml_hol_kernel_funsProg_env_20
                                 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))) (mlit "v19")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v19"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v19")))
            [(Pcon (some («namespace».Short (mlit "Comb")))
                [Pcon (some («namespace».Short (mlit "Comb"))) [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")], Pvar (mlit "v12")],
                 Pvar (mlit "v11")],App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v18"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_49 = write «is_eq» is_eq_v empty_env -/
def ml_hol_kernel_funsProg_env_49 : sem_env v :=
  write (mlit "is_eq") is_eq_v empty_env

/- HOL4: dest_thm_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_49
          (merge_env ml_hol_kernel_funsProg_env_48
             (merge_env ml_hol_kernel_funsProg_env_41
                (merge_env ml_hol_kernel_funsProg_env_34
                   (merge_env ml_hol_kernel_funsProg_env_29
                      (merge_env ml_hol_kernel_funsProg_env_26
                         (merge_env ml_hol_kernel_funsProg_env_25
                            (merge_env ml_hol_kernel_funsProg_env_23
                               (merge_env ml_hol_kernel_funsProg_env_20
                                  (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Sequent»)) [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v1»)])]) -/
def dest_thm_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_49
            (merge_env ml_hol_kernel_funsProg_env_48
               (merge_env ml_hol_kernel_funsProg_env_41
                  (merge_env ml_hol_kernel_funsProg_env_34
                     (merge_env ml_hol_kernel_funsProg_env_29
                        (merge_env ml_hol_kernel_funsProg_env_26
                           (merge_env ml_hol_kernel_funsProg_env_25
                              (merge_env ml_hol_kernel_funsProg_env_23
                                 (merge_env ml_hol_kernel_funsProg_env_20
                                    (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (mlit "v3")
      (Mat (ast.Ident («namespace».Short (mlit "v3")))
         [(Pcon (some («namespace».Short (mlit "Sequent"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],Con none [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))])])

/- HOL4: ml_hol_kernel_funsProg_env_50 = write «dest_thm» dest_thm_v empty_env -/
def ml_hol_kernel_funsProg_env_50 : sem_env v :=
  write (mlit "dest_thm") dest_thm_v empty_env

/- HOL4: hyp_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_50
       (merge_env ml_hol_kernel_funsProg_env_49
          (merge_env ml_hol_kernel_funsProg_env_48
             (merge_env ml_hol_kernel_funsProg_env_41
                (merge_env ml_hol_kernel_funsProg_env_34
                   (merge_env ml_hol_kernel_funsProg_env_29
                      (merge_env ml_hol_kernel_funsProg_env_26
                         (merge_env ml_hol_kernel_funsProg_env_25
                            (merge_env ml_hol_kernel_funsProg_env_23
                               (merge_env ml_hol_kernel_funsProg_env_20
                                  (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Sequent»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def hyp_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_50
         (merge_env ml_hol_kernel_funsProg_env_49
            (merge_env ml_hol_kernel_funsProg_env_48
               (merge_env ml_hol_kernel_funsProg_env_41
                  (merge_env ml_hol_kernel_funsProg_env_34
                     (merge_env ml_hol_kernel_funsProg_env_29
                        (merge_env ml_hol_kernel_funsProg_env_26
                           (merge_env ml_hol_kernel_funsProg_env_25
                              (merge_env ml_hol_kernel_funsProg_env_23
                                 (merge_env ml_hol_kernel_funsProg_env_20
                                    (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (mlit "v3")
      (Mat (ast.Ident («namespace».Short (mlit "v3"))) [(Pcon (some («namespace».Short (mlit "Sequent"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],ast.Ident («namespace».Short (mlit "v2")))])

/- HOL4: ml_hol_kernel_funsProg_env_51 = write «hyp» hyp_v ml_hol_kernel_funsProg_env_50 -/
def ml_hol_kernel_funsProg_env_51 : sem_env v :=
  write (mlit "hyp") hyp_v ml_hol_kernel_funsProg_env_50

/- HOL4: concl_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_51
       (merge_env ml_hol_kernel_funsProg_env_49
          (merge_env ml_hol_kernel_funsProg_env_48
             (merge_env ml_hol_kernel_funsProg_env_41
                (merge_env ml_hol_kernel_funsProg_env_34
                   (merge_env ml_hol_kernel_funsProg_env_29
                      (merge_env ml_hol_kernel_funsProg_env_26
                         (merge_env ml_hol_kernel_funsProg_env_25
                            (merge_env ml_hol_kernel_funsProg_env_23
                               (merge_env ml_hol_kernel_funsProg_env_20
                                  (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Sequent»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def concl_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_51
         (merge_env ml_hol_kernel_funsProg_env_49
            (merge_env ml_hol_kernel_funsProg_env_48
               (merge_env ml_hol_kernel_funsProg_env_41
                  (merge_env ml_hol_kernel_funsProg_env_34
                     (merge_env ml_hol_kernel_funsProg_env_29
                        (merge_env ml_hol_kernel_funsProg_env_26
                           (merge_env ml_hol_kernel_funsProg_env_25
                              (merge_env ml_hol_kernel_funsProg_env_23
                                 (merge_env ml_hol_kernel_funsProg_env_20
                                    (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (mlit "v3")
      (Mat (ast.Ident («namespace».Short (mlit "v3"))) [(Pcon (some («namespace».Short (mlit "Sequent"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],ast.Ident («namespace».Short (mlit "v1")))])

/- HOL4: ml_hol_kernel_funsProg_env_52 = write «concl» concl_v ml_hol_kernel_funsProg_env_51 -/
def ml_hol_kernel_funsProg_env_52 : sem_env v :=
  write (mlit "concl") concl_v ml_hol_kernel_funsProg_env_51

/- HOL4: type_list_compare_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«type_cmp»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «Tyvar»)) [Pvar «v4»],
             Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],
                 App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v4»)]; Var (Short «v1»)]);
                (Pcon (SOME (Short «Tyapp»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «Tyapp»)) [Pvar «v9»; Pvar «v8»],
             Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «Tyvar»)) [Pvar «v5»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Tyapp»)) [Pvar «v7»; Pvar «v6»],
                 Mat (App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v9»)]; Var (Short «v7»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_list_compare»); Var (Short «v8»)]; Var (Short «v6»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])]));
     («type_list_compare»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Mat (App Opapp [App Opapp [Var (Short «type_cmp»); Var (Short «v6»)]; Var (Short «v4»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_list_compare»); Var (Short «v5»)]; Var (Short «v3»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])]))] «type_list_compare» -/
def type_list_compare_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "type_cmp"),(mlit "v10"),
        Fun (mlit "v11")
          (Mat (ast.Ident («namespace».Short (mlit "v10")))
             [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v4")],
               Mat (ast.Ident («namespace».Short (mlit "v11")))
                 [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],
                   App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v1"))]),
                  (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v9"), Pvar (mlit "v8")],
               Mat (ast.Ident («namespace».Short (mlit "v11")))
                 [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v5")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v7"), Pvar (mlit "v6")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v9"))], ast.Ident («namespace».Short (mlit "v7"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_list_compare")), ast.Ident («namespace».Short (mlit "v8"))], ast.Ident («namespace».Short (mlit "v6"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])])])])),
       ((mlit "type_list_compare"),(mlit "v7"),
        Fun (mlit "v8")
          (Mat (ast.Ident («namespace».Short (mlit "v7")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],
               Mat (ast.Ident («namespace».Short (mlit "v8")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "Equal"))) []),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
               Mat (ast.Ident («namespace».Short (mlit "v8")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_cmp")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v4"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_list_compare")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])])])]))] (mlit "type_list_compare")

/- HOL4: type_cmp_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«type_cmp»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «Tyvar»)) [Pvar «v4»],
             Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],
                 App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v4»)]; Var (Short «v1»)]);
                (Pcon (SOME (Short «Tyapp»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «Tyapp»)) [Pvar «v9»; Pvar «v8»],
             Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «Tyvar»)) [Pvar «v5»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Tyapp»)) [Pvar «v7»; Pvar «v6»],
                 Mat (App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v9»)]; Var (Short «v7»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_list_compare»); Var (Short «v8»)]; Var (Short «v6»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])]));
     («type_list_compare»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Mat (App Opapp [App Opapp [Var (Short «type_cmp»); Var (Short «v6»)]; Var (Short «v4»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_list_compare»); Var (Short «v5»)]; Var (Short «v3»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])]))] «type_cmp» -/
def type_cmp_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "type_cmp"),(mlit "v10"),
        Fun (mlit "v11")
          (Mat (ast.Ident («namespace».Short (mlit "v10")))
             [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v4")],
               Mat (ast.Ident («namespace».Short (mlit "v11")))
                 [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v1")],
                   App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v1"))]),
                  (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v9"), Pvar (mlit "v8")],
               Mat (ast.Ident («namespace».Short (mlit "v11")))
                 [(Pcon (some («namespace».Short (mlit "Tyvar"))) [Pvar (mlit "v5")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Tyapp"))) [Pvar (mlit "v7"), Pvar (mlit "v6")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v9"))], ast.Ident («namespace».Short (mlit "v7"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_list_compare")), ast.Ident («namespace».Short (mlit "v8"))], ast.Ident («namespace».Short (mlit "v6"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])])])])),
       ((mlit "type_list_compare"),(mlit "v7"),
        Fun (mlit "v8")
          (Mat (ast.Ident («namespace».Short (mlit "v7")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],
               Mat (ast.Ident («namespace».Short (mlit "v8")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "Equal"))) []),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
               Mat (ast.Ident («namespace».Short (mlit "v8")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_cmp")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v4"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_list_compare")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])])])]))] (mlit "type_cmp")

/- HOL4: ml_hol_kernel_funsProg_env_53 = write «type_cmp» type_cmp_v (write «type_list_compare» type_list_compare_v empty_env) -/
def ml_hol_kernel_funsProg_env_53 : sem_env v :=
  write (mlit "type_cmp") type_cmp_v (write (mlit "type_list_compare") type_list_compare_v empty_env)

/- HOL4: term_cmp_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_53
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«term_cmp»,«v41»,
      Fun «v42»
        (Mat (Var (Short «v41»))
           [(Pcon (SOME (Short «Var»)) [Pvar «v10»; Pvar «v9»],
             Mat (Var (Short «v42»))
               [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
                 Mat
                   (App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v10»)]; Var (Short «v2»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_cmp»); Var (Short «v9»)]; Var (Short «v1»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])]);
                (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «Less»)) []);
                (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «Less»)) []);
                (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «Const»)) [Pvar «v20»; Pvar «v19»],
             Mat (Var (Short «v42»))
               [(Pcon (SOME (Short «Var»)) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Const»)) [Pvar «v14»; Pvar «v13»],
                 Mat
                   (App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v20»)]; Var (Short «v14»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «type_cmp»); Var (Short «v19»)]; Var (Short «v13»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])]);
                (Pcon (SOME (Short «Comb»)) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «Less»)) []);
                (Pcon (SOME (Short «Abs»)) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «Comb»)) [Pvar «v30»; Pvar «v29»],
             Mat (Var (Short «v42»))
               [(Pcon (SOME (Short «Var»)) [Pvar «v22»; Pvar «v21»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Const»)) [Pvar «v24»; Pvar «v23»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Comb»)) [Pvar «v26»; Pvar «v25»],
                 Mat (App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v30»)]; Var (Short «v26»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v29»)]; Var (Short «v25»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])]);
                (Pcon (SOME (Short «Abs»)) [Pvar «v28»; Pvar «v27»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «Abs»)) [Pvar «v40»; Pvar «v39»],
             Mat (Var (Short «v42»))
               [(Pcon (SOME (Short «Var»)) [Pvar «v32»; Pvar «v31»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Const»)) [Pvar «v34»; Pvar «v33»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Comb»)) [Pvar «v36»; Pvar «v35»],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «Abs»)) [Pvar «v38»; Pvar «v37»],
                 Mat (App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v40»)]; Var (Short «v38»)])
                   [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                    (Pcon (SOME (Short «Equal»)) [],
                     App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v39»)]; Var (Short «v37»)]);
                    (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])]))] «term_cmp» -/
def term_cmp_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_53
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "term_cmp"),(mlit "v41"),
        Fun (mlit "v42")
          (Mat (ast.Ident («namespace».Short (mlit "v41")))
             [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v10"), Pvar (mlit "v9")],
               Mat (ast.Ident («namespace».Short (mlit "v42")))
                 [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                   Mat
                     (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v10"))], ast.Ident («namespace».Short (mlit "v2"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_cmp")), ast.Ident («namespace».Short (mlit "v9"))], ast.Ident («namespace».Short (mlit "v1"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])]),
                  (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],Con (some («namespace».Short (mlit "Less"))) []),
                  (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],Con (some («namespace».Short (mlit "Less"))) []),
                  (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v20"), Pvar (mlit "v19")],
               Mat (ast.Ident («namespace».Short (mlit "v42")))
                 [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v12"), Pvar (mlit "v11")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v14"), Pvar (mlit "v13")],
                   Mat
                     (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "compare"))), ast.Ident («namespace».Short (mlit "v20"))], ast.Ident («namespace».Short (mlit "v14"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_cmp")), ast.Ident («namespace».Short (mlit "v19"))], ast.Ident («namespace».Short (mlit "v13"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])]),
                  (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v16"), Pvar (mlit "v15")],Con (some («namespace».Short (mlit "Less"))) []),
                  (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v18"), Pvar (mlit "v17")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v30"), Pvar (mlit "v29")],
               Mat (ast.Ident («namespace».Short (mlit "v42")))
                 [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v22"), Pvar (mlit "v21")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v24"), Pvar (mlit "v23")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v26"), Pvar (mlit "v25")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v30"))], ast.Ident («namespace».Short (mlit "v26"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v29"))], ast.Ident («namespace».Short (mlit "v25"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])]),
                  (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v28"), Pvar (mlit "v27")],Con (some («namespace».Short (mlit "Less"))) [])]),
              (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v40"), Pvar (mlit "v39")],
               Mat (ast.Ident («namespace».Short (mlit "v42")))
                 [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v32"), Pvar (mlit "v31")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v34"), Pvar (mlit "v33")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v36"), Pvar (mlit "v35")],Con (some («namespace».Short (mlit "Greater"))) []),
                  (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v38"), Pvar (mlit "v37")],
                   Mat (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v40"))], ast.Ident («namespace».Short (mlit "v38"))])
                     [(Pcon (some («namespace».Short (mlit "Less"))) [],Con (some («namespace».Short (mlit "Less"))) []),
                      (Pcon (some («namespace».Short (mlit "Equal"))) [],
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v39"))], ast.Ident («namespace».Short (mlit "v37"))]),
                      (Pcon (some («namespace».Short (mlit "Greater"))) [],Con (some («namespace».Short (mlit "Greater"))) [])])])]))] (mlit "term_cmp")

/- HOL4: ml_hol_kernel_funsProg_env_54 = write «term_cmp» term_cmp_v ml_hol_kernel_funsProg_env_53 -/
def ml_hol_kernel_funsProg_env_54 : sem_env v :=
  write (mlit "term_cmp") term_cmp_v ml_hol_kernel_funsProg_env_53

/- HOL4: codomain_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_54
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    «v25»
    (Let NONE (Assert (Var (Short «v25»)) (ConsA (Short «Tyvar»)))
       (Mat (Var (Short «v25»))
          [(Pcon (SOME (Short «Tyapp»))
              [Pvar «v20»; Pcon (SOME (Short «::»)) [Pvar «v18»; Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»]]],
            Var (Short «v16»)); (Pvar «v24»,Var (Short «v25»))])) -/
def codomain_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_54
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      (mlit "v25")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v25"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (Mat (ast.Ident («namespace».Short (mlit "v25")))
            [(Pcon (some («namespace».Short (mlit "Tyapp")))
                [Pvar (mlit "v20"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v18"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v16"), Pvar (mlit "v15")]]],
              ast.Ident («namespace».Short (mlit "v16"))), (Pvar (mlit "v24"),ast.Ident («namespace».Short (mlit "v25")))]))

/- HOL4: ml_hol_kernel_funsProg_env_55 = write «codomain» codomain_v ml_hol_kernel_funsProg_env_54 -/
def ml_hol_kernel_funsProg_env_55 : sem_env v :=
  write (mlit "codomain") codomain_v ml_hol_kernel_funsProg_env_54

/- HOL4: typeof_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_55
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«typeof»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Var (Short «v3»));
         (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
          App Opapp [Var (Short «codomain»); App Opapp [Var (Short «typeof»); Var (Short «v6»)]]);
         (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «Tyapp»))
            [Lit (StrLit «fun»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «typeof»); Var (Short «v8»)];
                Con (SOME (Short «::»)) [App Opapp [Var (Short «typeof»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]])])]
    «typeof» -/
def typeof_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_55
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "typeof"),(mlit "v9"),
        Mat (ast.Ident («namespace».Short (mlit "v9")))
          [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],ast.Ident («namespace».Short (mlit "v1"))),
           (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],ast.Ident («namespace».Short (mlit "v3"))),
           (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
            App Opapp [ast.Ident («namespace».Short (mlit "codomain")), App Opapp [ast.Ident («namespace».Short (mlit "typeof")), ast.Ident («namespace».Short (mlit "v6"))]]),
           (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
            Con (some («namespace».Short (mlit "Tyapp")))
              [Lit (StrLit (mlit "fun")),
               Con (some («namespace».Short (mlit "::")))
                 [App Opapp [ast.Ident («namespace».Short (mlit "typeof")), ast.Ident («namespace».Short (mlit "v8"))],
                  Con (some («namespace».Short (mlit "::"))) [App Opapp [ast.Ident («namespace».Short (mlit "typeof")), ast.Ident («namespace».Short (mlit "v7"))], Con (some («namespace».Short (mlit "[]"))) []]]])])]
      (mlit "typeof")

/- HOL4: ml_hol_kernel_funsProg_env_56 = write «typeof» typeof_v ml_hol_kernel_funsProg_env_55 -/
def ml_hol_kernel_funsProg_env_56 : sem_env v :=
  write (mlit "typeof") typeof_v ml_hol_kernel_funsProg_env_55

/- HOL4: ordav_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_56
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«ordav»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v6»)]; Var (Short «v7»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Equality [Var (Short «v6»); Var (Short «v2»)])
                      (If (App Equality [Var (Short «v7»); Var (Short «v1»)]) (Con (SOME (Short «Equal»)) [])
                         (Con (SOME (Short «Less»)) []))
                      (If (App Equality [Var (Short «v7»); Var (Short «v1»)]) (Con (SOME (Short «Greater»)) [])
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «ordav»); Var (Short «v3»)]; Var (Short «v6»)];
                             Var (Short «v7»)])))])])))] «ordav» -/
def ordav_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_56
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "ordav"),(mlit "v5"),
        Fun (mlit "v6")
          (Fun (mlit "v7")
             (Mat (ast.Ident («namespace».Short (mlit "v5")))
                [(Pcon (some («namespace».Short (mlit "[]"))) [],
                  App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v7"))]),
                 (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
                  Mat (ast.Ident («namespace».Short (mlit "v4")))
                    [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                      If (App Equality [ast.Ident («namespace».Short (mlit "v6")), ast.Ident («namespace».Short (mlit "v2"))])
                        (If (App Equality [ast.Ident («namespace».Short (mlit "v7")), ast.Ident («namespace».Short (mlit "v1"))]) (Con (some («namespace».Short (mlit "Equal"))) [])
                           (Con (some («namespace».Short (mlit "Less"))) []))
                        (If (App Equality [ast.Ident («namespace».Short (mlit "v7")), ast.Ident («namespace».Short (mlit "v1"))]) (Con (some («namespace».Short (mlit "Greater"))) [])
                           (App Opapp
                              [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "ordav")), ast.Ident («namespace».Short (mlit "v3"))], ast.Ident («namespace».Short (mlit "v6"))],
                               ast.Ident («namespace».Short (mlit "v7"))])))])])))] (mlit "ordav")

/- HOL4: ml_hol_kernel_funsProg_env_57 = write «ordav» ordav_v ml_hol_kernel_funsProg_env_56 -/
def ml_hol_kernel_funsProg_env_57 : sem_env v :=
  write (mlit "ordav") ordav_v ml_hol_kernel_funsProg_env_56

/- HOL4: orda_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_57
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«orda»,«v43»,
      Fun «v44»
        (Fun «v45»
           (If
              (Log Andalso (App Equality [Var (Short «v44»); Var (Short «v45»)])
                 (App Equality [Var (Short «v43»); Con (SOME (Short «[]»)) []])) (Con (SOME (Short «Equal»)) [])
              (Mat (Var (Short «v44»))
                 [(Pcon (SOME (Short «Var»)) [Pvar «v10»; Pvar «v9»],
                   Mat (Var (Short «v45»))
                     [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «ordav»); Var (Short «v43»)]; Var (Short «v44»)];
                          Var (Short «v45»)]);
                      (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «Less»)) []);
                      (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «Less»)) []);
                      (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «Less»)) [])]);
                  (Pcon (SOME (Short «Const»)) [Pvar «v20»; Pvar «v19»],
                   Mat (Var (Short «v45»))
                     [(Pcon (SOME (Short «Var»)) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Const»)) [Pvar «v14»; Pvar «v13»],
                       App Opapp [App Opapp [Var (Short «term_cmp»); Var (Short «v44»)]; Var (Short «v45»)]);
                      (Pcon (SOME (Short «Comb»)) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «Less»)) []);
                      (Pcon (SOME (Short «Abs»)) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «Less»)) [])]);
                  (Pcon (SOME (Short «Comb»)) [Pvar «v31»; Pvar «v30»],
                   Mat (Var (Short «v45»))
                     [(Pcon (SOME (Short «Var»)) [Pvar «v22»; Pvar «v21»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Const»)) [Pvar «v24»; Pvar «v23»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Comb»)) [Pvar «v27»; Pvar «v26»],
                       Let (SOME «v25»)
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «orda»); Var (Short «v43»)]; Var (Short «v31»)];
                             Var (Short «v27»)])
                         (If (App (Arith Not BoolT) [App Equality [Var (Short «v25»); Con (SOME (Short «Equal»)) []]])
                            (Var (Short «v25»))
                            (App Opapp
                               [App Opapp [App Opapp [Var (Short «orda»); Var (Short «v43»)]; Var (Short «v30»)];
                                Var (Short «v26»)])));
                      (Pcon (SOME (Short «Abs»)) [Pvar «v29»; Pvar «v28»],Con (SOME (Short «Less»)) [])]);
                  (Pcon (SOME (Short «Abs»)) [Pvar «v42»; Pvar «v41»],
                   Mat (Var (Short «v45»))
                     [(Pcon (SOME (Short «Var»)) [Pvar «v33»; Pvar «v32»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Const»)) [Pvar «v35»; Pvar «v34»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Comb»)) [Pvar «v37»; Pvar «v36»],Con (SOME (Short «Greater»)) []);
                      (Pcon (SOME (Short «Abs»)) [Pvar «v40»; Pvar «v39»],
                       Let (SOME «v38»)
                         (App Opapp
                            [App Opapp [Var (Short «type_cmp»); App Opapp [Var (Short «typeof»); Var (Short «v42»)]];
                             App Opapp [Var (Short «typeof»); Var (Short «v40»)]])
                         (If (App (Arith Not BoolT) [App Equality [Var (Short «v38»); Con (SOME (Short «Equal»)) []]])
                            (Var (Short «v38»))
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «orda»);
                                      Con (SOME (Short «::»))
                                        [Con NONE [Var (Short «v42»); Var (Short «v40»)]; Var (Short «v43»)]];
                                   Var (Short «v41»)]; Var (Short «v39»)])))])]))))] «orda» -/
def orda_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_57
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "orda"),(mlit "v43"),
        Fun (mlit "v44")
          (Fun (mlit "v45")
             (If
                (Log Andalso (App Equality [ast.Ident («namespace».Short (mlit "v44")), ast.Ident («namespace».Short (mlit "v45"))])
                   (App Equality [ast.Ident («namespace».Short (mlit "v43")), Con (some («namespace».Short (mlit "[]"))) []])) (Con (some («namespace».Short (mlit "Equal"))) [])
                (Mat (ast.Ident («namespace».Short (mlit "v44")))
                   [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v10"), Pvar (mlit "v9")],
                     Mat (ast.Ident («namespace».Short (mlit "v45")))
                       [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                         App Opapp
                           [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "ordav")), ast.Ident («namespace».Short (mlit "v43"))], ast.Ident («namespace».Short (mlit "v44"))],
                            ast.Ident («namespace».Short (mlit "v45"))]),
                        (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],Con (some («namespace».Short (mlit "Less"))) []),
                        (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],Con (some («namespace».Short (mlit "Less"))) []),
                        (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con (some («namespace».Short (mlit "Less"))) [])]),
                    (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v20"), Pvar (mlit "v19")],
                     Mat (ast.Ident («namespace».Short (mlit "v45")))
                       [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v12"), Pvar (mlit "v11")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v14"), Pvar (mlit "v13")],
                         App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_cmp")), ast.Ident («namespace».Short (mlit "v44"))], ast.Ident («namespace».Short (mlit "v45"))]),
                        (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v16"), Pvar (mlit "v15")],Con (some («namespace».Short (mlit "Less"))) []),
                        (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v18"), Pvar (mlit "v17")],Con (some («namespace».Short (mlit "Less"))) [])]),
                    (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v31"), Pvar (mlit "v30")],
                     Mat (ast.Ident («namespace».Short (mlit "v45")))
                       [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v22"), Pvar (mlit "v21")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v24"), Pvar (mlit "v23")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v27"), Pvar (mlit "v26")],
                         Let (some (mlit "v25"))
                           (App Opapp
                              [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "orda")), ast.Ident («namespace».Short (mlit "v43"))], ast.Ident («namespace».Short (mlit "v31"))],
                               ast.Ident («namespace».Short (mlit "v27"))])
                           (If (App (Arith ast.Not BoolT) [App Equality [ast.Ident («namespace».Short (mlit "v25")), Con (some («namespace».Short (mlit "Equal"))) []]])
                              (ast.Ident («namespace».Short (mlit "v25")))
                              (App Opapp
                                 [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "orda")), ast.Ident («namespace».Short (mlit "v43"))], ast.Ident («namespace».Short (mlit "v30"))],
                                  ast.Ident («namespace».Short (mlit "v26"))]))),
                        (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v29"), Pvar (mlit "v28")],Con (some («namespace».Short (mlit "Less"))) [])]),
                    (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v42"), Pvar (mlit "v41")],
                     Mat (ast.Ident («namespace».Short (mlit "v45")))
                       [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v33"), Pvar (mlit "v32")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v35"), Pvar (mlit "v34")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v37"), Pvar (mlit "v36")],Con (some («namespace».Short (mlit "Greater"))) []),
                        (Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v40"), Pvar (mlit "v39")],
                         Let (some (mlit "v38"))
                           (App Opapp
                              [App Opapp [ast.Ident («namespace».Short (mlit "type_cmp")), App Opapp [ast.Ident («namespace».Short (mlit "typeof")), ast.Ident («namespace».Short (mlit "v42"))]],
                               App Opapp [ast.Ident («namespace».Short (mlit "typeof")), ast.Ident («namespace».Short (mlit "v40"))]])
                           (If (App (Arith ast.Not BoolT) [App Equality [ast.Ident («namespace».Short (mlit "v38")), Con (some («namespace».Short (mlit "Equal"))) []]])
                              (ast.Ident («namespace».Short (mlit "v38")))
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [ast.Ident («namespace».Short (mlit "orda")),
                                        Con (some («namespace».Short (mlit "::")))
                                          [Con none [ast.Ident («namespace».Short (mlit "v42")), ast.Ident («namespace».Short (mlit "v40"))], ast.Ident («namespace».Short (mlit "v43"))]],
                                     ast.Ident («namespace».Short (mlit "v41"))], ast.Ident («namespace».Short (mlit "v39"))])))])]))))] (mlit "orda")

/- HOL4: ml_hol_kernel_funsProg_env_58 = write «orda» orda_v ml_hol_kernel_funsProg_env_57 -/
def ml_hol_kernel_funsProg_env_58 : sem_env v :=
  write (mlit "orda") orda_v ml_hol_kernel_funsProg_env_57

/- HOL4: term_remove_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_58
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«term_remove»,«v6»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v5»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Let (SOME «v2»)
               (App Opapp
                  [App Opapp [App Opapp [Var (Short «orda»); Con (SOME (Short «[]»)) []]; Var (Short «v6»)];
                   Var (Short «v4»)])
               (If (App Equality [Var (Short «v2»); Con (SOME (Short «Greater»)) []])
                  (Let (SOME «v1»)
                     (App Opapp [App Opapp [Var (Short «term_remove»); Var (Short «v6»)]; Var (Short «v3»)])
                     (If (App Equality [Var (Short «v1»); Var (Short «v3»)]) (Var (Short «v5»))
                        (Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)])))
                  (If (App Equality [Var (Short «v2»); Con (SOME (Short «Equal»)) []]) (Var (Short «v3»))
                     (Var (Short «v5»)))))]))] «term_remove» -/
def term_remove_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_58
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "term_remove"),(mlit "v6"),
        Fun (mlit "v5")
          (Mat (ast.Ident («namespace».Short (mlit "v5")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v5"))),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v4"), Pvar (mlit "v3")],
               Let (some (mlit "v2"))
                 (App Opapp
                    [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "orda")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v6"))],
                     ast.Ident («namespace».Short (mlit "v4"))])
                 (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "Greater"))) []])
                    (Let (some (mlit "v1"))
                       (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_remove")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v3"))])
                       (If (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v3"))]) (ast.Ident («namespace».Short (mlit "v5")))
                          (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v1"))])))
                    (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "Equal"))) []]) (ast.Ident («namespace».Short (mlit "v3")))
                       (ast.Ident («namespace».Short (mlit "v5"))))))]))] (mlit "term_remove")

/- HOL4: ml_hol_kernel_funsProg_env_59 = write «term_remove» term_remove_v ml_hol_kernel_funsProg_env_58 -/
def ml_hol_kernel_funsProg_env_59 : sem_env v :=
  write (mlit "term_remove") term_remove_v ml_hol_kernel_funsProg_env_58

/- HOL4: term_union_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_59
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«term_union»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v7»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]);
                (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                 Let (SOME «v1»)
                   (App Opapp
                      [App Opapp [App Opapp [Var (Short «orda»); Con (SOME (Short «[]»)) []]; Var (Short «v5»)];
                       Var (Short «v3»)])
                   (If (App Equality [Var (Short «v1»); Con (SOME (Short «Equal»)) []])
                      (Con (SOME (Short «::»))
                         [Var (Short «v5»);
                          App Opapp [App Opapp [Var (Short «term_union»); Var (Short «v4»)]; Var (Short «v2»)]])
                      (If (App Equality [Var (Short «v1»); Con (SOME (Short «Less»)) []])
                         (Con (SOME (Short «::»))
                            [Var (Short «v5»);
                             App Opapp [App Opapp [Var (Short «term_union»); Var (Short «v4»)]; Var (Short «v7»)]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v3»);
                             App Opapp
                               [App Opapp
                                  [Var (Short «term_union»);
                                   Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]]; Var (Short «v2»)]]))))])]))]
    «term_union» -/
def term_union_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_59
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "term_union"),(mlit "v6"),
        Fun (mlit "v7")
          (Mat (ast.Ident («namespace».Short (mlit "v6")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v7"))),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v5"), Pvar (mlit "v4")],
               Mat (ast.Ident («namespace».Short (mlit "v7")))
                 [(Pcon (some («namespace».Short (mlit "[]"))) [],Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v4"))]),
                  (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],
                   Let (some (mlit "v1"))
                     (App Opapp
                        [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "orda")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v5"))],
                         ast.Ident («namespace».Short (mlit "v3"))])
                     (If (App Equality [ast.Ident («namespace».Short (mlit "v1")), Con (some («namespace».Short (mlit "Equal"))) []])
                        (Con (some («namespace».Short (mlit "::")))
                           [ast.Ident («namespace».Short (mlit "v5")),
                            App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v2"))]])
                        (If (App Equality [ast.Ident («namespace».Short (mlit "v1")), Con (some («namespace».Short (mlit "Less"))) []])
                           (Con (some («namespace».Short (mlit "::")))
                              [ast.Ident («namespace».Short (mlit "v5")),
                               App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v7"))]])
                           (Con (some («namespace».Short (mlit "::")))
                              [ast.Ident («namespace».Short (mlit "v3")),
                               App Opapp
                                 [App Opapp
                                    [ast.Ident («namespace».Short (mlit "term_union")),
                                     Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v4"))]], ast.Ident («namespace».Short (mlit "v2"))]]))))])]))]
      (mlit "term_union")

/- HOL4: ml_hol_kernel_funsProg_env_60 = write «term_union» term_union_v ml_hol_kernel_funsProg_env_59 -/
def ml_hol_kernel_funsProg_env_60 : sem_env v :=
  write (mlit "term_union") term_union_v ml_hol_kernel_funsProg_env_59

/- HOL4: try_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_60
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    «v1»
    (Fun «v3»
       (Fun «v2»
          (Handle (App Opapp [Var (Short «v1»); Var (Short «v3»)])
             [(Pvar «v»,Raise (Con (SOME (Short «Failure»)) [Var (Short «v2»)]))]))) -/
def try_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_60
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      (mlit "v1")
      (Fun (mlit "v3")
         (Fun (mlit "v2")
            (Handle (App Opapp [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v3"))])
               [(Pvar (mlit "v"),Raise (Con (some («namespace».Short (mlit "Failure"))) [ast.Ident («namespace».Short (mlit "v2"))]))])))

/- HOL4: ml_hol_kernel_funsProg_env_61 = write «try» try_v ml_hol_kernel_funsProg_env_60 -/
def ml_hol_kernel_funsProg_env_61 : sem_env v :=
  write (mlit "try") try_v ml_hol_kernel_funsProg_env_60

/- HOL4: assoc_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_61
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«assoc»,«v6»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «not in list»)]));
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 If (App Equality [Var (Short «v6»); Var (Short «v2»)]) (Var (Short «v1»))
                   (App Opapp [App Opapp [Var (Short «assoc»); Var (Short «v6»)]; Var (Short «v3»)]))])]))] «assoc» -/
def assoc_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_61
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "assoc"),(mlit "v6"),
        Fun (mlit "v5")
          (Mat (ast.Ident («namespace».Short (mlit "v5")))
             [(Pcon (some («namespace».Short (mlit "[]"))) (MAP Pvar []),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "not in list"))])),
              (Pcon (some («namespace».Short (mlit "::"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
               Mat (ast.Ident («namespace».Short (mlit "v4")))
                 [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                   If (App Equality [ast.Ident («namespace».Short (mlit "v6")), ast.Ident («namespace».Short (mlit "v2"))]) (ast.Ident («namespace».Short (mlit "v1")))
                     (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "assoc")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v3"))]))])]))] (mlit "assoc")

/- HOL4: ml_hol_kernel_funsProg_env_62 = write «assoc» assoc_v ml_hol_kernel_funsProg_env_61 -/
def ml_hol_kernel_funsProg_env_62 : sem_env v :=
  write (mlit "assoc") assoc_v ml_hol_kernel_funsProg_env_61

/- HOL4: map_1_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_62
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«map_1»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
             Let (SOME «v2») (App Opapp [Var (Short «v5»); Var (Short «v4»)])
               (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «map_1»); Var (Short «v5»)]; Var (Short «v3»)])
                  (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])))]))] «map_1» -/
def map_1_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_62
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "map_1"),(mlit "v5"),
        Fun (mlit "v6")
          (Mat (ast.Ident («namespace».Short (mlit "v6")))
             [(Pcon (some («namespace».Short (mlit "[]"))) (MAP Pvar []),Con (some («namespace».Short (mlit "[]"))) []),
              (Pcon (some («namespace».Short (mlit "::"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
               Let (some (mlit "v2")) (App Opapp [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v4"))])
                 (Let (some (mlit "v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "map_1")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))])
                    (Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))])))]))] (mlit "map_1")

/- HOL4: ml_hol_kernel_funsProg_env_63 = write «map_1» map_1_v ml_hol_kernel_funsProg_env_62 -/
def ml_hol_kernel_funsProg_env_63 : sem_env v :=
  write (mlit "map_1") map_1_v ml_hol_kernel_funsProg_env_62

/- HOL4: forall_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_63
       (merge_env ml_hol_kernel_funsProg_env_52
          (merge_env ml_hol_kernel_funsProg_env_49
             (merge_env ml_hol_kernel_funsProg_env_48
                (merge_env ml_hol_kernel_funsProg_env_41
                   (merge_env ml_hol_kernel_funsProg_env_34
                      (merge_env ml_hol_kernel_funsProg_env_29
                         (merge_env ml_hol_kernel_funsProg_env_26
                            (merge_env ml_hol_kernel_funsProg_env_25
                               (merge_env ml_hol_kernel_funsProg_env_23
                                  (merge_env ml_hol_kernel_funsProg_env_20
                                     (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
    [(«forall»,«v5»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
             Let (SOME «v1») (App Opapp [Var (Short «v5»); Var (Short «v3»)])
               (If (Var (Short «v1»)) (App Opapp [App Opapp [Var (Short «forall»); Var (Short «v5»)]; Var (Short «v2»)])
                  (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))]))] «forall» -/
def forall_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_63
         (merge_env ml_hol_kernel_funsProg_env_52
            (merge_env ml_hol_kernel_funsProg_env_49
               (merge_env ml_hol_kernel_funsProg_env_48
                  (merge_env ml_hol_kernel_funsProg_env_41
                     (merge_env ml_hol_kernel_funsProg_env_34
                        (merge_env ml_hol_kernel_funsProg_env_29
                           (merge_env ml_hol_kernel_funsProg_env_26
                              (merge_env ml_hol_kernel_funsProg_env_25
                                 (merge_env ml_hol_kernel_funsProg_env_23
                                    (merge_env ml_hol_kernel_funsProg_env_20
                                       (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))
      [((mlit "forall"),(mlit "v5"),
        Fun (mlit "v4")
          (Mat (ast.Ident («namespace».Short (mlit "v4")))
             [(Pcon (some («namespace».Short (mlit "[]"))) (MAP Pvar []),App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
              (Pcon (some («namespace».Short (mlit "::"))) (MAP Pvar [(mlit "v3"), (mlit "v2")]),
               Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v3"))])
                 (If (ast.Ident («namespace».Short (mlit "v1"))) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "forall")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v2"))])
                    (App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])))]))] (mlit "forall")

/- HOL4: ml_hol_kernel_funsProg_env_64 = write «forall» forall_v ml_hol_kernel_funsProg_env_63 -/
def ml_hol_kernel_funsProg_env_64 : sem_env v :=
  write (mlit "forall") forall_v ml_hol_kernel_funsProg_env_63

/- HOL4: dest_type_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v4»
    (Let NONE (Assert (Var (Short «v4»)) (ConsA (Short «Tyvar»)))
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tyvar»)) (MAP Pvar [«v1»]),
            Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_type: type variable not a constructor»)]));
           (Pcon (SOME (Short «Tyapp»)) (MAP Pvar [«v3»; «v2»]),Con NONE [Var (Short «v3»); Var (Short «v2»)])])) -/
def dest_type_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v4")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v4"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (Mat (ast.Ident («namespace».Short (mlit "v4")))
            [(Pcon (some («namespace».Short (mlit "Tyvar"))) (MAP Pvar [(mlit "v1")]),
              Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_type: type variable not a constructor"))])),
             (Pcon (some («namespace».Short (mlit "Tyapp"))) (MAP Pvar [(mlit "v3"), (mlit "v2")]),Con none [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))])]))

/- HOL4: ml_hol_kernel_funsProg_env_65 = write «dest_type» dest_type_v empty_env -/
def ml_hol_kernel_funsProg_env_65 : sem_env v :=
  write (mlit "dest_type") dest_type_v empty_env

/- HOL4: dest_vartype_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_65
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v4»
    (Let NONE (Assert (Var (Short «v4»)) (ConsA (Short «Tyvar»)))
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tyvar»)) (MAP Pvar [«v1»]),Var (Short «v1»));
           (Pcon (SOME (Short «Tyapp»)) (MAP Pvar [«v3»; «v2»]),
            Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_vartype: type constructor not a variable»)]))])) -/
def dest_vartype_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_65
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v4")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v4"))) (ConsA («namespace».Short (mlit "Tyvar"))))
         (Mat (ast.Ident («namespace».Short (mlit "v4")))
            [(Pcon (some («namespace».Short (mlit "Tyvar"))) (MAP Pvar [(mlit "v1")]),ast.Ident («namespace».Short (mlit "v1"))),
             (Pcon (some («namespace».Short (mlit "Tyapp"))) (MAP Pvar [(mlit "v3"), (mlit "v2")]),
              Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_vartype: type constructor not a variable"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_66 = write «dest_vartype» dest_vartype_v ml_hol_kernel_funsProg_env_65 -/
def ml_hol_kernel_funsProg_env_66 : sem_env v :=
  write (mlit "dest_vartype") dest_vartype_v ml_hol_kernel_funsProg_env_65

/- HOL4: dest_var_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_66
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Var»)) [Pvar «v8»; Pvar «v7»],Con NONE [Var (Short «v8»); Var (Short «v7»)]);
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_var: not a variable»)]))])) -/
def dest_var_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_66
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con none [ast.Ident («namespace».Short (mlit "v8")), ast.Ident («namespace».Short (mlit "v7"))]),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_var: not a variable"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_67 = write «dest_var» dest_var_v ml_hol_kernel_funsProg_env_66 -/
def ml_hol_kernel_funsProg_env_67 : sem_env v :=
  write (mlit "dest_var") dest_var_v ml_hol_kernel_funsProg_env_66

/- HOL4: dest_const_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_67
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Const»)) [Pvar «v8»; Pvar «v7»],Con NONE [Var (Short «v8»); Var (Short «v7»)]);
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_const: not a constant»)]))])) -/
def dest_const_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_67
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con none [ast.Ident («namespace».Short (mlit "v8")), ast.Ident («namespace».Short (mlit "v7"))]),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_const: not a constant"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_68 = write «dest_const» dest_const_v ml_hol_kernel_funsProg_env_67 -/
def ml_hol_kernel_funsProg_env_68 : sem_env v :=
  write (mlit "dest_const") dest_const_v ml_hol_kernel_funsProg_env_67

/- HOL4: dest_comb_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_68
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],Con NONE [Var (Short «v8»); Var (Short «v7»)]);
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_comb: not a combination»)]))])) -/
def dest_comb_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_68
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con none [ast.Ident («namespace».Short (mlit "v8")), ast.Ident («namespace».Short (mlit "v7"))]),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_comb: not a combination"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_69 = write «dest_comb» dest_comb_v ml_hol_kernel_funsProg_env_68 -/
def ml_hol_kernel_funsProg_env_69 : sem_env v :=
  write (mlit "dest_comb") dest_comb_v ml_hol_kernel_funsProg_env_68

/- HOL4: dest_abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_69
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],Con NONE [Var (Short «v8»); Var (Short «v7»)]);
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_abs: not an abstraction»)]))])) -/
def dest_abs_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_69
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],Con none [ast.Ident («namespace».Short (mlit "v8")), ast.Ident («namespace».Short (mlit "v7"))]),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_abs: not an abstraction"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_70 = write «dest_abs» dest_abs_v ml_hol_kernel_funsProg_env_69 -/
def ml_hol_kernel_funsProg_env_70 : sem_env v :=
  write (mlit "dest_abs") dest_abs_v ml_hol_kernel_funsProg_env_69

/- HOL4: rator_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_70
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],Var (Short «v8»));
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «rator: Not a combination»)]))])) -/
def rator_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_70
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],ast.Ident («namespace».Short (mlit "v8"))),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "rator: Not a combination"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_71 = write «rator» rator_v ml_hol_kernel_funsProg_env_70 -/
def ml_hol_kernel_funsProg_env_71 : sem_env v :=
  write (mlit "rator") rator_v ml_hol_kernel_funsProg_env_70

/- HOL4: rand_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_71
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v13»
    (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Comb»)) [Pvar «v8»; Pvar «v7»],Var (Short «v7»));
           (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «rand: Not a combination»)]))])) -/
def rand_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_71
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v13")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v13")))
            [(Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],ast.Ident («namespace».Short (mlit "v7"))),
             (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "rand: Not a combination"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_72 = write «rand» rand_v ml_hol_kernel_funsProg_env_71 -/
def ml_hol_kernel_funsProg_env_72 : sem_env v :=
  write (mlit "rand") rand_v ml_hol_kernel_funsProg_env_71

/- HOL4: dest_eq_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_72
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v19»
    (Let NONE (Assert (Var (Short «v19»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v19»))
          [(Pcon (SOME (Short «Comb»))
              [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v14»]; Pvar «v12»];
               Pvar «v11»],Con NONE [Var (Short «v12»); Var (Short «v11»)]);
           (Pvar «v18»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_eq»)]))])) -/
def dest_eq_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_72
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v19")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v19"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v19")))
            [(Pcon (some («namespace».Short (mlit "Comb")))
                [Pcon (some («namespace».Short (mlit "Comb"))) [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")], Pvar (mlit "v12")],
                 Pvar (mlit "v11")],Con none [ast.Ident («namespace».Short (mlit "v12")), ast.Ident («namespace».Short (mlit "v11"))]),
             (Pvar (mlit "v18"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "dest_eq"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_73 = write «dest_eq» dest_eq_v ml_hol_kernel_funsProg_env_72 -/
def ml_hol_kernel_funsProg_env_73 : sem_env v :=
  write (mlit "dest_eq") dest_eq_v ml_hol_kernel_funsProg_env_72

/- HOL4: mk_abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_73
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v15»
    (Mat (Var (Short «v15»))
       [(Pcon NONE [Pvar «v14»; Pvar «v13»],
         Let NONE (Assert (Var (Short «v14»)) (ConsA (Short «Const»)))
           (Let NONE (Assert (Var (Short «v13»)) (ConsA (Short «Const»)))
              (Mat (Var (Short «v14»))
                 [(Pcon (SOME (Short «Var»)) [Pvar «v8»; Pvar «v7»],
                   Con (SOME (Short «Abs»)) [Var (Short «v14»); Var (Short «v13»)]);
                  (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «mk_abs: not a variable»)]))])))]) -/
def mk_abs_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_73
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v15")
      (Mat (ast.Ident («namespace».Short (mlit "v15")))
         [(Pcon none [Pvar (mlit "v14"), Pvar (mlit "v13")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v14"))) (ConsA («namespace».Short (mlit "Const"))))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v13"))) (ConsA («namespace».Short (mlit "Const"))))
                (Mat (ast.Ident («namespace».Short (mlit "v14")))
                   [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],
                     Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v14")), ast.Ident («namespace».Short (mlit "v13"))]),
                    (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "mk_abs: not a variable"))]))])))])

/- HOL4: ml_hol_kernel_funsProg_env_74 = write «mk_abs» mk_abs_v ml_hol_kernel_funsProg_env_73 -/
def ml_hol_kernel_funsProg_env_74 : sem_env v :=
  write (mlit "mk_abs") mk_abs_v ml_hol_kernel_funsProg_env_73

/- HOL4: get_type_arity_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_74
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v2»
    (Let NONE (Assert (Var (Short «v2»)) (PrimA StrT))
       (Let (SOME «v1») (App Opderef [Var (Short «the_type_constants»)])
          (App Opapp [App Opapp [Var (Short «assoc»); Var (Short «v2»)]; Var (Short «v1»)]))) -/
def get_type_arity_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_74
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v2")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (PrimA StrT))
         (Let (some (mlit "v1")) (App Opderef [ast.Ident («namespace».Short (mlit "the_type_constants"))])
            (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "assoc")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v1"))])))

/- HOL4: ml_hol_kernel_funsProg_env_75 = write «get_type_arity» get_type_arity_v ml_hol_kernel_funsProg_env_74 -/
def ml_hol_kernel_funsProg_env_75 : sem_env v :=
  write (mlit "get_type_arity") get_type_arity_v ml_hol_kernel_funsProg_env_74

/- HOL4: mk_type_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_75
       (merge_env ml_hol_kernel_funsProg_env_64
          (merge_env ml_hol_kernel_funsProg_env_52
             (merge_env ml_hol_kernel_funsProg_env_49
                (merge_env ml_hol_kernel_funsProg_env_48
                   (merge_env ml_hol_kernel_funsProg_env_41
                      (merge_env ml_hol_kernel_funsProg_env_34
                         (merge_env ml_hol_kernel_funsProg_env_29
                            (merge_env ml_hol_kernel_funsProg_env_26
                               (merge_env ml_hol_kernel_funsProg_env_25
                                  (merge_env ml_hol_kernel_funsProg_env_23
                                     (merge_env ml_hol_kernel_funsProg_env_20
                                        (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
    «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         Let NONE (Assert (Var (Short «v3»)) (PrimA StrT))
           (Let NONE (Assert (Var (Short «v2»)) (ListA (ConsA (Short «Tyvar»))))
              (Let (SOME «v1»)
                 (App Opapp
                    [App Opapp [App Opapp [Var (Short «try»); Var (Short «get_type_arity»)]; Var (Short «v3»)];
                     App Opapp
                       [App Opapp
                          [Var (Long «String» (Short «strcat»));
                           App Opapp
                             [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «mk_type: type »)];
                              Var (Short «v3»)]]; Lit (StrLit « has not been defined»)]])
                 (If
                    (App (Test Equal IntT)
                       [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]])
                    (Con (SOME (Short «Tyapp»)) [Var (Short «v3»); Var (Short «v2»)])
                    (Raise
                       (Con (SOME (Short «Failure»))
                          [App Opapp
                             [App Opapp
                                [Var (Long «String» (Short «strcat»));
                                 Lit (StrLit «mk_type: wrong number of arguments to »)]; Var (Short «v3»)]]))))))]) -/
def mk_type_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_75
         (merge_env ml_hol_kernel_funsProg_env_64
            (merge_env ml_hol_kernel_funsProg_env_52
               (merge_env ml_hol_kernel_funsProg_env_49
                  (merge_env ml_hol_kernel_funsProg_env_48
                     (merge_env ml_hol_kernel_funsProg_env_41
                        (merge_env ml_hol_kernel_funsProg_env_34
                           (merge_env ml_hol_kernel_funsProg_env_29
                              (merge_env ml_hol_kernel_funsProg_env_26
                                 (merge_env ml_hol_kernel_funsProg_env_25
                                    (merge_env ml_hol_kernel_funsProg_env_23
                                       (merge_env ml_hol_kernel_funsProg_env_20
                                          (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))
      (mlit "v4")
      (Mat (ast.Ident («namespace».Short (mlit "v4")))
         [(Pcon none [Pvar (mlit "v3"), Pvar (mlit "v2")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v3"))) (PrimA StrT))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ListA (ConsA («namespace».Short (mlit "Tyvar")))))
                (Let (some (mlit "v1"))
                   (App Opapp
                      [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "try")), ast.Ident («namespace».Short (mlit "get_type_arity"))], ast.Ident («namespace».Short (mlit "v3"))],
                       App Opapp
                         [App Opapp
                            [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                             App Opapp
                               [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))), Lit (StrLit (mlit "mk_type: type "))],
                                ast.Ident («namespace».Short (mlit "v3"))]], Lit (StrLit (mlit " has not been defined"))]])
                   (If
                      (App (Test ast.Equal IntT)
                         [ast.Ident («namespace».Short (mlit "v1")), App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "length"))), ast.Ident («namespace».Short (mlit "v2"))]])
                      (Con (some («namespace».Short (mlit "Tyapp"))) [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))])
                      (Raise
                         (Con (some («namespace».Short (mlit "Failure")))
                            [App Opapp
                               [App Opapp
                                  [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                                   Lit (StrLit (mlit "mk_type: wrong number of arguments to "))], ast.Ident («namespace».Short (mlit "v3"))]]))))))])

/- HOL4: ml_hol_kernel_funsProg_env_76 = write «mk_type» mk_type_v ml_hol_kernel_funsProg_env_75 -/
def ml_hol_kernel_funsProg_env_76 : sem_env v :=
  write (mlit "mk_type") mk_type_v ml_hol_kernel_funsProg_env_75

/- HOL4: mk_fun_ty_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_77
       (merge_env ml_hol_kernel_funsProg_env_76
          (merge_env ml_hol_kernel_funsProg_env_64
             (merge_env ml_hol_kernel_funsProg_env_52
                (merge_env ml_hol_kernel_funsProg_env_49
                   (merge_env ml_hol_kernel_funsProg_env_48
                      (merge_env ml_hol_kernel_funsProg_env_41
                         (merge_env ml_hol_kernel_funsProg_env_34
                            (merge_env ml_hol_kernel_funsProg_env_29
                               (merge_env ml_hol_kernel_funsProg_env_26
                                  (merge_env ml_hol_kernel_funsProg_env_25
                                     (merge_env ml_hol_kernel_funsProg_env_23
                                        (merge_env ml_hol_kernel_funsProg_env_20
                                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
    «v1»
    (Fun «v2»
       (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Tyvar»)))
          (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Tyvar»)))
             (Con (SOME (Short «Tyapp»))
                [Lit (StrLit «fun»);
                 Con (SOME (Short «::»))
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])))) -/
def mk_fun_ty_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_77
         (merge_env ml_hol_kernel_funsProg_env_76
            (merge_env ml_hol_kernel_funsProg_env_64
               (merge_env ml_hol_kernel_funsProg_env_52
                  (merge_env ml_hol_kernel_funsProg_env_49
                     (merge_env ml_hol_kernel_funsProg_env_48
                        (merge_env ml_hol_kernel_funsProg_env_41
                           (merge_env ml_hol_kernel_funsProg_env_34
                              (merge_env ml_hol_kernel_funsProg_env_29
                                 (merge_env ml_hol_kernel_funsProg_env_26
                                    (merge_env ml_hol_kernel_funsProg_env_25
                                       (merge_env ml_hol_kernel_funsProg_env_23
                                          (merge_env ml_hol_kernel_funsProg_env_20
                                             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
      (mlit "v1")
      (Fun (mlit "v2")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Tyvar"))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Tyvar"))))
               (Con (some («namespace».Short (mlit "Tyapp")))
                  [Lit (StrLit (mlit "fun")),
                   Con (some («namespace».Short (mlit "::")))
                     [ast.Ident («namespace».Short (mlit "v1")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]]]))))

/- HOL4: ml_hol_kernel_funsProg_env_78 = write «mk_fun_ty» mk_fun_ty_v ml_hol_kernel_funsProg_env_77 -/
def ml_hol_kernel_funsProg_env_78 : sem_env v :=
  write (mlit "mk_fun_ty") mk_fun_ty_v ml_hol_kernel_funsProg_env_77

/- HOL4: ml_hol_kernel_funsProg_env_79 = write «aty» aty_v ml_hol_kernel_funsProg_env_78 -/
def ml_hol_kernel_funsProg_env_79 : sem_env v :=
  write (mlit "aty") aty_v ml_hol_kernel_funsProg_env_78

/- HOL4: ml_hol_kernel_funsProg_env_80 = write «bty» bty_v ml_hol_kernel_funsProg_env_79 -/
def ml_hol_kernel_funsProg_env_80 : sem_env v :=
  write (mlit "bty") bty_v ml_hol_kernel_funsProg_env_79

/- HOL4: type_of_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_80
       (merge_env ml_hol_kernel_funsProg_env_76
          (merge_env ml_hol_kernel_funsProg_env_64
             (merge_env ml_hol_kernel_funsProg_env_52
                (merge_env ml_hol_kernel_funsProg_env_49
                   (merge_env ml_hol_kernel_funsProg_env_48
                      (merge_env ml_hol_kernel_funsProg_env_41
                         (merge_env ml_hol_kernel_funsProg_env_34
                            (merge_env ml_hol_kernel_funsProg_env_29
                               (merge_env ml_hol_kernel_funsProg_env_26
                                  (merge_env ml_hol_kernel_funsProg_env_25
                                     (merge_env ml_hol_kernel_funsProg_env_23
                                        (merge_env ml_hol_kernel_funsProg_env_20
                                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
    [(«type_of_aux»,«v73»,
      Mat (Var (Short «v73»))
        [(Pcon (SOME (Short «Var»)) [Pvar «v8»; Pvar «v7»],Var (Short «v7»));
         (Pcon (SOME (Short «Const»)) [Pvar «v17»; Pvar «v16»],Var (Short «v16»));
         (Pcon (SOME (Short «Comb»)) [Pvar «v52»; Pvar «v51»],
          Let (SOME «v50») (App Opapp [Var (Short «type_of_aux»); Var (Short «v52»)])
            (Let (SOME «v49») (App Opapp [Var (Short «dest_type»); Var (Short «v50»)])
               (Mat (Var (Short «v49»))
                  [(Pcon NONE
                      [Pvar «v44»;
                       Pcon (SOME (Short «::»)) [Pvar «v42»; Pcon (SOME (Short «::»)) [Pvar «v40»; Pvar «v39»]]],
                    Var (Short «v40»)); (Pvar «v48»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «match»)]))])));
         (Pcon (SOME (Short «Abs»)) [Pcon (SOME (Short «Var»)) [Pvar «v68»; Pvar «v66»]; Pvar «v65»],
          Let (SOME «v64») (App Opapp [Var (Short «type_of_aux»); Var (Short «v65»)])
            (App Opapp [App Opapp [Var (Short «mk_fun_ty»); Var (Short «v66»)]; Var (Short «v64»)]));
         (Pvar «v72»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «match»)]))])] «type_of_aux» -/
def type_of_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_80
         (merge_env ml_hol_kernel_funsProg_env_76
            (merge_env ml_hol_kernel_funsProg_env_64
               (merge_env ml_hol_kernel_funsProg_env_52
                  (merge_env ml_hol_kernel_funsProg_env_49
                     (merge_env ml_hol_kernel_funsProg_env_48
                        (merge_env ml_hol_kernel_funsProg_env_41
                           (merge_env ml_hol_kernel_funsProg_env_34
                              (merge_env ml_hol_kernel_funsProg_env_29
                                 (merge_env ml_hol_kernel_funsProg_env_26
                                    (merge_env ml_hol_kernel_funsProg_env_25
                                       (merge_env ml_hol_kernel_funsProg_env_23
                                          (merge_env ml_hol_kernel_funsProg_env_20
                                             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
      [((mlit "type_of_aux"),(mlit "v73"),
        Mat (ast.Ident («namespace».Short (mlit "v73")))
          [(Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v8"), Pvar (mlit "v7")],ast.Ident («namespace».Short (mlit "v7"))),
           (Pcon (some («namespace».Short (mlit "Const"))) [Pvar (mlit "v17"), Pvar (mlit "v16")],ast.Ident («namespace».Short (mlit "v16"))),
           (Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v52"), Pvar (mlit "v51")],
            Let (some (mlit "v50")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v52"))])
              (Let (some (mlit "v49")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_type")), ast.Ident («namespace».Short (mlit "v50"))])
                 (Mat (ast.Ident («namespace».Short (mlit "v49")))
                    [(Pcon none
                        [Pvar (mlit "v44"),
                         Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v42"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v40"), Pvar (mlit "v39")]]],
                      ast.Ident («namespace».Short (mlit "v40"))), (Pvar (mlit "v48"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "match"))]))]))),
           (Pcon (some («namespace».Short (mlit "Abs"))) [Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v68"), Pvar (mlit "v66")], Pvar (mlit "v65")],
            Let (some (mlit "v64")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v65"))])
              (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "mk_fun_ty")), ast.Ident («namespace».Short (mlit "v66"))], ast.Ident («namespace».Short (mlit "v64"))])),
           (Pvar (mlit "v72"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "match"))]))])] (mlit "type_of_aux")

/- HOL4: ml_hol_kernel_funsProg_env_81 = write «type_of_aux» type_of_v ml_hol_kernel_funsProg_env_80 -/
def ml_hol_kernel_funsProg_env_81 : sem_env v :=
  write (mlit "type_of_aux") type_of_v ml_hol_kernel_funsProg_env_80

/- HOL4: can_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_81
       (merge_env ml_hol_kernel_funsProg_env_76
          (merge_env ml_hol_kernel_funsProg_env_64
             (merge_env ml_hol_kernel_funsProg_env_52
                (merge_env ml_hol_kernel_funsProg_env_49
                   (merge_env ml_hol_kernel_funsProg_env_48
                      (merge_env ml_hol_kernel_funsProg_env_41
                         (merge_env ml_hol_kernel_funsProg_env_34
                            (merge_env ml_hol_kernel_funsProg_env_29
                               (merge_env ml_hol_kernel_funsProg_env_26
                                  (merge_env ml_hol_kernel_funsProg_env_25
                                     (merge_env ml_hol_kernel_funsProg_env_23
                                        (merge_env ml_hol_kernel_funsProg_env_20
                                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
    «v2»
    (Fun «v3»
       (Handle
          (Let (SOME «v1») (App Opapp [Var (Short «v2»); Var (Short «v3»)])
             (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
          [(Pvar «v»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def can_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_81
         (merge_env ml_hol_kernel_funsProg_env_76
            (merge_env ml_hol_kernel_funsProg_env_64
               (merge_env ml_hol_kernel_funsProg_env_52
                  (merge_env ml_hol_kernel_funsProg_env_49
                     (merge_env ml_hol_kernel_funsProg_env_48
                        (merge_env ml_hol_kernel_funsProg_env_41
                           (merge_env ml_hol_kernel_funsProg_env_34
                              (merge_env ml_hol_kernel_funsProg_env_29
                                 (merge_env ml_hol_kernel_funsProg_env_26
                                    (merge_env ml_hol_kernel_funsProg_env_25
                                       (merge_env ml_hol_kernel_funsProg_env_23
                                          (merge_env ml_hol_kernel_funsProg_env_20
                                             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
      (mlit "v2")
      (Fun (mlit "v3")
         (Handle
            (Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v3"))])
               (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]))
            [(Pvar (mlit "v"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))

/- HOL4: ml_hol_kernel_funsProg_env_82 = write «type_of» can_v ml_hol_kernel_funsProg_env_81 -/
def ml_hol_kernel_funsProg_env_82 : sem_env v :=
  write (mlit "type_of") can_v ml_hol_kernel_funsProg_env_81

/- HOL4: image_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_82
       (merge_env ml_hol_kernel_funsProg_env_76
          (merge_env ml_hol_kernel_funsProg_env_64
             (merge_env ml_hol_kernel_funsProg_env_52
                (merge_env ml_hol_kernel_funsProg_env_49
                   (merge_env ml_hol_kernel_funsProg_env_48
                      (merge_env ml_hol_kernel_funsProg_env_41
                         (merge_env ml_hol_kernel_funsProg_env_34
                            (merge_env ml_hol_kernel_funsProg_env_29
                               (merge_env ml_hol_kernel_funsProg_env_26
                                  (merge_env ml_hol_kernel_funsProg_env_25
                                     (merge_env ml_hol_kernel_funsProg_env_23
                                        (merge_env ml_hol_kernel_funsProg_env_20
                                           (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
    [(«image»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Var (Short «v6»));
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
             Let (SOME «v2») (App Opapp [Var (Short «v5»); Var (Short «v4»)])
               (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «image»); Var (Short «v5»)]; Var (Short «v3»)])
                  (If
                     (Log Andalso (App Equality [Var (Short «v2»); Var (Short «v4»)])
                        (App Equality [Var (Short «v1»); Var (Short «v3»)])) (Var (Short «v6»))
                     (App Opapp
                        [App Opapp
                           [Var (Short «term_union»);
                            Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)]))))]))]
    «image» -/
def image_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_82
         (merge_env ml_hol_kernel_funsProg_env_76
            (merge_env ml_hol_kernel_funsProg_env_64
               (merge_env ml_hol_kernel_funsProg_env_52
                  (merge_env ml_hol_kernel_funsProg_env_49
                     (merge_env ml_hol_kernel_funsProg_env_48
                        (merge_env ml_hol_kernel_funsProg_env_41
                           (merge_env ml_hol_kernel_funsProg_env_34
                              (merge_env ml_hol_kernel_funsProg_env_29
                                 (merge_env ml_hol_kernel_funsProg_env_26
                                    (merge_env ml_hol_kernel_funsProg_env_25
                                       (merge_env ml_hol_kernel_funsProg_env_23
                                          (merge_env ml_hol_kernel_funsProg_env_20
                                             (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))
      [((mlit "image"),(mlit "v5"),
        Fun (mlit "v6")
          (Mat (ast.Ident («namespace».Short (mlit "v6")))
             [(Pcon (some («namespace».Short (mlit "[]"))) (MAP Pvar []),ast.Ident («namespace».Short (mlit "v6"))),
              (Pcon (some («namespace».Short (mlit "::"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
               Let (some (mlit "v2")) (App Opapp [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v4"))])
                 (Let (some (mlit "v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "image")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))])
                    (If
                       (Log Andalso (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v4"))])
                          (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "v3"))])) (ast.Ident («namespace».Short (mlit "v6")))
                       (App Opapp
                          [App Opapp
                             [ast.Ident («namespace».Short (mlit "term_union")),
                              Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]], ast.Ident («namespace».Short (mlit "v1"))]))))]))]
      (mlit "image")

/- HOL4: ml_hol_kernel_funsProg_env_83 = write «image» image_v ml_hol_kernel_funsProg_env_82 -/
def ml_hol_kernel_funsProg_env_83 : sem_env v :=
  write (mlit "image") image_v ml_hol_kernel_funsProg_env_82

/- HOL4: call_type_of_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_83
          (merge_env ml_hol_kernel_funsProg_env_76
             (merge_env ml_hol_kernel_funsProg_env_64
                (merge_env ml_hol_kernel_funsProg_env_52
                   (merge_env ml_hol_kernel_funsProg_env_49
                      (merge_env ml_hol_kernel_funsProg_env_48
                         (merge_env ml_hol_kernel_funsProg_env_41
                            (merge_env ml_hol_kernel_funsProg_env_34
                               (merge_env ml_hol_kernel_funsProg_env_29
                                  (merge_env ml_hol_kernel_funsProg_env_26
                                     (merge_env ml_hol_kernel_funsProg_env_25
                                        (merge_env ml_hol_kernel_funsProg_env_23
                                           (merge_env ml_hol_kernel_funsProg_env_20
                                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
    «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
       (App Opapp [Var (Short «type_of_aux»); Var (Short «v1»)])) -/
def call_type_of_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_83
            (merge_env ml_hol_kernel_funsProg_env_76
               (merge_env ml_hol_kernel_funsProg_env_64
                  (merge_env ml_hol_kernel_funsProg_env_52
                     (merge_env ml_hol_kernel_funsProg_env_49
                        (merge_env ml_hol_kernel_funsProg_env_48
                           (merge_env ml_hol_kernel_funsProg_env_41
                              (merge_env ml_hol_kernel_funsProg_env_34
                                 (merge_env ml_hol_kernel_funsProg_env_29
                                    (merge_env ml_hol_kernel_funsProg_env_26
                                       (merge_env ml_hol_kernel_funsProg_env_25
                                          (merge_env ml_hol_kernel_funsProg_env_23
                                             (merge_env ml_hol_kernel_funsProg_env_20
                                                (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
      (mlit "v1")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
         (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v1"))]))

/- HOL4: ml_hol_kernel_funsProg_env_84 = write «call_type_of» call_type_of_v empty_env -/
def ml_hol_kernel_funsProg_env_84 : sem_env v :=
  write (mlit "call_type_of") call_type_of_v empty_env

/- HOL4: get_const_type_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_84
       (merge_env ml_hol_kernel_funsProg_env_83
          (merge_env ml_hol_kernel_funsProg_env_76
             (merge_env ml_hol_kernel_funsProg_env_64
                (merge_env ml_hol_kernel_funsProg_env_52
                   (merge_env ml_hol_kernel_funsProg_env_49
                      (merge_env ml_hol_kernel_funsProg_env_48
                         (merge_env ml_hol_kernel_funsProg_env_41
                            (merge_env ml_hol_kernel_funsProg_env_34
                               (merge_env ml_hol_kernel_funsProg_env_29
                                  (merge_env ml_hol_kernel_funsProg_env_26
                                     (merge_env ml_hol_kernel_funsProg_env_25
                                        (merge_env ml_hol_kernel_funsProg_env_23
                                           (merge_env ml_hol_kernel_funsProg_env_20
                                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
    «v2»
    (Let NONE (Assert (Var (Short «v2»)) (PrimA StrT))
       (Let (SOME «v1») (App Opderef [Var (Short «the_term_constants»)])
          (App Opapp [App Opapp [Var (Short «assoc»); Var (Short «v2»)]; Var (Short «v1»)]))) -/
def get_const_type_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_84
         (merge_env ml_hol_kernel_funsProg_env_83
            (merge_env ml_hol_kernel_funsProg_env_76
               (merge_env ml_hol_kernel_funsProg_env_64
                  (merge_env ml_hol_kernel_funsProg_env_52
                     (merge_env ml_hol_kernel_funsProg_env_49
                        (merge_env ml_hol_kernel_funsProg_env_48
                           (merge_env ml_hol_kernel_funsProg_env_41
                              (merge_env ml_hol_kernel_funsProg_env_34
                                 (merge_env ml_hol_kernel_funsProg_env_29
                                    (merge_env ml_hol_kernel_funsProg_env_26
                                       (merge_env ml_hol_kernel_funsProg_env_25
                                          (merge_env ml_hol_kernel_funsProg_env_23
                                             (merge_env ml_hol_kernel_funsProg_env_20
                                                (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
      (mlit "v2")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (PrimA StrT))
         (Let (some (mlit "v1")) (App Opderef [ast.Ident («namespace».Short (mlit "the_term_constants"))])
            (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "assoc")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v1"))])))

/- HOL4: ml_hol_kernel_funsProg_env_85 = write «get_const_type» get_const_type_v ml_hol_kernel_funsProg_env_84 -/
def ml_hol_kernel_funsProg_env_85 : sem_env v :=
  write (mlit "get_const_type") get_const_type_v ml_hol_kernel_funsProg_env_84

/- HOL4: mk_comb_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_85
       (merge_env ml_hol_kernel_funsProg_env_83
          (merge_env ml_hol_kernel_funsProg_env_76
             (merge_env ml_hol_kernel_funsProg_env_64
                (merge_env ml_hol_kernel_funsProg_env_52
                   (merge_env ml_hol_kernel_funsProg_env_49
                      (merge_env ml_hol_kernel_funsProg_env_48
                         (merge_env ml_hol_kernel_funsProg_env_41
                            (merge_env ml_hol_kernel_funsProg_env_34
                               (merge_env ml_hol_kernel_funsProg_env_29
                                  (merge_env ml_hol_kernel_funsProg_env_26
                                     (merge_env ml_hol_kernel_funsProg_env_25
                                        (merge_env ml_hol_kernel_funsProg_env_23
                                           (merge_env ml_hol_kernel_funsProg_env_20
                                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
    «v17»
    (Mat (Var (Short «v17»))
       [(Pcon NONE [Pvar «v16»; Pvar «v15»],
         Let NONE (Assert (Var (Short «v16»)) (ConsA (Short «Const»)))
           (Let NONE (Assert (Var (Short «v15»)) (ConsA (Short «Const»)))
              (Let (SOME «v14») (App Opapp [Var (Short «type_of_aux»); Var (Short «v16»)])
                 (Let (SOME «v13») (App Opapp [Var (Short «type_of_aux»); Var (Short «v15»)])
                    (Mat (Var (Short «v14»))
                       [(Pcon (SOME (Short «Tyapp»))
                           [Plit (StrLit «fun»);
                            Pcon (SOME (Short «::»))
                              [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]]],
                         If (App Equality [Var (Short «v13»); Var (Short «v8»)])
                           (Con (SOME (Short «Comb»)) [Var (Short «v16»); Var (Short «v15»)])
                           (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «mk_comb: types do not agree»)])));
                        (Pvar «v12»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «mk_comb: types do not agree»)]))])))))]) -/
def mk_comb_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_85
         (merge_env ml_hol_kernel_funsProg_env_83
            (merge_env ml_hol_kernel_funsProg_env_76
               (merge_env ml_hol_kernel_funsProg_env_64
                  (merge_env ml_hol_kernel_funsProg_env_52
                     (merge_env ml_hol_kernel_funsProg_env_49
                        (merge_env ml_hol_kernel_funsProg_env_48
                           (merge_env ml_hol_kernel_funsProg_env_41
                              (merge_env ml_hol_kernel_funsProg_env_34
                                 (merge_env ml_hol_kernel_funsProg_env_29
                                    (merge_env ml_hol_kernel_funsProg_env_26
                                       (merge_env ml_hol_kernel_funsProg_env_25
                                          (merge_env ml_hol_kernel_funsProg_env_23
                                             (merge_env ml_hol_kernel_funsProg_env_20
                                                (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
      (mlit "v17")
      (Mat (ast.Ident («namespace».Short (mlit "v17")))
         [(Pcon none [Pvar (mlit "v16"), Pvar (mlit "v15")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v16"))) (ConsA («namespace».Short (mlit "Const"))))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v15"))) (ConsA («namespace».Short (mlit "Const"))))
                (Let (some (mlit "v14")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v16"))])
                   (Let (some (mlit "v13")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v15"))])
                      (Mat (ast.Ident («namespace».Short (mlit "v14")))
                         [(Pcon (some («namespace».Short (mlit "Tyapp")))
                             [Plit (StrLit (mlit "fun")),
                              Pcon (some («namespace».Short (mlit "::")))
                                [Pvar (mlit "v8"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v7"), Pcon (some («namespace».Short (mlit "[]"))) []]]],
                           If (App Equality [ast.Ident («namespace».Short (mlit "v13")), ast.Ident («namespace».Short (mlit "v8"))])
                             (Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v16")), ast.Ident («namespace».Short (mlit "v15"))])
                             (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "mk_comb: types do not agree"))]))),
                          (Pvar (mlit "v12"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "mk_comb: types do not agree"))]))])))))])

/- HOL4: ml_hol_kernel_funsProg_env_86 = write «mk_comb» mk_comb_v ml_hol_kernel_funsProg_env_85 -/
def ml_hol_kernel_funsProg_env_86 : sem_env v :=
  write (mlit "mk_comb") mk_comb_v ml_hol_kernel_funsProg_env_85

/- HOL4: mk_const_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_86
       (merge_env ml_hol_kernel_funsProg_env_83
          (merge_env ml_hol_kernel_funsProg_env_76
             (merge_env ml_hol_kernel_funsProg_env_64
                (merge_env ml_hol_kernel_funsProg_env_52
                   (merge_env ml_hol_kernel_funsProg_env_49
                      (merge_env ml_hol_kernel_funsProg_env_48
                         (merge_env ml_hol_kernel_funsProg_env_41
                            (merge_env ml_hol_kernel_funsProg_env_34
                               (merge_env ml_hol_kernel_funsProg_env_29
                                  (merge_env ml_hol_kernel_funsProg_env_26
                                     (merge_env ml_hol_kernel_funsProg_env_25
                                        (merge_env ml_hol_kernel_funsProg_env_23
                                           (merge_env ml_hol_kernel_funsProg_env_20
                                              (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
    «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         Let NONE (Assert (Var (Short «v3»)) (PrimA StrT))
           (Let NONE (Assert (Var (Short «v2»)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)])))
              (Let (SOME «v1»)
                 (App Opapp
                    [App Opapp [App Opapp [Var (Short «try»); Var (Short «get_const_type»)]; Var (Short «v3»)];
                     Lit (StrLit «mk_const: not a constant name»)])
                 (Con (SOME (Short «Const»))
                    [Var (Short «v3»);
                     App Opapp [App Opapp [Var (Short «type_subst_aux»); Var (Short «v2»)]; Var (Short «v1»)]]))))]) -/
def mk_const_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_86
         (merge_env ml_hol_kernel_funsProg_env_83
            (merge_env ml_hol_kernel_funsProg_env_76
               (merge_env ml_hol_kernel_funsProg_env_64
                  (merge_env ml_hol_kernel_funsProg_env_52
                     (merge_env ml_hol_kernel_funsProg_env_49
                        (merge_env ml_hol_kernel_funsProg_env_48
                           (merge_env ml_hol_kernel_funsProg_env_41
                              (merge_env ml_hol_kernel_funsProg_env_34
                                 (merge_env ml_hol_kernel_funsProg_env_29
                                    (merge_env ml_hol_kernel_funsProg_env_26
                                       (merge_env ml_hol_kernel_funsProg_env_25
                                          (merge_env ml_hol_kernel_funsProg_env_23
                                             (merge_env ml_hol_kernel_funsProg_env_20
                                                (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))
      (mlit "v4")
      (Mat (ast.Ident («namespace».Short (mlit "v4")))
         [(Pcon none [Pvar (mlit "v3"), Pvar (mlit "v2")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v3"))) (PrimA StrT))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Tyvar")), ConsA («namespace».Short (mlit "Tyvar"))])))
                (Let (some (mlit "v1"))
                   (App Opapp
                      [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "try")), ast.Ident («namespace».Short (mlit "get_const_type"))], ast.Ident («namespace».Short (mlit "v3"))],
                       Lit (StrLit (mlit "mk_const: not a constant name"))])
                   (Con (some («namespace».Short (mlit "Const")))
                      [ast.Ident («namespace».Short (mlit "v3")),
                       App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_subst_aux")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v1"))]]))))])

/- HOL4: ml_hol_kernel_funsProg_env_87 = write «mk_const» mk_const_v ml_hol_kernel_funsProg_env_86 -/
def ml_hol_kernel_funsProg_env_87 : sem_env v :=
  write (mlit "mk_const") mk_const_v ml_hol_kernel_funsProg_env_86

/- HOL4: check_for_dups_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_87
          (merge_env ml_hol_kernel_funsProg_env_83
             (merge_env ml_hol_kernel_funsProg_env_76
                (merge_env ml_hol_kernel_funsProg_env_64
                   (merge_env ml_hol_kernel_funsProg_env_52
                      (merge_env ml_hol_kernel_funsProg_env_49
                         (merge_env ml_hol_kernel_funsProg_env_48
                            (merge_env ml_hol_kernel_funsProg_env_41
                               (merge_env ml_hol_kernel_funsProg_env_34
                                  (merge_env ml_hol_kernel_funsProg_env_29
                                     (merge_env ml_hol_kernel_funsProg_env_26
                                        (merge_env ml_hol_kernel_funsProg_env_25
                                           (merge_env ml_hol_kernel_funsProg_env_23
                                              (merge_env ml_hol_kernel_funsProg_env_20
                                                 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
    [(«check_for_dups»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con NONE []);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v2»; «v1»]),
             If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)]; Var (Short «v3»)])
               (Raise
                  (Con (SOME (Short «Failure»))
                     [App Opapp
                        [App Opapp
                           [Var (Long «String» (Short «strcat»));
                            App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «add_constants: »)];
                               Var (Short «v2»)]]; Lit (StrLit « appears twice or has already been declared»)]]))
               (App Opapp
                  [App Opapp [Var (Short «check_for_dups»); Var (Short «v1»)];
                   Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]]))]))] «check_for_dups» -/
def check_for_dups_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_87
            (merge_env ml_hol_kernel_funsProg_env_83
               (merge_env ml_hol_kernel_funsProg_env_76
                  (merge_env ml_hol_kernel_funsProg_env_64
                     (merge_env ml_hol_kernel_funsProg_env_52
                        (merge_env ml_hol_kernel_funsProg_env_49
                           (merge_env ml_hol_kernel_funsProg_env_48
                              (merge_env ml_hol_kernel_funsProg_env_41
                                 (merge_env ml_hol_kernel_funsProg_env_34
                                    (merge_env ml_hol_kernel_funsProg_env_29
                                       (merge_env ml_hol_kernel_funsProg_env_26
                                          (merge_env ml_hol_kernel_funsProg_env_25
                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
      [((mlit "check_for_dups"),(mlit "v4"),
        Fun (mlit "v3")
          (Mat (ast.Ident («namespace».Short (mlit "v4")))
             [(Pcon (some («namespace».Short (mlit "[]"))) (MAP Pvar []),Con none []),
              (Pcon (some («namespace».Short (mlit "::"))) (MAP Pvar [(mlit "v2"), (mlit "v1")]),
               If (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "member"))), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v3"))])
                 (Raise
                    (Con (some («namespace».Short (mlit "Failure")))
                       [App Opapp
                          [App Opapp
                             [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                              App Opapp
                                [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))), Lit (StrLit (mlit "add_constants: "))],
                                 ast.Ident («namespace».Short (mlit "v2"))]], Lit (StrLit (mlit " appears twice or has already been declared"))]]))
                 (App Opapp
                    [App Opapp [ast.Ident («namespace».Short (mlit "check_for_dups")), ast.Ident («namespace».Short (mlit "v1"))],
                     Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v3"))]]))]))] (mlit "check_for_dups")

/- HOL4: ml_hol_kernel_funsProg_env_88 = write «check_for_dups» check_for_dups_v empty_env -/
def ml_hol_kernel_funsProg_env_88 : sem_env v :=
  write (mlit "check_for_dups") check_for_dups_v empty_env

/- HOL4: add_constants_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_88
       (merge_env ml_hol_kernel_funsProg_env_87
          (merge_env ml_hol_kernel_funsProg_env_83
             (merge_env ml_hol_kernel_funsProg_env_76
                (merge_env ml_hol_kernel_funsProg_env_64
                   (merge_env ml_hol_kernel_funsProg_env_52
                      (merge_env ml_hol_kernel_funsProg_env_49
                         (merge_env ml_hol_kernel_funsProg_env_48
                            (merge_env ml_hol_kernel_funsProg_env_41
                               (merge_env ml_hol_kernel_funsProg_env_34
                                  (merge_env ml_hol_kernel_funsProg_env_29
                                     (merge_env ml_hol_kernel_funsProg_env_26
                                        (merge_env ml_hol_kernel_funsProg_env_25
                                           (merge_env ml_hol_kernel_funsProg_env_23
                                              (merge_env ml_hol_kernel_funsProg_env_20
                                                 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
    «v3»
    (Let (SOME «v2») (App Opderef [Var (Short «the_term_constants»)])
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp
                [Var (Short «check_for_dups»);
                 App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v3»)]];
              App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v2»)]])
          (App Opassign [Var (Short «the_term_constants»); App ListAppend [Var (Short «v3»); Var (Short «v2»)]]))) -/
def add_constants_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_88
         (merge_env ml_hol_kernel_funsProg_env_87
            (merge_env ml_hol_kernel_funsProg_env_83
               (merge_env ml_hol_kernel_funsProg_env_76
                  (merge_env ml_hol_kernel_funsProg_env_64
                     (merge_env ml_hol_kernel_funsProg_env_52
                        (merge_env ml_hol_kernel_funsProg_env_49
                           (merge_env ml_hol_kernel_funsProg_env_48
                              (merge_env ml_hol_kernel_funsProg_env_41
                                 (merge_env ml_hol_kernel_funsProg_env_34
                                    (merge_env ml_hol_kernel_funsProg_env_29
                                       (merge_env ml_hol_kernel_funsProg_env_26
                                          (merge_env ml_hol_kernel_funsProg_env_25
                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
      (mlit "v3")
      (Let (some (mlit "v2")) (App Opderef [ast.Ident («namespace».Short (mlit "the_term_constants"))])
         (Let (some (mlit "v1"))
            (App Opapp
               [App Opapp
                  [ast.Ident («namespace».Short (mlit "check_for_dups")),
                   App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))), ast.Ident («namespace».Short (mlit "fst"))], ast.Ident («namespace».Short (mlit "v3"))]],
                App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))), ast.Ident («namespace».Short (mlit "fst"))], ast.Ident («namespace».Short (mlit "v2"))]])
            (App Opassign [ast.Ident («namespace».Short (mlit "the_term_constants")), App ListAppend [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))]])))

/- HOL4: ml_hol_kernel_funsProg_env_89 = write «add_constants» add_constants_v ml_hol_kernel_funsProg_env_88 -/
def ml_hol_kernel_funsProg_env_89 : sem_env v :=
  write (mlit "add_constants") add_constants_v ml_hol_kernel_funsProg_env_88

/- HOL4: add_def_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_89
       (merge_env ml_hol_kernel_funsProg_env_87
          (merge_env ml_hol_kernel_funsProg_env_83
             (merge_env ml_hol_kernel_funsProg_env_76
                (merge_env ml_hol_kernel_funsProg_env_64
                   (merge_env ml_hol_kernel_funsProg_env_52
                      (merge_env ml_hol_kernel_funsProg_env_49
                         (merge_env ml_hol_kernel_funsProg_env_48
                            (merge_env ml_hol_kernel_funsProg_env_41
                               (merge_env ml_hol_kernel_funsProg_env_34
                                  (merge_env ml_hol_kernel_funsProg_env_29
                                     (merge_env ml_hol_kernel_funsProg_env_26
                                        (merge_env ml_hol_kernel_funsProg_env_25
                                           (merge_env ml_hol_kernel_funsProg_env_23
                                              (merge_env ml_hol_kernel_funsProg_env_20
                                                 (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
    «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «the_context»)])
       (App Opassign [Var (Short «the_context»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])) -/
def add_def_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_89
         (merge_env ml_hol_kernel_funsProg_env_87
            (merge_env ml_hol_kernel_funsProg_env_83
               (merge_env ml_hol_kernel_funsProg_env_76
                  (merge_env ml_hol_kernel_funsProg_env_64
                     (merge_env ml_hol_kernel_funsProg_env_52
                        (merge_env ml_hol_kernel_funsProg_env_49
                           (merge_env ml_hol_kernel_funsProg_env_48
                              (merge_env ml_hol_kernel_funsProg_env_41
                                 (merge_env ml_hol_kernel_funsProg_env_34
                                    (merge_env ml_hol_kernel_funsProg_env_29
                                       (merge_env ml_hol_kernel_funsProg_env_26
                                          (merge_env ml_hol_kernel_funsProg_env_25
                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                   (merge_env empty_env (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))
      (mlit "v2")
      (Let (some (mlit "v1")) (App Opderef [ast.Ident («namespace».Short (mlit "the_context"))])
         (App Opassign [ast.Ident («namespace».Short (mlit "the_context")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))]]))

/- HOL4: ml_hol_kernel_funsProg_env_90 = write «add_def» add_def_v ml_hol_kernel_funsProg_env_89 -/
def ml_hol_kernel_funsProg_env_90 : sem_env v :=
  write (mlit "add_def") add_def_v ml_hol_kernel_funsProg_env_89

/- HOL4: new_constant_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_90
          (merge_env ml_hol_kernel_funsProg_env_87
             (merge_env ml_hol_kernel_funsProg_env_83
                (merge_env ml_hol_kernel_funsProg_env_76
                   (merge_env ml_hol_kernel_funsProg_env_64
                      (merge_env ml_hol_kernel_funsProg_env_52
                         (merge_env ml_hol_kernel_funsProg_env_49
                            (merge_env ml_hol_kernel_funsProg_env_48
                               (merge_env ml_hol_kernel_funsProg_env_41
                                  (merge_env ml_hol_kernel_funsProg_env_34
                                     (merge_env ml_hol_kernel_funsProg_env_29
                                        (merge_env ml_hol_kernel_funsProg_env_26
                                           (merge_env ml_hol_kernel_funsProg_env_25
                                              (merge_env ml_hol_kernel_funsProg_env_23
                                                 (merge_env ml_hol_kernel_funsProg_env_20
                                                    (merge_env empty_env
                                                       (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))
    «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         Let NONE (Assert (Var (Short «v3»)) (PrimA StrT))
           (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Tyvar»)))
              (Let (SOME «v1»)
                 (App Opapp
                    [Var (Short «add_constants»);
                     Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]])
                 (App Opapp [Var (Short «add_def»); Con (SOME (Short «Newconst»)) [Var (Short «v3»); Var (Short «v2»)]]))))]) -/
def new_constant_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_90
            (merge_env ml_hol_kernel_funsProg_env_87
               (merge_env ml_hol_kernel_funsProg_env_83
                  (merge_env ml_hol_kernel_funsProg_env_76
                     (merge_env ml_hol_kernel_funsProg_env_64
                        (merge_env ml_hol_kernel_funsProg_env_52
                           (merge_env ml_hol_kernel_funsProg_env_49
                              (merge_env ml_hol_kernel_funsProg_env_48
                                 (merge_env ml_hol_kernel_funsProg_env_41
                                    (merge_env ml_hol_kernel_funsProg_env_34
                                       (merge_env ml_hol_kernel_funsProg_env_29
                                          (merge_env ml_hol_kernel_funsProg_env_26
                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                         (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))
      (mlit "v4")
      (Mat (ast.Ident («namespace».Short (mlit "v4")))
         [(Pcon none [Pvar (mlit "v3"), Pvar (mlit "v2")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v3"))) (PrimA StrT))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Tyvar"))))
                (Let (some (mlit "v1"))
                   (App Opapp
                      [ast.Ident («namespace».Short (mlit "add_constants")),
                       Con (some («namespace».Short (mlit "::"))) [Con none [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))], Con (some («namespace».Short (mlit "[]"))) []]])
                   (App Opapp [ast.Ident («namespace».Short (mlit "add_def")), Con (some («namespace».Short (mlit "Newconst"))) [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))]]))))])

/- HOL4: ml_hol_kernel_funsProg_env_91 = write «new_constant» new_constant_v empty_env -/
def ml_hol_kernel_funsProg_env_91 : sem_env v :=
  write (mlit "new_constant") new_constant_v empty_env

/- HOL4: add_type_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_91
          (merge_env ml_hol_kernel_funsProg_env_90
             (merge_env ml_hol_kernel_funsProg_env_87
                (merge_env ml_hol_kernel_funsProg_env_83
                   (merge_env ml_hol_kernel_funsProg_env_76
                      (merge_env ml_hol_kernel_funsProg_env_64
                         (merge_env ml_hol_kernel_funsProg_env_52
                            (merge_env ml_hol_kernel_funsProg_env_49
                               (merge_env ml_hol_kernel_funsProg_env_48
                                  (merge_env ml_hol_kernel_funsProg_env_41
                                     (merge_env ml_hol_kernel_funsProg_env_34
                                        (merge_env ml_hol_kernel_funsProg_env_29
                                           (merge_env ml_hol_kernel_funsProg_env_26
                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                 (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                       (merge_env empty_env
                                                          (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))
    «v5»
    (Mat (Var (Short «v5»))
       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
         Let (SOME «v2») (App Opapp [App Opapp [Var (Short «type_of»); Var (Short «get_type_arity»)]; Var (Short «v4»)])
           (If (Var (Short «v2»))
              (Raise
                 (Con (SOME (Short «Failure»))
                    [App Opapp
                       [App Opapp
                          [Var (Long «String» (Short «strcat»));
                           App Opapp
                             [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «new_type: »)];
                              Var (Short «v4»)]]; Lit (StrLit « has already been declared»)]]))
              (Let (SOME «v1») (App Opderef [Var (Short «the_type_constants»)])
                 (App Opassign
                    [Var (Short «the_type_constants»);
                     Con (SOME (Short «::»)) [Con NONE [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v1»)]]))))]) -/
def add_type_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_91
            (merge_env ml_hol_kernel_funsProg_env_90
               (merge_env ml_hol_kernel_funsProg_env_87
                  (merge_env ml_hol_kernel_funsProg_env_83
                     (merge_env ml_hol_kernel_funsProg_env_76
                        (merge_env ml_hol_kernel_funsProg_env_64
                           (merge_env ml_hol_kernel_funsProg_env_52
                              (merge_env ml_hol_kernel_funsProg_env_49
                                 (merge_env ml_hol_kernel_funsProg_env_48
                                    (merge_env ml_hol_kernel_funsProg_env_41
                                       (merge_env ml_hol_kernel_funsProg_env_34
                                          (merge_env ml_hol_kernel_funsProg_env_29
                                             (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                   (merge_env ml_hol_kernel_funsProg_env_23
                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                         (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))
      (mlit "v5")
      (Mat (ast.Ident («namespace».Short (mlit "v5")))
         [(Pcon none [Pvar (mlit "v4"), Pvar (mlit "v3")],
           Let (some (mlit "v2")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_of")), ast.Ident («namespace».Short (mlit "get_type_arity"))], ast.Ident («namespace».Short (mlit "v4"))])
             (If (ast.Ident («namespace».Short (mlit "v2")))
                (Raise
                   (Con (some («namespace».Short (mlit "Failure")))
                      [App Opapp
                         [App Opapp
                            [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                             App Opapp
                               [App Opapp [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))), Lit (StrLit (mlit "new_type: "))],
                                ast.Ident («namespace».Short (mlit "v4"))]], Lit (StrLit (mlit " has already been declared"))]]))
                (Let (some (mlit "v1")) (App Opderef [ast.Ident («namespace».Short (mlit "the_type_constants"))])
                   (App Opassign
                      [ast.Ident («namespace».Short (mlit "the_type_constants")),
                       Con (some («namespace».Short (mlit "::"))) [Con none [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v3"))], ast.Ident («namespace».Short (mlit "v1"))]]))))])

/- HOL4: ml_hol_kernel_funsProg_env_92 = write «add_type» add_type_v empty_env -/
def ml_hol_kernel_funsProg_env_92 : sem_env v :=
  write (mlit "add_type") add_type_v empty_env

/- HOL4: new_type_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_92
       (merge_env ml_hol_kernel_funsProg_env_91
          (merge_env ml_hol_kernel_funsProg_env_90
             (merge_env ml_hol_kernel_funsProg_env_87
                (merge_env ml_hol_kernel_funsProg_env_83
                   (merge_env ml_hol_kernel_funsProg_env_76
                      (merge_env ml_hol_kernel_funsProg_env_64
                         (merge_env ml_hol_kernel_funsProg_env_52
                            (merge_env ml_hol_kernel_funsProg_env_49
                               (merge_env ml_hol_kernel_funsProg_env_48
                                  (merge_env ml_hol_kernel_funsProg_env_41
                                     (merge_env ml_hol_kernel_funsProg_env_34
                                        (merge_env ml_hol_kernel_funsProg_env_29
                                           (merge_env ml_hol_kernel_funsProg_env_26
                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                 (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                       (merge_env empty_env
                                                          (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))
    «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         Let (SOME «v1») (App Opapp [Var (Short «add_type»); Con NONE [Var (Short «v3»); Var (Short «v2»)]])
           (App Opapp [Var (Short «add_def»); Con (SOME (Short «Newtype»)) [Var (Short «v3»); Var (Short «v2»)]]))]) -/
def new_type_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_92
         (merge_env ml_hol_kernel_funsProg_env_91
            (merge_env ml_hol_kernel_funsProg_env_90
               (merge_env ml_hol_kernel_funsProg_env_87
                  (merge_env ml_hol_kernel_funsProg_env_83
                     (merge_env ml_hol_kernel_funsProg_env_76
                        (merge_env ml_hol_kernel_funsProg_env_64
                           (merge_env ml_hol_kernel_funsProg_env_52
                              (merge_env ml_hol_kernel_funsProg_env_49
                                 (merge_env ml_hol_kernel_funsProg_env_48
                                    (merge_env ml_hol_kernel_funsProg_env_41
                                       (merge_env ml_hol_kernel_funsProg_env_34
                                          (merge_env ml_hol_kernel_funsProg_env_29
                                             (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                   (merge_env ml_hol_kernel_funsProg_env_23
                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                         (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))
      (mlit "v4")
      (Mat (ast.Ident («namespace».Short (mlit "v4")))
         [(Pcon none [Pvar (mlit "v3"), Pvar (mlit "v2")],
           Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "add_type")), Con none [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))]])
             (App Opapp [ast.Ident («namespace».Short (mlit "add_def")), Con (some («namespace».Short (mlit "Newtype"))) [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v2"))]]))])

/- HOL4: ml_hol_kernel_funsProg_env_93 = write «new_type_num» new_type_v ml_hol_kernel_funsProg_env_92 -/
def ml_hol_kernel_funsProg_env_93 : sem_env v :=
  write (mlit "new_type_num") new_type_v ml_hol_kernel_funsProg_env_92

/- HOL4: call_new_type_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_93
          (merge_env ml_hol_kernel_funsProg_env_91
             (merge_env ml_hol_kernel_funsProg_env_90
                (merge_env ml_hol_kernel_funsProg_env_87
                   (merge_env ml_hol_kernel_funsProg_env_83
                      (merge_env ml_hol_kernel_funsProg_env_76
                         (merge_env ml_hol_kernel_funsProg_env_64
                            (merge_env ml_hol_kernel_funsProg_env_52
                               (merge_env ml_hol_kernel_funsProg_env_49
                                  (merge_env ml_hol_kernel_funsProg_env_48
                                     (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                           (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                 (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                       (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                             (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Let NONE (Assert (Var (Short «v2»)) (PrimA StrT))
           (If (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Var (Short «v1»)])
              (App Opapp
                 [Var (Short «new_type_num»);
                  Con NONE
                    [Var (Short «v2»);
                     Let (SOME «k») (Var (Short «v1»))
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))]])
              (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «negative arity»)]))))]) -/
def call_new_type_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_93
            (merge_env ml_hol_kernel_funsProg_env_91
               (merge_env ml_hol_kernel_funsProg_env_90
                  (merge_env ml_hol_kernel_funsProg_env_87
                     (merge_env ml_hol_kernel_funsProg_env_83
                        (merge_env ml_hol_kernel_funsProg_env_76
                           (merge_env ml_hol_kernel_funsProg_env_64
                              (merge_env ml_hol_kernel_funsProg_env_52
                                 (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                       (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                               (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
      (mlit "v3")
      (Mat (ast.Ident («namespace».Short (mlit "v3")))
         [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (PrimA StrT))
             (If (App (Test (Compare Leq) IntT) [Lit (IntLit 0), ast.Ident («namespace».Short (mlit "v1"))])
                (App Opapp
                   [ast.Ident («namespace».Short (mlit "new_type_num")),
                    Con none
                      [ast.Ident («namespace».Short (mlit "v2")),
                       Let (some (mlit "k")) (ast.Ident («namespace».Short (mlit "v1")))
                         (If (App (Test (Compare ast.Lt) IntT) [ast.Ident («namespace».Short (mlit "k")), Lit (IntLit 0)])
                            (App (Arith ast.Sub IntT) [Lit (IntLit 0), ast.Ident («namespace».Short (mlit "k"))]) (ast.Ident («namespace».Short (mlit "k"))))]])
                (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "negative arity"))]))))])

/- HOL4: ml_hol_kernel_funsProg_env_94 = write «new_type» call_new_type_v empty_env -/
def ml_hol_kernel_funsProg_env_94 : sem_env v :=
  write (mlit "new_type") call_new_type_v empty_env

/- HOL4: eq_mp_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_94
       (merge_env ml_hol_kernel_funsProg_env_93
          (merge_env ml_hol_kernel_funsProg_env_91
             (merge_env ml_hol_kernel_funsProg_env_90
                (merge_env ml_hol_kernel_funsProg_env_87
                   (merge_env ml_hol_kernel_funsProg_env_83
                      (merge_env ml_hol_kernel_funsProg_env_76
                         (merge_env ml_hol_kernel_funsProg_env_64
                            (merge_env ml_hol_kernel_funsProg_env_52
                               (merge_env ml_hol_kernel_funsProg_env_49
                                  (merge_env ml_hol_kernel_funsProg_env_48
                                     (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                           (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                 (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                       (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                             (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
    «v24»
    (Fun «v23»
       (Mat (Var (Short «v24»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v22»; «v21»]),
            Mat (Var (Short «v23»))
              [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v20»; «v19»]),
                Mat (Var (Short «v21»))
                  [(Pcon (SOME (Short «Comb»))
                      [Pcon (SOME (Short «Comb»))
                         [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v14»]; Pvar «v12»]; Pvar «v11»],
                    If (App Opapp [App Opapp [Var (Short «aconv»); Var (Short «v12»)]; Var (Short «v19»)])
                      (Con (SOME (Short «Sequent»))
                         [App Opapp [App Opapp [Var (Short «term_union»); Var (Short «v22»)]; Var (Short «v20»)];
                          Var (Short «v11»)]) (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «EQ_MP»)])));
                   (Pvar «v18»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «EQ_MP»)]))])])])) -/
def eq_mp_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_94
         (merge_env ml_hol_kernel_funsProg_env_93
            (merge_env ml_hol_kernel_funsProg_env_91
               (merge_env ml_hol_kernel_funsProg_env_90
                  (merge_env ml_hol_kernel_funsProg_env_87
                     (merge_env ml_hol_kernel_funsProg_env_83
                        (merge_env ml_hol_kernel_funsProg_env_76
                           (merge_env ml_hol_kernel_funsProg_env_64
                              (merge_env ml_hol_kernel_funsProg_env_52
                                 (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                       (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                               (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
      (mlit "v24")
      (Fun (mlit "v23")
         (Mat (ast.Ident («namespace».Short (mlit "v24")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v22"), (mlit "v21")]),
              Mat (ast.Ident («namespace».Short (mlit "v23")))
                [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v20"), (mlit "v19")]),
                  Mat (ast.Ident («namespace».Short (mlit "v21")))
                    [(Pcon (some («namespace».Short (mlit "Comb")))
                        [Pcon (some («namespace».Short (mlit "Comb")))
                           [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")], Pvar (mlit "v12")], Pvar (mlit "v11")],
                      If (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "aconv")), ast.Ident («namespace».Short (mlit "v12"))], ast.Ident («namespace».Short (mlit "v19"))])
                        (Con (some («namespace».Short (mlit "Sequent")))
                           [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v22"))], ast.Ident («namespace».Short (mlit "v20"))],
                            ast.Ident («namespace».Short (mlit "v11"))]) (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "EQ_MP"))]))),
                     (Pvar (mlit "v18"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "EQ_MP"))]))])])]))

/- HOL4: ml_hol_kernel_funsProg_env_95 = write «EQ_MP» eq_mp_v ml_hol_kernel_funsProg_env_94 -/
def ml_hol_kernel_funsProg_env_95 : sem_env v :=
  write (mlit "EQ_MP") eq_mp_v ml_hol_kernel_funsProg_env_94

/- HOL4: assume_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_95
       (merge_env ml_hol_kernel_funsProg_env_93
          (merge_env ml_hol_kernel_funsProg_env_91
             (merge_env ml_hol_kernel_funsProg_env_90
                (merge_env ml_hol_kernel_funsProg_env_87
                   (merge_env ml_hol_kernel_funsProg_env_83
                      (merge_env ml_hol_kernel_funsProg_env_76
                         (merge_env ml_hol_kernel_funsProg_env_64
                            (merge_env ml_hol_kernel_funsProg_env_52
                               (merge_env ml_hol_kernel_funsProg_env_49
                                  (merge_env ml_hol_kernel_funsProg_env_48
                                     (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                           (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                 (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                       (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                             (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
    «v2»
    (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
       (Let (SOME «v1») (App Opapp [Var (Short «type_of_aux»); Var (Short «v2»)])
          (If (App Equality [Var (Short «v1»); Var (Short «bool_ty»)])
             (Con (SOME (Short «Sequent»))
                [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]; Var (Short «v2»)])
             (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ASSUME: not a proposition»)]))))) -/
def assume_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_95
         (merge_env ml_hol_kernel_funsProg_env_93
            (merge_env ml_hol_kernel_funsProg_env_91
               (merge_env ml_hol_kernel_funsProg_env_90
                  (merge_env ml_hol_kernel_funsProg_env_87
                     (merge_env ml_hol_kernel_funsProg_env_83
                        (merge_env ml_hol_kernel_funsProg_env_76
                           (merge_env ml_hol_kernel_funsProg_env_64
                              (merge_env ml_hol_kernel_funsProg_env_52
                                 (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                       (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                               (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
      (mlit "v2")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
         (Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v2"))])
            (If (App Equality [ast.Ident («namespace».Short (mlit "v1")), ast.Ident («namespace».Short (mlit "bool_ty"))])
               (Con (some («namespace».Short (mlit "Sequent")))
                  [Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v2"))])
               (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ASSUME: not a proposition"))])))))

/- HOL4: ml_hol_kernel_funsProg_env_96 = write «ASSUME» assume_v ml_hol_kernel_funsProg_env_95 -/
def ml_hol_kernel_funsProg_env_96 : sem_env v :=
  write (mlit "ASSUME") assume_v ml_hol_kernel_funsProg_env_95

/- HOL4: new_axiom_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_96
       (merge_env ml_hol_kernel_funsProg_env_93
          (merge_env ml_hol_kernel_funsProg_env_91
             (merge_env ml_hol_kernel_funsProg_env_90
                (merge_env ml_hol_kernel_funsProg_env_87
                   (merge_env ml_hol_kernel_funsProg_env_83
                      (merge_env ml_hol_kernel_funsProg_env_76
                         (merge_env ml_hol_kernel_funsProg_env_64
                            (merge_env ml_hol_kernel_funsProg_env_52
                               (merge_env ml_hol_kernel_funsProg_env_49
                                  (merge_env ml_hol_kernel_funsProg_env_48
                                     (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                           (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                 (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                       (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                             (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
    «v6»
    (Let NONE (Assert (Var (Short «v6»)) (ConsA (Short «Const»)))
       (Let (SOME «v5») (App Opapp [Var (Short «type_of_aux»); Var (Short «v6»)])
          (If (App Equality [Var (Short «v5»); Var (Short «bool_ty»)])
             (Let (SOME «v4») (Con (SOME (Short «Sequent»)) [Con (SOME (Short «[]»)) []; Var (Short «v6»)])
                (Let (SOME «v3») (App Opderef [Var (Short «the_axioms»)])
                   (Let (SOME «v2»)
                      (App Opassign
                         [Var (Short «the_axioms»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])
                      (Let (SOME «v1»)
                         (App Opapp [Var (Short «add_def»); Con (SOME (Short «Newaxiom»)) [Var (Short «v6»)]])
                         (Var (Short «v4»))))))
             (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «new_axiom: Not a proposition»)]))))) -/
def new_axiom_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_96
         (merge_env ml_hol_kernel_funsProg_env_93
            (merge_env ml_hol_kernel_funsProg_env_91
               (merge_env ml_hol_kernel_funsProg_env_90
                  (merge_env ml_hol_kernel_funsProg_env_87
                     (merge_env ml_hol_kernel_funsProg_env_83
                        (merge_env ml_hol_kernel_funsProg_env_76
                           (merge_env ml_hol_kernel_funsProg_env_64
                              (merge_env ml_hol_kernel_funsProg_env_52
                                 (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                       (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                               (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
      (mlit "v6")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v6"))) (ConsA («namespace».Short (mlit "Const"))))
         (Let (some (mlit "v5")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v6"))])
            (If (App Equality [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "bool_ty"))])
               (Let (some (mlit "v4")) (Con (some («namespace».Short (mlit "Sequent"))) [Con (some («namespace».Short (mlit "[]"))) [], ast.Ident («namespace».Short (mlit "v6"))])
                  (Let (some (mlit "v3")) (App Opderef [ast.Ident («namespace».Short (mlit "the_axioms"))])
                     (Let (some (mlit "v2"))
                        (App Opassign
                           [ast.Ident («namespace».Short (mlit "the_axioms")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v3"))]])
                        (Let (some (mlit "v1"))
                           (App Opapp [ast.Ident («namespace».Short (mlit "add_def")), Con (some («namespace».Short (mlit "Newaxiom"))) [ast.Ident («namespace».Short (mlit "v6"))]])
                           (ast.Ident («namespace».Short (mlit "v4")))))))
               (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "new_axiom: Not a proposition"))])))))

/- HOL4: ml_hol_kernel_funsProg_env_97 = write «new_axiom» new_axiom_v ml_hol_kernel_funsProg_env_96 -/
def ml_hol_kernel_funsProg_env_97 : sem_env v :=
  write (mlit "new_axiom") new_axiom_v ml_hol_kernel_funsProg_env_96

/- HOL4: vsubst_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_97
       (merge_env ml_hol_kernel_funsProg_env_93
          (merge_env ml_hol_kernel_funsProg_env_91
             (merge_env ml_hol_kernel_funsProg_env_90
                (merge_env ml_hol_kernel_funsProg_env_87
                   (merge_env ml_hol_kernel_funsProg_env_83
                      (merge_env ml_hol_kernel_funsProg_env_76
                         (merge_env ml_hol_kernel_funsProg_env_64
                            (merge_env ml_hol_kernel_funsProg_env_52
                               (merge_env ml_hol_kernel_funsProg_env_49
                                  (merge_env ml_hol_kernel_funsProg_env_48
                                     (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                           (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                 (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                       (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                             (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
    «v7»
    (Fun «v8»
       (Let NONE (Assert (Var (Short «v7»)) (ListA (TupleA [ConsA (Short «Const»); ConsA (Short «Const»)])))
          (Let NONE (Assert (Var (Short «v8»)) (ConsA (Short «Const»)))
             (If (App Equality [Var (Short «v7»); Con (SOME (Short «[]»)) []]) (Var (Short «v8»))
                (Let (SOME «v6»)
                   (App Opapp
                      [App Opapp
                         [Var (Short «forall»);
                          Fun «v5»
                            (Mat (Var (Short «v5»))
                               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                 Let (SOME «v2») (App Opapp [Var (Short «type_of_aux»); Var (Short «v4»)])
                                   (Let (SOME «v1») (App Opapp [Var (Short «dest_var»); Var (Short «v3»)])
                                      (App Equality [Var (Short «v2»); App Opapp [Var (Short «snd»); Var (Short «v1»)]])))])];
                       Var (Short «v7»)])
                   (If (Var (Short «v6»))
                      (App Opapp [App Opapp [Var (Short «variant»); Var (Short «v7»)]; Var (Short «v8»)])
                      (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «vsubst: Bad substitution list»)])))))))) -/
def vsubst_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_97
         (merge_env ml_hol_kernel_funsProg_env_93
            (merge_env ml_hol_kernel_funsProg_env_91
               (merge_env ml_hol_kernel_funsProg_env_90
                  (merge_env ml_hol_kernel_funsProg_env_87
                     (merge_env ml_hol_kernel_funsProg_env_83
                        (merge_env ml_hol_kernel_funsProg_env_76
                           (merge_env ml_hol_kernel_funsProg_env_64
                              (merge_env ml_hol_kernel_funsProg_env_52
                                 (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                       (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                               (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
      (mlit "v7")
      (Fun (mlit "v8")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v7"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Const")), ConsA («namespace».Short (mlit "Const"))])))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v8"))) (ConsA («namespace».Short (mlit "Const"))))
               (If (App Equality [ast.Ident («namespace».Short (mlit "v7")), Con (some («namespace».Short (mlit "[]"))) []]) (ast.Ident («namespace».Short (mlit "v8")))
                  (Let (some (mlit "v6"))
                     (App Opapp
                        [App Opapp
                           [ast.Ident («namespace».Short (mlit "forall")),
                            Fun (mlit "v5")
                              (Mat (ast.Ident («namespace».Short (mlit "v5")))
                                 [(Pcon none [Pvar (mlit "v4"), Pvar (mlit "v3")],
                                   Let (some (mlit "v2")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v4"))])
                                     (Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_var")), ast.Ident («namespace».Short (mlit "v3"))])
                                        (App Equality [ast.Ident («namespace».Short (mlit "v2")), App Opapp [ast.Ident («namespace».Short (mlit "snd")), ast.Ident («namespace».Short (mlit "v1"))]])))])],
                         ast.Ident («namespace».Short (mlit "v7"))])
                     (If (ast.Ident («namespace».Short (mlit "v6")))
                        (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant")), ast.Ident («namespace».Short (mlit "v7"))], ast.Ident («namespace».Short (mlit "v8"))])
                        (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "vsubst: Bad substitution list"))]))))))))

/- HOL4: ml_hol_kernel_funsProg_env_98 = write «vsubst» vsubst_v ml_hol_kernel_funsProg_env_97 -/
def ml_hol_kernel_funsProg_env_98 : sem_env v :=
  write (mlit "vsubst") vsubst_v ml_hol_kernel_funsProg_env_97

/- HOL4: inst_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_98
          (merge_env ml_hol_kernel_funsProg_env_93
             (merge_env ml_hol_kernel_funsProg_env_91
                (merge_env ml_hol_kernel_funsProg_env_90
                   (merge_env ml_hol_kernel_funsProg_env_87
                      (merge_env ml_hol_kernel_funsProg_env_83
                         (merge_env ml_hol_kernel_funsProg_env_76
                            (merge_env ml_hol_kernel_funsProg_env_64
                               (merge_env ml_hol_kernel_funsProg_env_52
                                  (merge_env ml_hol_kernel_funsProg_env_49
                                     (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                           (merge_env ml_hol_kernel_funsProg_env_34
                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                 (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                       (merge_env ml_hol_kernel_funsProg_env_23
                                                          (merge_env ml_hol_kernel_funsProg_env_20
                                                             (merge_env empty_env
                                                                (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))
    [(«inst_aux»,«v27»,
      Fun «v29»
        (Fun «v28»
           (Mat (Var (Short «v28»))
              [(Pcon (SOME (Short «Var»)) (MAP Pvar [«v4»; «v3»]),
                Let (SOME «v2»)
                  (App Opapp [App Opapp [Var (Short «type_subst_aux»); Var (Short «v29»)]; Var (Short «v3»)])
                  (Let (SOME «v1»)
                     (If (App Equality [Var (Short «v2»); Var (Short «v3»)]) (Var (Short «v28»))
                        (Con (SOME (Short «Var»)) [Var (Short «v4»); Var (Short «v2»)]))
                     (If
                        (App Equality
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «rev_assocd»); Var (Short «v1»)]; Var (Short «v27»)];
                               Var (Short «v28»)]; Var (Short «v28»)]) (Var (Short «v1»))
                        (Raise (Con (SOME (Short «Clash»)) [Var (Short «v1»)])))));
               (Pcon (SOME (Short «Const»)) (MAP Pvar [«v7»; «v6»]),
                Let (SOME «v5»)
                  (App Opapp [App Opapp [Var (Short «type_subst_aux»); Var (Short «v29»)]; Var (Short «v6»)])
                  (If (App Equality [Var (Short «v5»); Var (Short «v6»)]) (Var (Short «v28»))
                     (Con (SOME (Short «Const»)) [Var (Short «v7»); Var (Short «v5»)])));
               (Pcon (SOME (Short «Comb»)) (MAP Pvar [«v11»; «v10»]),
                Let (SOME «v9»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «inst_aux»); Var (Short «v27»)]; Var (Short «v29»)];
                      Var (Short «v11»)])
                  (Let (SOME «v8»)
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «inst_aux»); Var (Short «v27»)]; Var (Short «v29»)];
                         Var (Short «v10»)])
                     (If
                        (Log Andalso (App Equality [Var (Short «v11»); Var (Short «v9»)])
                           (App Equality [Var (Short «v10»); Var (Short «v8»)])) (Var (Short «v28»))
                        (Con (SOME (Short «Comb»)) [Var (Short «v9»); Var (Short «v8»)]))));
               (Pcon (SOME (Short «Abs»)) (MAP Pvar [«v26»; «v25»]),
                Let (SOME «v24»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «inst_aux»); Con (SOME (Short «[]»)) []]; Var (Short «v29»)];
                      Var (Short «v26»)])
                  (Let (SOME «v23»)
                     (Con (SOME (Short «::»)) [Con NONE [Var (Short «v26»); Var (Short «v24»)]; Var (Short «v27»)])
                     (Handle
                        (Let (SOME «v12»)
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «inst_aux»); Var (Short «v23»)]; Var (Short «v29»)];
                               Var (Short «v25»)])
                           (If
                              (Log Andalso (App Equality [Var (Short «v26»); Var (Short «v24»)])
                                 (App Equality [Var (Short «v25»); Var (Short «v12»)])) (Var (Short «v28»))
                              (Con (SOME (Short «Abs»)) [Var (Short «v24»); Var (Short «v12»)])))
                        [(Pcon (SOME (Short «Clash»)) [Pvar «v22»],
                          If (App (Arith Not BoolT) [App Equality [Var (Short «v22»); Var (Short «v24»)]])
                            (Raise (Con (SOME (Short «Clash»)) [Var (Short «v22»)]))
                            (Let (SOME «v21»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «inst_aux»); Con (SOME (Short «[]»)) []]; Var (Short «v29»)];
                                   Var (Short «v25»)])
                               (Let (SOME «v20»)
                                  (App Opapp
                                     [App Opapp
                                        [Var (Short «variant_aux»);
                                         App Opapp [Var (Short «frees_aux»); Var (Short «v21»)]]; Var (Short «v24»)])
                                  (Let (SOME «v19») (App Opapp [Var (Short «dest_var»); Var (Short «v20»)])
                                     (Mat (Var (Short «v19»))
                                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                          Let (SOME «v16») (App Opapp [Var (Short «dest_var»); Var (Short «v26»)])
                                            (Mat (Var (Short «v16»))
                                               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                 Let (SOME «v13»)
                                                   (App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [Var (Short «inst_aux»);
                                                             Con (SOME (Short «::»))
                                                               [Con NONE
                                                                  [Con (SOME (Short «Var»))
                                                                     [Var (Short «v18»); Var (Short «v14»)];
                                                                   Con (SOME (Short «Var»))
                                                                     [Var (Short «v18»); Var (Short «v17»)]];
                                                                Var (Short «v27»)]]; Var (Short «v29»)];
                                                       App Opapp
                                                         [App Opapp
                                                            [Var (Short «variant»);
                                                             Con (SOME (Short «::»))
                                                               [Con NONE
                                                                  [Con (SOME (Short «Var»))
                                                                     [Var (Short «v18»); Var (Short «v14»)];
                                                                   Var (Short «v26»)]; Con (SOME (Short «[]»)) []]];
                                                          Var (Short «v25»)]])
                                                   (Con (SOME (Short «Abs»)) [Var (Short «v20»); Var (Short «v13»)]))]))])))))])))])))]
    «inst_aux» -/
def inst_aux_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_98
            (merge_env ml_hol_kernel_funsProg_env_93
               (merge_env ml_hol_kernel_funsProg_env_91
                  (merge_env ml_hol_kernel_funsProg_env_90
                     (merge_env ml_hol_kernel_funsProg_env_87
                        (merge_env ml_hol_kernel_funsProg_env_83
                           (merge_env ml_hol_kernel_funsProg_env_76
                              (merge_env ml_hol_kernel_funsProg_env_64
                                 (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                       (merge_env ml_hol_kernel_funsProg_env_48
                                          (merge_env ml_hol_kernel_funsProg_env_41
                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                               (merge_env empty_env
                                                                  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))
      [((mlit "inst_aux"),(mlit "v27"),
        Fun (mlit "v29")
          (Fun (mlit "v28")
             (Mat (ast.Ident («namespace».Short (mlit "v28")))
                [(Pcon (some («namespace».Short (mlit "Var"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
                  Let (some (mlit "v2"))
                    (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_subst_aux")), ast.Ident («namespace».Short (mlit "v29"))], ast.Ident («namespace».Short (mlit "v3"))])
                    (Let (some (mlit "v1"))
                       (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v3"))]) (ast.Ident («namespace».Short (mlit "v28")))
                          (Con (some («namespace».Short (mlit "Var"))) [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v2"))]))
                       (If
                          (App Equality
                             [App Opapp
                                [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "rev_assocd")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v27"))],
                                 ast.Ident («namespace».Short (mlit "v28"))], ast.Ident («namespace».Short (mlit "v28"))]) (ast.Ident («namespace».Short (mlit "v1")))
                          (Raise (Con (some («namespace».Short (mlit "Clash"))) [ast.Ident («namespace».Short (mlit "v1"))]))))),
                 (Pcon (some («namespace».Short (mlit "Const"))) (MAP Pvar [(mlit "v7"), (mlit "v6")]),
                  Let (some (mlit "v5"))
                    (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "type_subst_aux")), ast.Ident («namespace».Short (mlit "v29"))], ast.Ident («namespace».Short (mlit "v6"))])
                    (If (App Equality [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "v6"))]) (ast.Ident («namespace».Short (mlit "v28")))
                       (Con (some («namespace».Short (mlit "Const"))) [ast.Ident («namespace».Short (mlit "v7")), ast.Ident («namespace».Short (mlit "v5"))]))),
                 (Pcon (some («namespace».Short (mlit "Comb"))) (MAP Pvar [(mlit "v11"), (mlit "v10")]),
                  Let (some (mlit "v9"))
                    (App Opapp
                       [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), ast.Ident («namespace».Short (mlit "v27"))], ast.Ident («namespace».Short (mlit "v29"))],
                        ast.Ident («namespace».Short (mlit "v11"))])
                    (Let (some (mlit "v8"))
                       (App Opapp
                          [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), ast.Ident («namespace».Short (mlit "v27"))], ast.Ident («namespace».Short (mlit "v29"))],
                           ast.Ident («namespace».Short (mlit "v10"))])
                       (If
                          (Log Andalso (App Equality [ast.Ident («namespace».Short (mlit "v11")), ast.Ident («namespace».Short (mlit "v9"))])
                             (App Equality [ast.Ident («namespace».Short (mlit "v10")), ast.Ident («namespace».Short (mlit "v8"))])) (ast.Ident («namespace».Short (mlit "v28")))
                          (Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v9")), ast.Ident («namespace».Short (mlit "v8"))])))),
                 (Pcon (some («namespace».Short (mlit "Abs"))) (MAP Pvar [(mlit "v26"), (mlit "v25")]),
                  Let (some (mlit "v24"))
                    (App Opapp
                       [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v29"))],
                        ast.Ident («namespace».Short (mlit "v26"))])
                    (Let (some (mlit "v23"))
                       (Con (some («namespace».Short (mlit "::"))) [Con none [ast.Ident («namespace».Short (mlit "v26")), ast.Ident («namespace».Short (mlit "v24"))], ast.Ident («namespace».Short (mlit "v27"))])
                       (Handle
                          (Let (some (mlit "v12"))
                             (App Opapp
                                [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), ast.Ident («namespace».Short (mlit "v23"))], ast.Ident («namespace».Short (mlit "v29"))],
                                 ast.Ident («namespace».Short (mlit "v25"))])
                             (If
                                (Log Andalso (App Equality [ast.Ident («namespace».Short (mlit "v26")), ast.Ident («namespace».Short (mlit "v24"))])
                                   (App Equality [ast.Ident («namespace».Short (mlit "v25")), ast.Ident («namespace».Short (mlit "v12"))])) (ast.Ident («namespace».Short (mlit "v28")))
                                (Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v24")), ast.Ident («namespace».Short (mlit "v12"))])))
                          [(Pcon (some («namespace».Short (mlit "Clash"))) [Pvar (mlit "v22")],
                            If (App (Arith ast.Not BoolT) [App Equality [ast.Ident («namespace».Short (mlit "v22")), ast.Ident («namespace».Short (mlit "v24"))]])
                              (Raise (Con (some («namespace».Short (mlit "Clash"))) [ast.Ident («namespace».Short (mlit "v22"))]))
                              (Let (some (mlit "v21"))
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v29"))],
                                     ast.Ident («namespace».Short (mlit "v25"))])
                                 (Let (some (mlit "v20"))
                                    (App Opapp
                                       [App Opapp
                                          [ast.Ident («namespace».Short (mlit "variant_aux")),
                                           App Opapp [ast.Ident («namespace».Short (mlit "frees_aux")), ast.Ident («namespace».Short (mlit "v21"))]], ast.Ident («namespace».Short (mlit "v24"))])
                                    (Let (some (mlit "v19")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_var")), ast.Ident («namespace».Short (mlit "v20"))])
                                       (Mat (ast.Ident («namespace».Short (mlit "v19")))
                                          [(Pcon none [Pvar (mlit "v18"), Pvar (mlit "v17")],
                                            Let (some (mlit "v16")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_var")), ast.Ident («namespace».Short (mlit "v26"))])
                                              (Mat (ast.Ident («namespace».Short (mlit "v16")))
                                                 [(Pcon none [Pvar (mlit "v15"), Pvar (mlit "v14")],
                                                   Let (some (mlit "v13"))
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [ast.Ident («namespace».Short (mlit "inst_aux")),
                                                               Con (some («namespace».Short (mlit "::")))
                                                                 [Con none
                                                                    [Con (some («namespace».Short (mlit "Var")))
                                                                       [ast.Ident («namespace».Short (mlit "v18")), ast.Ident («namespace».Short (mlit "v14"))],
                                                                     Con (some («namespace».Short (mlit "Var")))
                                                                       [ast.Ident («namespace».Short (mlit "v18")), ast.Ident («namespace».Short (mlit "v17"))]],
                                                                  ast.Ident («namespace».Short (mlit "v27"))]], ast.Ident («namespace».Short (mlit "v29"))],
                                                         App Opapp
                                                           [App Opapp
                                                              [ast.Ident («namespace».Short (mlit "variant")),
                                                               Con (some («namespace».Short (mlit "::")))
                                                                 [Con none
                                                                    [Con (some («namespace».Short (mlit "Var")))
                                                                       [ast.Ident («namespace».Short (mlit "v18")), ast.Ident («namespace».Short (mlit "v14"))],
                                                                     ast.Ident («namespace».Short (mlit "v26"))], Con (some («namespace».Short (mlit "[]"))) []]],
                                                            ast.Ident («namespace».Short (mlit "v25"))]])
                                                     (Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v20")), ast.Ident («namespace».Short (mlit "v13"))]))]))])))))])))])))]
      (mlit "inst_aux")

/- HOL4: ml_hol_kernel_funsProg_env_99 = write «inst_aux» inst_aux_v empty_env -/
def ml_hol_kernel_funsProg_env_99 : sem_env v :=
  write (mlit "inst_aux") inst_aux_v empty_env

/- HOL4: inst_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_99
          (merge_env ml_hol_kernel_funsProg_env_98
             (merge_env ml_hol_kernel_funsProg_env_93
                (merge_env ml_hol_kernel_funsProg_env_91
                   (merge_env ml_hol_kernel_funsProg_env_90
                      (merge_env ml_hol_kernel_funsProg_env_87
                         (merge_env ml_hol_kernel_funsProg_env_83
                            (merge_env ml_hol_kernel_funsProg_env_76
                               (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                     (merge_env ml_hol_kernel_funsProg_env_49
                                        (merge_env ml_hol_kernel_funsProg_env_48
                                           (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                 (merge_env ml_hol_kernel_funsProg_env_29
                                                    (merge_env ml_hol_kernel_funsProg_env_26
                                                       (merge_env ml_hol_kernel_funsProg_env_25
                                                          (merge_env ml_hol_kernel_funsProg_env_23
                                                             (merge_env ml_hol_kernel_funsProg_env_20
                                                                (merge_env empty_env
                                                                   (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))
    «v2»
    (Fun «v1»
       (Let NONE (Assert (Var (Short «v2»)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)])))
          (Let NONE (Assert (Var (Short «v1»)) (ConsA (Short «Const»)))
             (If (App Equality [Var (Short «v2»); Con (SOME (Short «[]»)) []]) (Var (Short «v1»))
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «inst_aux»); Con (SOME (Short «[]»)) []]; Var (Short «v2»)];
                    Var (Short «v1»)]))))) -/
def inst_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_99
            (merge_env ml_hol_kernel_funsProg_env_98
               (merge_env ml_hol_kernel_funsProg_env_93
                  (merge_env ml_hol_kernel_funsProg_env_91
                     (merge_env ml_hol_kernel_funsProg_env_90
                        (merge_env ml_hol_kernel_funsProg_env_87
                           (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                 (merge_env ml_hol_kernel_funsProg_env_64
                                    (merge_env ml_hol_kernel_funsProg_env_52
                                       (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                             (merge_env ml_hol_kernel_funsProg_env_41
                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                   (merge_env ml_hol_kernel_funsProg_env_29
                                                      (merge_env ml_hol_kernel_funsProg_env_26
                                                         (merge_env ml_hol_kernel_funsProg_env_25
                                                            (merge_env ml_hol_kernel_funsProg_env_23
                                                               (merge_env ml_hol_kernel_funsProg_env_20
                                                                  (merge_env empty_env
                                                                     (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))
      (mlit "v2")
      (Fun (mlit "v1")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Tyvar")), ConsA («namespace».Short (mlit "Tyvar"))])))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v1"))) (ConsA («namespace».Short (mlit "Const"))))
               (If (App Equality [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]) (ast.Ident («namespace».Short (mlit "v1")))
                  (App Opapp
                     [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst_aux")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v2"))],
                      ast.Ident («namespace».Short (mlit "v1"))])))))

/- HOL4: ml_hol_kernel_funsProg_env_100 = write «inst» inst_v empty_env -/
def ml_hol_kernel_funsProg_env_100 : sem_env v :=
  write (mlit "inst") inst_v empty_env

/- HOL4: safe_mk_eq_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_100
          (merge_env ml_hol_kernel_funsProg_env_99
             (merge_env ml_hol_kernel_funsProg_env_98
                (merge_env ml_hol_kernel_funsProg_env_93
                   (merge_env ml_hol_kernel_funsProg_env_91
                      (merge_env ml_hol_kernel_funsProg_env_90
                         (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                               (merge_env ml_hol_kernel_funsProg_env_76
                                  (merge_env ml_hol_kernel_funsProg_env_64
                                     (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                           (merge_env ml_hol_kernel_funsProg_env_48
                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                 (merge_env ml_hol_kernel_funsProg_env_34
                                                    (merge_env ml_hol_kernel_funsProg_env_29
                                                       (merge_env ml_hol_kernel_funsProg_env_26
                                                          (merge_env ml_hol_kernel_funsProg_env_25
                                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                   (merge_env empty_env
                                                                      (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
    «v2»
    (Fun «v3»
       (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
          (Let NONE (Assert (Var (Short «v3»)) (ConsA (Short «Const»)))
             (Let (SOME «v1») (App Opapp [Var (Short «type_of_aux»); Var (Short «v2»)])
                (Con (SOME (Short «Comb»))
                   [Con (SOME (Short «Comb»))
                      [Con (SOME (Short «Const»))
                         [Lit (StrLit «=»);
                          Con (SOME (Short «Tyapp»))
                            [Lit (StrLit «fun»);
                             Con (SOME (Short «::»))
                               [Var (Short «v1»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tyapp»))
                                     [Lit (StrLit «fun»);
                                      Con (SOME (Short «::»))
                                        [Var (Short «v1»);
                                         Con (SOME (Short «::»)) [Var (Short «bool_ty»); Con (SOME (Short «[]»)) []]]];
                                   Con (SOME (Short «[]»)) []]]]]; Var (Short «v2»)]; Var (Short «v3»)]))))) -/
def safe_mk_eq_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_100
            (merge_env ml_hol_kernel_funsProg_env_99
               (merge_env ml_hol_kernel_funsProg_env_98
                  (merge_env ml_hol_kernel_funsProg_env_93
                     (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                           (merge_env ml_hol_kernel_funsProg_env_87
                              (merge_env ml_hol_kernel_funsProg_env_83
                                 (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                       (merge_env ml_hol_kernel_funsProg_env_52
                                          (merge_env ml_hol_kernel_funsProg_env_49
                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                     (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
      (mlit "v2")
      (Fun (mlit "v3")
         (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
            (Let none (Assert (ast.Ident («namespace».Short (mlit "v3"))) (ConsA («namespace».Short (mlit "Const"))))
               (Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v2"))])
                  (Con (some («namespace».Short (mlit "Comb")))
                     [Con (some («namespace».Short (mlit "Comb")))
                        [Con (some («namespace».Short (mlit "Const")))
                           [Lit (StrLit (mlit "=")),
                            Con (some («namespace».Short (mlit "Tyapp")))
                              [Lit (StrLit (mlit "fun")),
                               Con (some («namespace».Short (mlit "::")))
                                 [ast.Ident («namespace».Short (mlit "v1")),
                                  Con (some («namespace».Short (mlit "::")))
                                    [Con (some («namespace».Short (mlit "Tyapp")))
                                       [Lit (StrLit (mlit "fun")),
                                        Con (some («namespace».Short (mlit "::")))
                                          [ast.Ident («namespace».Short (mlit "v1")),
                                           Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "bool_ty")), Con (some («namespace».Short (mlit "[]"))) []]]],
                                     Con (some («namespace».Short (mlit "[]"))) []]]]], ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v3"))])))))

/- HOL4: ml_hol_kernel_funsProg_env_101 = write «safe_mk_eq» safe_mk_eq_v empty_env -/
def ml_hol_kernel_funsProg_env_101 : sem_env v :=
  write (mlit "safe_mk_eq") safe_mk_eq_v empty_env

/- HOL4: mk_eq_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_101
       (merge_env ml_hol_kernel_funsProg_env_100
          (merge_env ml_hol_kernel_funsProg_env_99
             (merge_env ml_hol_kernel_funsProg_env_98
                (merge_env ml_hol_kernel_funsProg_env_93
                   (merge_env ml_hol_kernel_funsProg_env_91
                      (merge_env ml_hol_kernel_funsProg_env_90
                         (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                               (merge_env ml_hol_kernel_funsProg_env_76
                                  (merge_env ml_hol_kernel_funsProg_env_64
                                     (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                           (merge_env ml_hol_kernel_funsProg_env_48
                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                 (merge_env ml_hol_kernel_funsProg_env_34
                                                    (merge_env ml_hol_kernel_funsProg_env_29
                                                       (merge_env ml_hol_kernel_funsProg_env_26
                                                          (merge_env ml_hol_kernel_funsProg_env_25
                                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                   (merge_env empty_env
                                                                      (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
    «v11»
    (Mat (Var (Short «v11»))
       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
         Let NONE (Assert (Var (Short «v10»)) (ConsA (Short «Const»)))
           (Let NONE (Assert (Var (Short «v9»)) (ConsA (Short «Const»)))
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «try»);
                        Fun «v8»
                          (Mat (Var (Short «v8»))
                             [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                               Let (SOME «v5») (App Opapp [Var (Short «type_of_aux»); Var (Short «v7»)])
                                 (Let (SOME «v4»)
                                    (App Opapp
                                       [Var (Short «mk_const»); Con NONE [Lit (StrLit «=»); Con (SOME (Short «[]»)) []]])
                                    (Let (SOME «v3»)
                                       (App Opapp
                                          [App Opapp
                                             [Var (Short «inst»);
                                              Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v5»); Var (Short «aty»)];
                                                 Con (SOME (Short «[]»)) []]]; Var (Short «v4»)])
                                       (Let (SOME «v2»)
                                          (App Opapp
                                             [Var (Short «mk_comb»); Con NONE [Var (Short «v3»); Var (Short «v7»)]])
                                          (Let (SOME «v1»)
                                             (App Opapp
                                                [Var (Short «mk_comb»); Con NONE [Var (Short «v2»); Var (Short «v6»)]])
                                             (Var (Short «v1»)))))))])]; Con NONE [Var (Short «v10»); Var (Short «v9»)]];
                  Lit (StrLit «mk_eq»)])))]) -/
def mk_eq_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_101
         (merge_env ml_hol_kernel_funsProg_env_100
            (merge_env ml_hol_kernel_funsProg_env_99
               (merge_env ml_hol_kernel_funsProg_env_98
                  (merge_env ml_hol_kernel_funsProg_env_93
                     (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                           (merge_env ml_hol_kernel_funsProg_env_87
                              (merge_env ml_hol_kernel_funsProg_env_83
                                 (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                       (merge_env ml_hol_kernel_funsProg_env_52
                                          (merge_env ml_hol_kernel_funsProg_env_49
                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                     (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
      (mlit "v11")
      (Mat (ast.Ident («namespace».Short (mlit "v11")))
         [(Pcon none [Pvar (mlit "v10"), Pvar (mlit "v9")],
           Let none (Assert (ast.Ident («namespace».Short (mlit "v10"))) (ConsA («namespace».Short (mlit "Const"))))
             (Let none (Assert (ast.Ident («namespace».Short (mlit "v9"))) (ConsA («namespace».Short (mlit "Const"))))
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [ast.Ident («namespace».Short (mlit "try")),
                          Fun (mlit "v8")
                            (Mat (ast.Ident («namespace».Short (mlit "v8")))
                               [(Pcon none [Pvar (mlit "v7"), Pvar (mlit "v6")],
                                 Let (some (mlit "v5")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v7"))])
                                   (Let (some (mlit "v4"))
                                      (App Opapp
                                         [ast.Ident («namespace».Short (mlit "mk_const")), Con none [Lit (StrLit (mlit "=")), Con (some («namespace».Short (mlit "[]"))) []]])
                                      (Let (some (mlit "v3"))
                                         (App Opapp
                                            [App Opapp
                                               [ast.Ident («namespace».Short (mlit "inst")),
                                                Con (some («namespace».Short (mlit "::")))
                                                  [Con none [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "aty"))],
                                                   Con (some («namespace».Short (mlit "[]"))) []]], ast.Ident («namespace».Short (mlit "v4"))])
                                         (Let (some (mlit "v2"))
                                            (App Opapp
                                               [ast.Ident («namespace».Short (mlit "mk_comb")), Con none [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v7"))]])
                                            (Let (some (mlit "v1"))
                                               (App Opapp
                                                  [ast.Ident («namespace».Short (mlit "mk_comb")), Con none [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v6"))]])
                                               (ast.Ident («namespace».Short (mlit "v1"))))))))])], Con none [ast.Ident («namespace».Short (mlit "v10")), ast.Ident («namespace».Short (mlit "v9"))]],
                    Lit (StrLit (mlit "mk_eq"))])))])

/- HOL4: ml_hol_kernel_funsProg_env_102 = write «mk_eq» mk_eq_v ml_hol_kernel_funsProg_env_101 -/
def ml_hol_kernel_funsProg_env_102 : sem_env v :=
  write (mlit "mk_eq") mk_eq_v ml_hol_kernel_funsProg_env_101

/- HOL4: list_to_hypset_v =
  Recclosure
    (merge_env ml_hol_kernel_funsProg_env_102
       (merge_env ml_hol_kernel_funsProg_env_100
          (merge_env ml_hol_kernel_funsProg_env_99
             (merge_env ml_hol_kernel_funsProg_env_98
                (merge_env ml_hol_kernel_funsProg_env_93
                   (merge_env ml_hol_kernel_funsProg_env_91
                      (merge_env ml_hol_kernel_funsProg_env_90
                         (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                               (merge_env ml_hol_kernel_funsProg_env_76
                                  (merge_env ml_hol_kernel_funsProg_env_64
                                     (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                           (merge_env ml_hol_kernel_funsProg_env_48
                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                 (merge_env ml_hol_kernel_funsProg_env_34
                                                    (merge_env ml_hol_kernel_funsProg_env_29
                                                       (merge_env ml_hol_kernel_funsProg_env_26
                                                          (merge_env ml_hol_kernel_funsProg_env_25
                                                             (merge_env ml_hol_kernel_funsProg_env_23
                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                   (merge_env empty_env
                                                                      (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
    [(«list_to_hypset»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «list_to_hypset»); Var (Short «v1»)];
                App Opapp
                  [App Opapp
                     [Var (Short «term_union»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                   Var (Short «v3»)]])]))] «list_to_hypset» -/
def list_to_hypset_v : v :=
  Recclosure
      (merge_env ml_hol_kernel_funsProg_env_102
         (merge_env ml_hol_kernel_funsProg_env_100
            (merge_env ml_hol_kernel_funsProg_env_99
               (merge_env ml_hol_kernel_funsProg_env_98
                  (merge_env ml_hol_kernel_funsProg_env_93
                     (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                           (merge_env ml_hol_kernel_funsProg_env_87
                              (merge_env ml_hol_kernel_funsProg_env_83
                                 (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                       (merge_env ml_hol_kernel_funsProg_env_52
                                          (merge_env ml_hol_kernel_funsProg_env_49
                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                     (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))
      [((mlit "list_to_hypset"),(mlit "v4"),
        Fun (mlit "v3")
          (Mat (ast.Ident («namespace».Short (mlit "v4")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v3"))),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
               App Opapp
                 [App Opapp [ast.Ident («namespace».Short (mlit "list_to_hypset")), ast.Ident («namespace».Short (mlit "v1"))],
                  App Opapp
                    [App Opapp
                       [ast.Ident («namespace».Short (mlit "term_union")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]],
                     ast.Ident («namespace».Short (mlit "v3"))]])]))] (mlit "list_to_hypset")

/- HOL4: ml_hol_kernel_funsProg_env_103 = write «list_to_hypset» list_to_hypset_v ml_hol_kernel_funsProg_env_102 -/
def ml_hol_kernel_funsProg_env_103 : sem_env v :=
  write (mlit "list_to_hypset") list_to_hypset_v ml_hol_kernel_funsProg_env_102

/- HOL4: refl_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v2»
    (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
       (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «safe_mk_eq»); Var (Short «v2»)]; Var (Short «v2»)])
          (Con (SOME (Short «Sequent»)) [Con (SOME (Short «[]»)) []; Var (Short «v1»)]))) -/
def refl_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v2")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
         (Let (some (mlit "v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "safe_mk_eq")), ast.Ident («namespace».Short (mlit "v2"))], ast.Ident («namespace».Short (mlit "v2"))])
            (Con (some («namespace».Short (mlit "Sequent"))) [Con (some («namespace».Short (mlit "[]"))) [], ast.Ident («namespace».Short (mlit "v1"))])))

/- HOL4: ml_hol_kernel_funsProg_env_104 = write «REFL» refl_v empty_env -/
def ml_hol_kernel_funsProg_env_104 : sem_env v :=
  write (mlit "REFL") refl_v empty_env

/- HOL4: trans_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_104
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v48»
    (Fun «v47»
       (Mat (Var (Short «v48»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v46»; «v45»]),
            Mat (Var (Short «v47»))
              [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v44»; «v43»]),
                Mat (Con NONE [Var (Short «v45»); Var (Short «v43»)])
                  [(Pcon NONE
                      [Pcon (SOME (Short «Comb»)) [Pvar «v38»; Pvar «v36»];
                       Pcon (SOME (Short «Comb»))
                         [Pcon (SOME (Short «Comb»))
                            [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v34»]; Pvar «v32»]; Pvar «v31»]],
                    Mat (Var (Short «v38»))
                      [(Pcon (SOME (Short «Comb»))
                          [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v26»]; Pvar «v25»],
                        If (App Opapp [App Opapp [Var (Short «aconv»); Var (Short «v36»)]; Var (Short «v32»)])
                          (Con (SOME (Short «Sequent»))
                             [App Opapp [App Opapp [Var (Short «term_union»); Var (Short «v46»)]; Var (Short «v44»)];
                              Con (SOME (Short «Comb»)) [Var (Short «v38»); Var (Short «v31»)]])
                          (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «TRANS»)])));
                       (Pvar «v30»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «TRANS»)]))]);
                   (Pvar «v42»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «TRANS»)]))])])])) -/
def trans_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_104
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v48")
      (Fun (mlit "v47")
         (Mat (ast.Ident («namespace».Short (mlit "v48")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v46"), (mlit "v45")]),
              Mat (ast.Ident («namespace».Short (mlit "v47")))
                [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v44"), (mlit "v43")]),
                  Mat (Con none [ast.Ident («namespace».Short (mlit "v45")), ast.Ident («namespace».Short (mlit "v43"))])
                    [(Pcon none
                        [Pcon (some («namespace».Short (mlit "Comb"))) [Pvar (mlit "v38"), Pvar (mlit "v36")],
                         Pcon (some («namespace».Short (mlit "Comb")))
                           [Pcon (some («namespace».Short (mlit "Comb")))
                              [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v34")], Pvar (mlit "v32")], Pvar (mlit "v31")]],
                      Mat (ast.Ident («namespace».Short (mlit "v38")))
                        [(Pcon (some («namespace».Short (mlit "Comb")))
                            [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v26")], Pvar (mlit "v25")],
                          If (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "aconv")), ast.Ident («namespace».Short (mlit "v36"))], ast.Ident («namespace».Short (mlit "v32"))])
                            (Con (some («namespace».Short (mlit "Sequent")))
                               [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v46"))], ast.Ident («namespace».Short (mlit "v44"))],
                                Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v38")), ast.Ident («namespace».Short (mlit "v31"))]])
                            (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "TRANS"))]))),
                         (Pvar (mlit "v30"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "TRANS"))]))]),
                     (Pvar (mlit "v42"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "TRANS"))]))])])]))

/- HOL4: ml_hol_kernel_funsProg_env_105 = write «TRANS» trans_v ml_hol_kernel_funsProg_env_104 -/
def ml_hol_kernel_funsProg_env_105 : sem_env v :=
  write (mlit "TRANS") trans_v ml_hol_kernel_funsProg_env_104

/- HOL4: mk_comb_1_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_105
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v64»
    (Mat (Var (Short «v64»))
       [(Pcon NONE [Pvar «v63»; Pvar «v62»],
         Mat (Var (Short «v63»))
           [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v61»; «v60»]),
             Mat (Var (Short «v62»))
               [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v59»; «v58»]),
                 Mat (Con NONE [Var (Short «v60»); Var (Short «v58»)])
                   [(Pcon NONE
                       [Pcon (SOME (Short «Comb»))
                          [Pcon (SOME (Short «Comb»))
                             [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v47»]; Pvar «v45»]; Pvar «v43»];
                        Pcon (SOME (Short «Comb»))
                          [Pcon (SOME (Short «Comb»))
                             [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v41»]; Pvar «v39»]; Pvar «v38»]],
                     Let (SOME «v37») (App Opapp [Var (Short «type_of_aux»); Var (Short «v43»)])
                       (Mat (Var (Short «v37»))
                          [(Pcon (SOME (Short «Tyapp»))
                              [Plit (StrLit «fun»);
                               Pcon (SOME (Short «::»))
                                 [Pvar «v32»; Pcon (SOME (Short «::»)) [Pvar «v31»; Pcon (SOME (Short «[]»)) []]]],
                            Let (SOME «v30») (App Opapp [Var (Short «type_of_aux»); Var (Short «v38»)])
                              (If (App Equality [Var (Short «v30»); Var (Short «v32»)])
                                 (Let (SOME «v29»)
                                    (App Opapp
                                       [App Opapp
                                          [Var (Short «safe_mk_eq»);
                                           Con (SOME (Short «Comb»)) [Var (Short «v45»); Var (Short «v39»)]];
                                        Con (SOME (Short «Comb»)) [Var (Short «v43»); Var (Short «v38»)]])
                                    (Con (SOME (Short «Sequent»))
                                       [App Opapp
                                          [App Opapp [Var (Short «term_union»); Var (Short «v61»)]; Var (Short «v59»)];
                                        Var (Short «v29»)]))
                                 (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «MK_COMB: types do not agree»)]))));
                           (Pvar «v36»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «MK_COMB: types do not agree»)]))]));
                    (Pcon NONE [Pvar «v56»; Pvar «v55»],
                     Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «MK_COMB: not both equations»)]))])])])]) -/
def mk_comb_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_105
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v64")
      (Mat (ast.Ident («namespace».Short (mlit "v64")))
         [(Pcon none [Pvar (mlit "v63"), Pvar (mlit "v62")],
           Mat (ast.Ident («namespace».Short (mlit "v63")))
             [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v61"), (mlit "v60")]),
               Mat (ast.Ident («namespace».Short (mlit "v62")))
                 [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v59"), (mlit "v58")]),
                   Mat (Con none [ast.Ident («namespace».Short (mlit "v60")), ast.Ident («namespace».Short (mlit "v58"))])
                     [(Pcon none
                         [Pcon (some («namespace».Short (mlit "Comb")))
                            [Pcon (some («namespace».Short (mlit "Comb")))
                               [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v47")], Pvar (mlit "v45")], Pvar (mlit "v43")],
                          Pcon (some («namespace».Short (mlit "Comb")))
                            [Pcon (some («namespace».Short (mlit "Comb")))
                               [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v41")], Pvar (mlit "v39")], Pvar (mlit "v38")]],
                       Let (some (mlit "v37")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v43"))])
                         (Mat (ast.Ident («namespace».Short (mlit "v37")))
                            [(Pcon (some («namespace».Short (mlit "Tyapp")))
                                [Plit (StrLit (mlit "fun")),
                                 Pcon (some («namespace».Short (mlit "::")))
                                   [Pvar (mlit "v32"), Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v31"), Pcon (some («namespace».Short (mlit "[]"))) []]]],
                              Let (some (mlit "v30")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v38"))])
                                (If (App Equality [ast.Ident («namespace».Short (mlit "v30")), ast.Ident («namespace».Short (mlit "v32"))])
                                   (Let (some (mlit "v29"))
                                      (App Opapp
                                         [App Opapp
                                            [ast.Ident («namespace».Short (mlit "safe_mk_eq")),
                                             Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v45")), ast.Ident («namespace».Short (mlit "v39"))]],
                                          Con (some («namespace».Short (mlit "Comb"))) [ast.Ident («namespace».Short (mlit "v43")), ast.Ident («namespace».Short (mlit "v38"))]])
                                      (Con (some («namespace».Short (mlit "Sequent")))
                                         [App Opapp
                                            [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v61"))], ast.Ident («namespace».Short (mlit "v59"))],
                                          ast.Ident («namespace».Short (mlit "v29"))]))
                                   (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "MK_COMB: types do not agree"))])))),
                             (Pvar (mlit "v36"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "MK_COMB: types do not agree"))]))])),
                      (Pcon none [Pvar (mlit "v56"), Pvar (mlit "v55")],
                       Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "MK_COMB: not both equations"))]))])])])])

/- HOL4: ml_hol_kernel_funsProg_env_106 = write «MK_COMB» mk_comb_1_v ml_hol_kernel_funsProg_env_105 -/
def ml_hol_kernel_funsProg_env_106 : sem_env v :=
  write (mlit "MK_COMB") mk_comb_1_v ml_hol_kernel_funsProg_env_105

/- HOL4: abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_106
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v40»
    (Fun «v41»
       (Mat (Var (Short «v41»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v39»; «v38»]),
            Let NONE (Assert (Var (Short «v40»)) (ConsA (Short «Const»)))
              (Mat (Con NONE [Var (Short «v40»); Var (Short «v38»)])
                 [(Pcon NONE
                     [Pcon (SOME (Short «Var»)) [Pvar «v27»; Pvar «v25»];
                      Pcon (SOME (Short «Comb»))
                        [Pcon (SOME (Short «Comb»))
                           [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v23»]; Pvar «v21»]; Pvar «v20»]],
                   If
                     (App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «exists»));
                            App Opapp [Var (Short «vfree_in_aux»); Var (Short «v40»)]]; Var (Short «v39»)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: variable is free in assumptions»)]))
                     (Let (SOME «v19»)
                        (App Opapp
                           [App Opapp
                              [Var (Short «safe_mk_eq»);
                               Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v21»)]];
                            Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v20»)]])
                        (Con (SOME (Short «Sequent»)) [Var (Short «v39»); Var (Short «v19»)])));
                  (Pcon NONE [Pvar «v36»; Pvar «v35»],
                   Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: not an equation»)]))]))])) -/
def abs_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_106
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v40")
      (Fun (mlit "v41")
         (Mat (ast.Ident («namespace».Short (mlit "v41")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v39"), (mlit "v38")]),
              Let none (Assert (ast.Ident («namespace».Short (mlit "v40"))) (ConsA («namespace».Short (mlit "Const"))))
                (Mat (Con none [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v38"))])
                   [(Pcon none
                       [Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v27"), Pvar (mlit "v25")],
                        Pcon (some («namespace».Short (mlit "Comb")))
                          [Pcon (some («namespace».Short (mlit "Comb")))
                             [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v23")], Pvar (mlit "v21")], Pvar (mlit "v20")]],
                     If
                       (App Opapp
                          [App Opapp
                             [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "exists"))),
                              App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v40"))]], ast.Ident («namespace».Short (mlit "v39"))])
                       (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ABS: variable is free in assumptions"))]))
                       (Let (some (mlit "v19"))
                          (App Opapp
                             [App Opapp
                                [ast.Ident («namespace».Short (mlit "safe_mk_eq")),
                                 Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v21"))]],
                              Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v20"))]])
                          (Con (some («namespace».Short (mlit "Sequent"))) [ast.Ident («namespace».Short (mlit "v39")), ast.Ident («namespace».Short (mlit "v19"))]))),
                    (Pcon none [Pvar (mlit "v36"), Pvar (mlit "v35")],
                     Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ABS: not an equation"))]))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_107 = write «ABS» abs_v ml_hol_kernel_funsProg_env_106 -/
def ml_hol_kernel_funsProg_env_107 : sem_env v :=
  write (mlit "ABS") abs_1_v ml_hol_kernel_funsProg_env_106

/- HOL4: beta_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_107
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v20»
    (Let NONE (Assert (Var (Short «v20»)) (ConsA (Short «Const»)))
       (Mat (Var (Short «v20»))
          [(Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Abs»)) [Pvar «v15»; Pvar «v13»]; Pvar «v12»],
            If (App Equality [Var (Short «v12»); Var (Short «v15»)])
              (Let (SOME «v11») (App Opapp [App Opapp [Var (Short «safe_mk_eq»); Var (Short «v20»)]; Var (Short «v13»)])
                 (Con (SOME (Short «Sequent»)) [Con (SOME (Short «[]»)) []; Var (Short «v11»)]))
              (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «BETA: not a trivial beta-redex»)])));
           (Pvar «v19»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «BETA: not a trivial beta-redex»)]))])) -/
def beta_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_107
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v20")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v20"))) (ConsA («namespace».Short (mlit "Const"))))
         (Mat (ast.Ident («namespace».Short (mlit "v20")))
            [(Pcon (some («namespace».Short (mlit "Comb"))) [Pcon (some («namespace».Short (mlit "Abs"))) [Pvar (mlit "v15"), Pvar (mlit "v13")], Pvar (mlit "v12")],
              If (App Equality [ast.Ident («namespace».Short (mlit "v12")), ast.Ident («namespace».Short (mlit "v15"))])
                (Let (some (mlit "v11")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "safe_mk_eq")), ast.Ident («namespace».Short (mlit "v20"))], ast.Ident («namespace».Short (mlit "v13"))])
                   (Con (some («namespace».Short (mlit "Sequent"))) [Con (some («namespace».Short (mlit "[]"))) [], ast.Ident («namespace».Short (mlit "v11"))]))
                (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "BETA: not a trivial beta-redex"))]))),
             (Pvar (mlit "v19"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "BETA: not a trivial beta-redex"))]))]))

/- HOL4: ml_hol_kernel_funsProg_env_108 = write «BETA» beta_v ml_hol_kernel_funsProg_env_107 -/
def ml_hol_kernel_funsProg_env_108 : sem_env v :=
  write (mlit "BETA") beta_v ml_hol_kernel_funsProg_env_107

/- HOL4: deduct_antisym_rule_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_108
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v9»
    (Fun «v8»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v7»; «v6»]),
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v5»; «v4»]),
                Let (SOME «v3») (App Opapp [App Opapp [Var (Short «term_remove»); Var (Short «v4»)]; Var (Short «v7»)])
                  (Let (SOME «v2»)
                     (App Opapp [App Opapp [Var (Short «term_remove»); Var (Short «v6»)]; Var (Short «v5»)])
                     (Let (SOME «v1»)
                        (App Opapp [App Opapp [Var (Short «safe_mk_eq»); Var (Short «v6»)]; Var (Short «v4»)])
                        (Con (SOME (Short «Sequent»))
                           [App Opapp [App Opapp [Var (Short «term_union»); Var (Short «v3»)]; Var (Short «v2»)];
                            Var (Short «v1»)]))))])])) -/
def deduct_antisym_rule_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_108
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v9")
      (Fun (mlit "v8")
         (Mat (ast.Ident («namespace».Short (mlit "v9")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v7"), (mlit "v6")]),
              Mat (ast.Ident («namespace».Short (mlit "v8")))
                [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v5"), (mlit "v4")]),
                  Let (some (mlit "v3")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_remove")), ast.Ident («namespace».Short (mlit "v4"))], ast.Ident («namespace».Short (mlit "v7"))])
                    (Let (some (mlit "v2"))
                       (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_remove")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v5"))])
                       (Let (some (mlit "v1"))
                          (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "safe_mk_eq")), ast.Ident («namespace».Short (mlit "v6"))], ast.Ident («namespace».Short (mlit "v4"))])
                          (Con (some («namespace».Short (mlit "Sequent")))
                             [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v3"))], ast.Ident («namespace».Short (mlit "v2"))],
                              ast.Ident («namespace».Short (mlit "v1"))]))))])]))

/- HOL4: ml_hol_kernel_funsProg_env_109 = write «DEDUCT_ANTISYM_RULE» deduct_antisym_rule_v ml_hol_kernel_funsProg_env_108 -/
def ml_hol_kernel_funsProg_env_109 : sem_env v :=
  write (mlit "DEDUCT_ANTISYM_RULE") deduct_antisym_rule_v ml_hol_kernel_funsProg_env_108

/- HOL4: new_specification_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_109
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v28»
    (Mat (Var (Short «v28»))
       [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v27»; «v26»]),
         Let (SOME «v25»)
           (App Opapp
              [App Opapp
                 [Var (Short «map_1»);
                  Fun «v7»
                    (Let (SOME «v6») (App Opapp [Var (Short «dest_eq»); Var (Short «v7»)])
                       (Mat (Var (Short «v6»))
                          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                            Let (SOME «v3») (App Opapp [Var (Short «dest_var»); Var (Short «v5»)])
                              (Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   If
                                     (App (Arith Not BoolT)
                                        [App Opapp
                                           [App Opapp [Var (Short «freesin_aux»); Con (SOME (Short «[]»)) []];
                                            Var (Short «v4»)]])
                                     (Raise
                                        (Con (SOME (Short «Failure»))
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Long «String» (Short «strcat»));
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Long «String» (Short «strcat»));
                                                        Lit (StrLit «new_specification: witness for »)];
                                                     Var (Short «v2»)]]; Lit (StrLit « not closed»)]]))
                                     (If
                                        (App (Arith Not BoolT)
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «subset»);
                                                  App Opapp [Var (Short «type_vars_in_term_aux»); Var (Short «v4»)]];
                                               App Opapp [Var (Short «tyvars_aux»); Var (Short «v1»)]]])
                                        (Raise
                                           (Con (SOME (Short «Failure»))
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Long «String» (Short «strcat»));
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Long «String» (Short «strcat»));
                                                           Lit (StrLit «new_specification: type variables for »)];
                                                        Var (Short «v2»)]]; Lit (StrLit « not contained in the type»)]]))
                                        (Con NONE [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v4»)])))]))]))];
               Var (Short «v27»)])
           (Let (SOME «v24»)
              (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v25»)])
              (If
                 (App (Arith Not BoolT)
                    [App Opapp
                       [App Opapp
                          [Var (Short «freesin_aux»);
                           App Opapp
                             [App Opapp
                                [Var (Long «List» (Short «map»));
                                 Fun «v10»
                                   (Mat (Var (Short «v10»))
                                      [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                        Con (SOME (Short «Var»)) [Var (Short «v9»); Var (Short «v8»)])])];
                              Var (Short «v24»)]]; Var (Short «v26»)]])
                 (Raise
                    (Con (SOME (Short «Failure»))
                       [Lit (StrLit «new_specification: specification not closed by the definitions»)]))
                 (Let (SOME «v23») (App Opapp [Var (Short «add_constants»); Var (Short «v24»)])
                    (Let (SOME «v22»)
                       (App Opapp
                          [Var (Short «add_def»);
                           Con (SOME (Short «Constspec»))
                             [App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    Fun «v16»
                                      (Mat (Var (Short «v16»))
                                         [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                           App Opapp
                                             [Mat (Var (Short «v15»))
                                                [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                  Fun «v11» (Con NONE [Var (Short «v13»); Var (Short «v11»)]))];
                                              Var (Short «v14»)])])]; Var (Short «v25»)]; Var (Short «v26»)]])
                       (Let (SOME «v18»)
                          (App Opapp
                             [App Opapp
                                [Var (Long «List» (Short «map»));
                                 Fun «v21»
                                   (Mat (Var (Short «v21»))
                                      [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                        Con NONE
                                          [Con (SOME (Short «Const»)) [Var (Short «v20»); Var (Short «v19»)];
                                           Con (SOME (Short «Var»)) [Var (Short «v20»); Var (Short «v19»)]])])];
                              Var (Short «v24»)])
                          (Let (SOME «v17»)
                             (App Opapp [App Opapp [Var (Short «variant»); Var (Short «v18»)]; Var (Short «v26»)])
                             (Con (SOME (Short «Sequent»)) [Con (SOME (Short «[]»)) []; Var (Short «v17»)]))))))))]) -/
def new_specification_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_109
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v28")
      (Mat (ast.Ident («namespace».Short (mlit "v28")))
         [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v27"), (mlit "v26")]),
           Let (some (mlit "v25"))
             (App Opapp
                [App Opapp
                   [ast.Ident («namespace».Short (mlit "map_1")),
                    Fun (mlit "v7")
                      (Let (some (mlit "v6")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_eq")), ast.Ident («namespace».Short (mlit "v7"))])
                         (Mat (ast.Ident («namespace».Short (mlit "v6")))
                            [(Pcon none [Pvar (mlit "v5"), Pvar (mlit "v4")],
                              Let (some (mlit "v3")) (App Opapp [ast.Ident («namespace».Short (mlit "dest_var")), ast.Ident («namespace».Short (mlit "v5"))])
                                (Mat (ast.Ident («namespace».Short (mlit "v3")))
                                   [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                                     If
                                       (App (Arith ast.Not BoolT)
                                          [App Opapp
                                             [App Opapp [ast.Ident («namespace».Short (mlit "freesin_aux")), Con (some («namespace».Short (mlit "[]"))) []],
                                              ast.Ident («namespace».Short (mlit "v4"))]])
                                       (Raise
                                          (Con (some («namespace».Short (mlit "Failure")))
                                             [App Opapp
                                                [App Opapp
                                                   [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                                                    App Opapp
                                                      [App Opapp
                                                         [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                                                          Lit (StrLit (mlit "new_specification: witness for "))],
                                                       ast.Ident («namespace».Short (mlit "v2"))]], Lit (StrLit (mlit " not closed"))]]))
                                       (If
                                          (App (Arith ast.Not BoolT)
                                             [App Opapp
                                                [App Opapp
                                                   [ast.Ident («namespace».Short (mlit "subset")),
                                                    App Opapp [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")), ast.Ident («namespace».Short (mlit "v4"))]],
                                                 App Opapp [ast.Ident («namespace».Short (mlit "tyvars_aux")), ast.Ident («namespace».Short (mlit "v1"))]]])
                                          (Raise
                                             (Con (some («namespace».Short (mlit "Failure")))
                                                [App Opapp
                                                   [App Opapp
                                                      [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                                                       App Opapp
                                                         [App Opapp
                                                            [ast.Ident («namespace».Long (mlit "String") («namespace».Short (mlit "strcat"))),
                                                             Lit (StrLit (mlit "new_specification: type variables for "))],
                                                          ast.Ident («namespace».Short (mlit "v2"))]], Lit (StrLit (mlit " not contained in the type"))]]))
                                          (Con none [Con none [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v4"))])))]))]))],
                 ast.Ident («namespace».Short (mlit "v27"))])
             (Let (some (mlit "v24"))
                (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))), ast.Ident («namespace».Short (mlit "fst"))], ast.Ident («namespace».Short (mlit "v25"))])
                (If
                   (App (Arith ast.Not BoolT)
                      [App Opapp
                         [App Opapp
                            [ast.Ident («namespace».Short (mlit "freesin_aux")),
                             App Opapp
                               [App Opapp
                                  [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                   Fun (mlit "v10")
                                     (Mat (ast.Ident («namespace».Short (mlit "v10")))
                                        [(Pcon none [Pvar (mlit "v9"), Pvar (mlit "v8")],
                                          Con (some («namespace».Short (mlit "Var"))) [ast.Ident («namespace».Short (mlit "v9")), ast.Ident («namespace».Short (mlit "v8"))])])],
                                ast.Ident («namespace».Short (mlit "v24"))]], ast.Ident («namespace».Short (mlit "v26"))]])
                   (Raise
                      (Con (some («namespace».Short (mlit "Failure")))
                         [Lit (StrLit (mlit "new_specification: specification not closed by the definitions"))]))
                   (Let (some (mlit "v23")) (App Opapp [ast.Ident («namespace».Short (mlit "add_constants")), ast.Ident («namespace».Short (mlit "v24"))])
                      (Let (some (mlit "v22"))
                         (App Opapp
                            [ast.Ident («namespace».Short (mlit "add_def")),
                             Con (some («namespace».Short (mlit "Constspec")))
                               [App Opapp
                                  [App Opapp
                                     [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                      Fun (mlit "v16")
                                        (Mat (ast.Ident («namespace».Short (mlit "v16")))
                                           [(Pcon none [Pvar (mlit "v15"), Pvar (mlit "v14")],
                                             App Opapp
                                               [Mat (ast.Ident («namespace».Short (mlit "v15")))
                                                  [(Pcon none [Pvar (mlit "v13"), Pvar (mlit "v12")],
                                                    Fun (mlit "v11") (Con none [ast.Ident («namespace».Short (mlit "v13")), ast.Ident («namespace».Short (mlit "v11"))]))],
                                                ast.Ident («namespace».Short (mlit "v14"))])])], ast.Ident («namespace».Short (mlit "v25"))], ast.Ident («namespace».Short (mlit "v26"))]])
                         (Let (some (mlit "v18"))
                            (App Opapp
                               [App Opapp
                                  [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                   Fun (mlit "v21")
                                     (Mat (ast.Ident («namespace».Short (mlit "v21")))
                                        [(Pcon none [Pvar (mlit "v20"), Pvar (mlit "v19")],
                                          Con none
                                            [Con (some («namespace».Short (mlit "Const"))) [ast.Ident («namespace».Short (mlit "v20")), ast.Ident («namespace».Short (mlit "v19"))],
                                             Con (some («namespace».Short (mlit "Var"))) [ast.Ident («namespace».Short (mlit "v20")), ast.Ident («namespace».Short (mlit "v19"))]])])],
                                ast.Ident («namespace».Short (mlit "v24"))])
                            (Let (some (mlit "v17"))
                               (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "variant")), ast.Ident («namespace».Short (mlit "v18"))], ast.Ident («namespace».Short (mlit "v26"))])
                               (Con (some («namespace».Short (mlit "Sequent"))) [Con (some («namespace».Short (mlit "[]"))) [], ast.Ident («namespace».Short (mlit "v17"))]))))))))])

/- HOL4: ml_hol_kernel_funsProg_env_110 = write «new_specification» new_specification_v ml_hol_kernel_funsProg_env_109 -/
def ml_hol_kernel_funsProg_env_110 : sem_env v :=
  write (mlit "new_specification") new_specification_v ml_hol_kernel_funsProg_env_109

/- HOL4: new_basic_definition_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_110
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v2»
    (Let NONE (Assert (Var (Short «v2»)) (ConsA (Short «Const»)))
       (Let (SOME «v1») (App Opapp [Var (Short «ASSUME»); Var (Short «v2»)])
          (App Opapp [Var (Short «new_specification»); Var (Short «v1»)]))) -/
def new_basic_definition_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_110
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v2")
      (Let none (Assert (ast.Ident («namespace».Short (mlit "v2"))) (ConsA («namespace».Short (mlit "Const"))))
         (Let (some (mlit "v1")) (App Opapp [ast.Ident («namespace».Short (mlit "ASSUME")), ast.Ident («namespace».Short (mlit "v2"))])
            (App Opapp [ast.Ident («namespace».Short (mlit "new_specification")), ast.Ident («namespace».Short (mlit "v1"))])))

/- HOL4: ml_hol_kernel_funsProg_env_111 = write «new_basic_definition» new_basic_definition_v ml_hol_kernel_funsProg_env_110 -/
def ml_hol_kernel_funsProg_env_111 : sem_env v :=
  write (mlit "new_basic_definition") new_basic_definition_v ml_hol_kernel_funsProg_env_110

/- HOL4: inst_type_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_111
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v4»; «v3»]),
            Let NONE (Assert (Var (Short «v5»)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)])))
              (Let (SOME «v2»)
                 (App Opapp
                    [App Opapp [Var (Short «image»); App Opapp [Var (Short «inst»); Var (Short «v5»)]];
                     Var (Short «v4»)])
                 (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «inst»); Var (Short «v5»)]; Var (Short «v3»)])
                    (Con (SOME (Short «Sequent»)) [Var (Short «v2»); Var (Short «v1»)]))))])) -/
def inst_type_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_111
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v5")
      (Fun (mlit "v6")
         (Mat (ast.Ident («namespace».Short (mlit "v6")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
              Let none (Assert (ast.Ident («namespace».Short (mlit "v5"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Tyvar")), ConsA («namespace».Short (mlit "Tyvar"))])))
                (Let (some (mlit "v2"))
                   (App Opapp
                      [App Opapp [ast.Ident («namespace».Short (mlit "image")), App Opapp [ast.Ident («namespace».Short (mlit "inst")), ast.Ident («namespace».Short (mlit "v5"))]],
                       ast.Ident («namespace».Short (mlit "v4"))])
                   (Let (some (mlit "v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "inst")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))])
                      (Con (some («namespace».Short (mlit "Sequent"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))]))))]))

/- HOL4: ml_hol_kernel_funsProg_env_112 = write «INST_TYPE» inst_type_v ml_hol_kernel_funsProg_env_111 -/
def ml_hol_kernel_funsProg_env_112 : sem_env v :=
  write (mlit "INST_TYPE") inst_type_v ml_hol_kernel_funsProg_env_111

/- HOL4: inst_1_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_112
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v4»; «v3»]),
            Let NONE (Assert (Var (Short «v5»)) (ListA (TupleA [ConsA (Short «Const»); ConsA (Short «Const»)])))
              (Let (SOME «v2»)
                 (App Opapp
                    [App Opapp [Var (Short «image»); App Opapp [Var (Short «vsubst»); Var (Short «v5»)]];
                     Var (Short «v4»)])
                 (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «vsubst»); Var (Short «v5»)]; Var (Short «v3»)])
                    (Con (SOME (Short «Sequent»)) [Var (Short «v2»); Var (Short «v1»)]))))])) -/
def inst_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_112
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v5")
      (Fun (mlit "v6")
         (Mat (ast.Ident («namespace».Short (mlit "v6")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
              Let none (Assert (ast.Ident («namespace».Short (mlit "v5"))) (ListA (TupleA [ConsA («namespace».Short (mlit "Const")), ConsA («namespace».Short (mlit "Const"))])))
                (Let (some (mlit "v2"))
                   (App Opapp
                      [App Opapp [ast.Ident («namespace».Short (mlit "image")), App Opapp [ast.Ident («namespace».Short (mlit "vsubst")), ast.Ident («namespace».Short (mlit "v5"))]],
                       ast.Ident («namespace».Short (mlit "v4"))])
                   (Let (some (mlit "v1")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "vsubst")), ast.Ident («namespace».Short (mlit "v5"))], ast.Ident («namespace».Short (mlit "v3"))])
                      (Con (some («namespace».Short (mlit "Sequent"))) [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v1"))]))))]))

/- HOL4: ml_hol_kernel_funsProg_env_113 = write «INST» inst_1_v ml_hol_kernel_funsProg_env_112 -/
def ml_hol_kernel_funsProg_env_113 : sem_env v :=
  write (mlit "INST") inst_1_v ml_hol_kernel_funsProg_env_112

/- HOL4: new_basic_type_definition_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_113
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v34»
    (Mat (Var (Short «v34»))
       [(Pcon NONE [Pvar «v33»; Pvar «v32»],
         Mat (Var (Short «v32»))
           [(Pcon NONE [Pvar «v31»; Pvar «v30»],
             Mat (Var (Short «v30»))
               [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                 Let NONE (Assert (Var (Short «v33»)) (PrimA StrT))
                   (Let NONE (Assert (Var (Short «v31»)) (PrimA StrT))
                      (Let NONE (Assert (Var (Short «v29»)) (PrimA StrT))
                         (Mat (Var (Short «v28»))
                            [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v27»; «v26»]),
                              Let (SOME «v25»)
                                (App Opapp
                                   [App Opapp [Var (Short «type_of»); Var (Short «get_type_arity»)]; Var (Short «v33»)])
                                (Let (SOME «v24»)
                                   (App Opapp
                                      [App Opapp [Var (Short «type_of»); Var (Short «get_const_type»)];
                                       Var (Short «v31»)])
                                   (Let (SOME «v23»)
                                      (App Opapp
                                         [App Opapp [Var (Short «type_of»); Var (Short «get_const_type»)];
                                          Var (Short «v29»)])
                                      (If (Var (Short «v25»))
                                         (Raise
                                            (Con (SOME (Short «Failure»))
                                               [Lit (StrLit «new_basic_type_definition: Type already defined»)]))
                                         (If (Log Orelse (Var (Short «v24»)) (Var (Short «v23»)))
                                            (Raise
                                               (Con (SOME (Short «Failure»))
                                                  [Lit (StrLit «new_basic_type_definition: Constant(s) already in use»)]))
                                            (If (App (Test Equal StrT) [Var (Short «v31»); Var (Short «v29»)])
                                               (Raise
                                                  (Con (SOME (Short «Failure»))
                                                     [Lit
                                                        (StrLit «new_basic_type_definition: Constants must be distinct»)]))
                                               (If
                                                  (App (Arith Not BoolT)
                                                     [App Equality [Var (Short «v27»); Con (SOME (Short «[]»)) []]])
                                                  (Raise
                                                     (Con (SOME (Short «Failure»))
                                                        [Lit
                                                           (StrLit «new_basic_type_definition: Assumptions in theorem»)]))
                                                  (Let (SOME «v22»)
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp [Var (Short «try»); Var (Short «dest_comb»)];
                                                            Var (Short «v26»)];
                                                         Lit (StrLit «new_basic_type_definition: Not a combination»)])
                                                     (Mat (Var (Short «v22»))
                                                        [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                                          If
                                                            (App (Arith Not BoolT)
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «freesin_aux»);
                                                                      Con (SOME (Short «[]»)) []]; Var (Short «v21»)]])
                                                            (Raise
                                                               (Con (SOME (Short «Failure»))
                                                                  [Lit
                                                                     (StrLit
                                                                        «new_basic_type_definition: Predicate is not closed»)]))
                                                            (Let (SOME «v16»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      Fun «v17»
                                                                        (Con (SOME (Short «Tyvar»)) [Var (Short «v17»)])];
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var (Long «List» (Short «map»));
                                                                         Fun «v18» (App Implode [Var (Short «v18»)])];
                                                                      App Opapp
                                                                        [App Opapp
                                                                           [Var (Long «List» (Short «sort»));
                                                                            Var (Short «string_le»)];
                                                                         App Opapp
                                                                           [App Opapp
                                                                              [Var (Long «List» (Short «map»));
                                                                               Fun «v19»
                                                                                 (App Explode [Var (Short «v19»)])];
                                                                            App Opapp
                                                                              [Var (Short «type_vars_in_term_aux»);
                                                                               Var (Short «v21»)]]]]])
                                                               (Let (SOME «v15»)
                                                                  (App Opapp
                                                                     [Var (Short «type_of_aux»); Var (Short «v20»)])
                                                                  (Let (SOME «v14»)
                                                                     (App Opapp
                                                                        [Var (Short «add_type»);
                                                                         Con NONE
                                                                           [Var (Short «v33»);
                                                                            App Opapp
                                                                              [Var (Long «List» (Short «length»));
                                                                               Var (Short «v16»)]]])
                                                                     (Let (SOME «v13»)
                                                                        (App Opapp
                                                                           [Var (Short «mk_type»);
                                                                            Con NONE
                                                                              [Var (Short «v33»); Var (Short «v16»)]])
                                                                        (Let (SOME «v12»)
                                                                           (App Opapp
                                                                              [Var (Short «add_constants»);
                                                                               Con (SOME (Short «::»))
                                                                                 [Con NONE
                                                                                    [Var (Short «v31»);
                                                                                     App Opapp
                                                                                       [App Opapp
                                                                                          [Var (Short «mk_fun_ty»);
                                                                                           Var (Short «v15»)];
                                                                                        Var (Short «v13»)]];
                                                                                  Con (SOME (Short «::»))
                                                                                    [Con NONE
                                                                                       [Var (Short «v29»);
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                             [Var (Short «mk_fun_ty»);
                                                                                              Var (Short «v13»)];
                                                                                           Var (Short «v15»)]];
                                                                                     Con (SOME (Short «[]»)) []]]])
                                                                           (Let (SOME «v11»)
                                                                              (App Opapp
                                                                                 [Var (Short «add_def»);
                                                                                  Con (SOME (Short «Typedefn»))
                                                                                    [Var (Short «v33»);
                                                                                     Var (Short «v21»);
                                                                                     Var (Short «v31»);
                                                                                     Var (Short «v29»)]])
                                                                              (Let (SOME «v10»)
                                                                                 (App Opapp
                                                                                    [Var (Short «mk_const»);
                                                                                     Con NONE
                                                                                       [Var (Short «v29»);
                                                                                        Con (SOME (Short «[]»)) []]])
                                                                                 (Let (SOME «v9»)
                                                                                    (App Opapp
                                                                                       [Var (Short «mk_const»);
                                                                                        Con NONE
                                                                                          [Var (Short «v31»);
                                                                                           Con (SOME (Short «[]»)) []]])
                                                                                    (Let (SOME «v8»)
                                                                                       (App Opapp
                                                                                          [Var (Short «mk_var»);
                                                                                           Con NONE
                                                                                             [Lit (StrLit «a»);
                                                                                              Var (Short «v13»)]])
                                                                                       (Let (SOME «v7»)
                                                                                          (App Opapp
                                                                                             [Var (Short «mk_var»);
                                                                                              Con NONE
                                                                                                [Lit (StrLit «r»);
                                                                                                 Var (Short «v15»)]])
                                                                                          (Let (SOME «v6»)
                                                                                             (App Opapp
                                                                                                [Var (Short «mk_comb»);
                                                                                                 Con NONE
                                                                                                   [Var (Short «v10»);
                                                                                                    Var (Short «v8»)]])
                                                                                             (Let (SOME «v5»)
                                                                                                (App Opapp
                                                                                                   [App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «safe_mk_eq»);
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short
                                                                                                               «Comb»))
                                                                                                         [Var
                                                                                                            (Short «v9»);
                                                                                                          Var
                                                                                                            (Short «v6»)]];
                                                                                                    Var (Short «v8»)])
                                                                                                (Let (SOME «v4»)
                                                                                                   (App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «mk_comb»);
                                                                                                       Con NONE
                                                                                                         [Var
                                                                                                            (Short «v9»);
                                                                                                          Var
                                                                                                            (Short «v7»)]])
                                                                                                   (Let (SOME «v3»)
                                                                                                      (App Opapp
                                                                                                         [Var
                                                                                                            (Short
                                                                                                               «mk_comb»);
                                                                                                          Con NONE
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «v10»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v4»)]])
                                                                                                      (Let (SOME «v2»)
                                                                                                         (App Opapp
                                                                                                            [App Opapp
                                                                                                               [Var
                                                                                                                  (Short
                                                                                                                     «safe_mk_eq»);
                                                                                                                Var
                                                                                                                  (Short
                                                                                                                     «v3»)];
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v7»)])
                                                                                                         (Let
                                                                                                            (SOME «v1»)
                                                                                                            (App Opapp
                                                                                                               [App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Short
                                                                                                                        «safe_mk_eq»);
                                                                                                                   Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «Comb»))
                                                                                                                     [Var
                                                                                                                        (Short
                                                                                                                           «v21»);
                                                                                                                      Var
                                                                                                                        (Short
                                                                                                                           «v7»)]];
                                                                                                                Var
                                                                                                                  (Short
                                                                                                                     «v2»)])
                                                                                                            (Con NONE
                                                                                                               [Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «Sequent»))
                                                                                                                  [Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «[]»))
                                                                                                                     [];
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v5»)];
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «Sequent»))
                                                                                                                  [Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «[]»))
                                                                                                                     [];
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v1»)]]))))))))))))))))))])))))))))]))))])])]) -/
def new_basic_type_definition_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_113
         (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
               (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                     (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                           (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                 (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                       (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                     (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                           (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env)))))))))))))))))))))))) (mlit "v34")
      (Mat (ast.Ident («namespace».Short (mlit "v34")))
         [(Pcon none [Pvar (mlit "v33"), Pvar (mlit "v32")],
           Mat (ast.Ident («namespace».Short (mlit "v32")))
             [(Pcon none [Pvar (mlit "v31"), Pvar (mlit "v30")],
               Mat (ast.Ident («namespace».Short (mlit "v30")))
                 [(Pcon none [Pvar (mlit "v29"), Pvar (mlit "v28")],
                   Let none (Assert (ast.Ident («namespace».Short (mlit "v33"))) (PrimA StrT))
                     (Let none (Assert (ast.Ident («namespace».Short (mlit "v31"))) (PrimA StrT))
                        (Let none (Assert (ast.Ident («namespace».Short (mlit "v29"))) (PrimA StrT))
                           (Mat (ast.Ident («namespace».Short (mlit "v28")))
                              [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v27"), (mlit "v26")]),
                                Let (some (mlit "v25"))
                                  (App Opapp
                                     [App Opapp [ast.Ident («namespace».Short (mlit "type_of")), ast.Ident («namespace».Short (mlit "get_type_arity"))], ast.Ident («namespace».Short (mlit "v33"))])
                                  (Let (some (mlit "v24"))
                                     (App Opapp
                                        [App Opapp [ast.Ident («namespace».Short (mlit "type_of")), ast.Ident («namespace».Short (mlit "get_const_type"))],
                                         ast.Ident («namespace».Short (mlit "v31"))])
                                     (Let (some (mlit "v23"))
                                        (App Opapp
                                           [App Opapp [ast.Ident («namespace».Short (mlit "type_of")), ast.Ident («namespace».Short (mlit "get_const_type"))],
                                            ast.Ident («namespace».Short (mlit "v29"))])
                                        (If (ast.Ident («namespace».Short (mlit "v25")))
                                           (Raise
                                              (Con (some («namespace».Short (mlit "Failure")))
                                                 [Lit (StrLit (mlit "new_basic_type_definition: Type already defined"))]))
                                           (If (Log Orelse (ast.Ident («namespace».Short (mlit "v24"))) (ast.Ident («namespace».Short (mlit "v23"))))
                                              (Raise
                                                 (Con (some («namespace».Short (mlit "Failure")))
                                                    [Lit (StrLit (mlit "new_basic_type_definition: Constant(s) already in use"))]))
                                              (If (App (Test ast.Equal StrT) [ast.Ident («namespace».Short (mlit "v31")), ast.Ident («namespace».Short (mlit "v29"))])
                                                 (Raise
                                                    (Con (some («namespace».Short (mlit "Failure")))
                                                       [Lit
                                                          (StrLit (mlit "new_basic_type_definition: Constants must be distinct"))]))
                                                 (If
                                                    (App (Arith ast.Not BoolT)
                                                       [App Equality [ast.Ident («namespace».Short (mlit "v27")), Con (some («namespace».Short (mlit "[]"))) []]])
                                                    (Raise
                                                       (Con (some («namespace».Short (mlit "Failure")))
                                                          [Lit
                                                             (StrLit (mlit "new_basic_type_definition: Assumptions in theorem"))]))
                                                    (Let (some (mlit "v22"))
                                                       (App Opapp
                                                          [App Opapp
                                                             [App Opapp [ast.Ident («namespace».Short (mlit "try")), ast.Ident («namespace».Short (mlit "dest_comb"))],
                                                              ast.Ident («namespace».Short (mlit "v26"))],
                                                           Lit (StrLit (mlit "new_basic_type_definition: Not a combination"))])
                                                       (Mat (ast.Ident («namespace».Short (mlit "v22")))
                                                          [(Pcon none [Pvar (mlit "v21"), Pvar (mlit "v20")],
                                                            If
                                                              (App (Arith ast.Not BoolT)
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [ast.Ident («namespace».Short (mlit "freesin_aux")),
                                                                        Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v21"))]])
                                                              (Raise
                                                                 (Con (some («namespace».Short (mlit "Failure")))
                                                                    [Lit
                                                                       (StrLit
                                                                          (mlit "new_basic_type_definition: Predicate is not closed"))]))
                                                              (Let (some (mlit "v16"))
                                                                 (App Opapp
                                                                    [App Opapp
                                                                       [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                                                        Fun (mlit "v17")
                                                                          (Con (some («namespace».Short (mlit "Tyvar"))) [ast.Ident («namespace».Short (mlit "v17"))])],
                                                                     App Opapp
                                                                       [App Opapp
                                                                          [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                                                           Fun (mlit "v18") (App Implode [ast.Ident («namespace».Short (mlit "v18"))])],
                                                                        App Opapp
                                                                          [App Opapp
                                                                             [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "sort"))),
                                                                              ast.Ident («namespace».Short (mlit "string_le"))],
                                                                           App Opapp
                                                                             [App Opapp
                                                                                [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "map"))),
                                                                                 Fun (mlit "v19")
                                                                                   (App Explode [ast.Ident («namespace».Short (mlit "v19"))])],
                                                                              App Opapp
                                                                                [ast.Ident («namespace».Short (mlit "type_vars_in_term_aux")),
                                                                                 ast.Ident («namespace».Short (mlit "v21"))]]]]])
                                                                 (Let (some (mlit "v15"))
                                                                    (App Opapp
                                                                       [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v20"))])
                                                                    (Let (some (mlit "v14"))
                                                                       (App Opapp
                                                                          [ast.Ident («namespace».Short (mlit "add_type")),
                                                                           Con none
                                                                             [ast.Ident («namespace».Short (mlit "v33")),
                                                                              App Opapp
                                                                                [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "length"))),
                                                                                 ast.Ident («namespace».Short (mlit "v16"))]]])
                                                                       (Let (some (mlit "v13"))
                                                                          (App Opapp
                                                                             [ast.Ident («namespace».Short (mlit "mk_type")),
                                                                              Con none
                                                                                [ast.Ident («namespace».Short (mlit "v33")), ast.Ident («namespace».Short (mlit "v16"))]])
                                                                          (Let (some (mlit "v12"))
                                                                             (App Opapp
                                                                                [ast.Ident («namespace».Short (mlit "add_constants")),
                                                                                 Con (some («namespace».Short (mlit "::")))
                                                                                   [Con none
                                                                                      [ast.Ident («namespace».Short (mlit "v31")),
                                                                                       App Opapp
                                                                                         [App Opapp
                                                                                            [ast.Ident («namespace».Short (mlit "mk_fun_ty")),
                                                                                             ast.Ident («namespace».Short (mlit "v15"))],
                                                                                          ast.Ident («namespace».Short (mlit "v13"))]],
                                                                                    Con (some («namespace».Short (mlit "::")))
                                                                                      [Con none
                                                                                         [ast.Ident («namespace».Short (mlit "v29")),
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                               [ast.Ident («namespace».Short (mlit "mk_fun_ty")),
                                                                                                ast.Ident («namespace».Short (mlit "v13"))],
                                                                                             ast.Ident («namespace».Short (mlit "v15"))]],
                                                                                       Con (some («namespace».Short (mlit "[]"))) []]]])
                                                                             (Let (some (mlit "v11"))
                                                                                (App Opapp
                                                                                   [ast.Ident («namespace».Short (mlit "add_def")),
                                                                                    Con (some («namespace».Short (mlit "Typedefn")))
                                                                                      [ast.Ident («namespace».Short (mlit "v33")),
                                                                                       ast.Ident («namespace».Short (mlit "v21")),
                                                                                       ast.Ident («namespace».Short (mlit "v31")),
                                                                                       ast.Ident («namespace».Short (mlit "v29"))]])
                                                                                (Let (some (mlit "v10"))
                                                                                   (App Opapp
                                                                                      [ast.Ident («namespace».Short (mlit "mk_const")),
                                                                                       Con none
                                                                                         [ast.Ident («namespace».Short (mlit "v29")),
                                                                                          Con (some («namespace».Short (mlit "[]"))) []]])
                                                                                   (Let (some (mlit "v9"))
                                                                                      (App Opapp
                                                                                         [ast.Ident («namespace».Short (mlit "mk_const")),
                                                                                          Con none
                                                                                            [ast.Ident («namespace».Short (mlit "v31")),
                                                                                             Con (some («namespace».Short (mlit "[]"))) []]])
                                                                                      (Let (some (mlit "v8"))
                                                                                         (App Opapp
                                                                                            [ast.Ident («namespace».Short (mlit "mk_var")),
                                                                                             Con none
                                                                                               [Lit (StrLit (mlit "a")),
                                                                                                ast.Ident («namespace».Short (mlit "v13"))]])
                                                                                         (Let (some (mlit "v7"))
                                                                                            (App Opapp
                                                                                               [ast.Ident («namespace».Short (mlit "mk_var")),
                                                                                                Con none
                                                                                                  [Lit (StrLit (mlit "r")),
                                                                                                   ast.Ident («namespace».Short (mlit "v15"))]])
                                                                                            (Let (some (mlit "v6"))
                                                                                               (App Opapp
                                                                                                  [ast.Ident («namespace».Short (mlit "mk_comb")),
                                                                                                   Con none
                                                                                                     [ast.Ident («namespace».Short (mlit "v10")),
                                                                                                      ast.Ident («namespace».Short (mlit "v8"))]])
                                                                                               (Let (some (mlit "v5"))
                                                                                                  (App Opapp
                                                                                                     [App Opapp
                                                                                                        [ast.Ident
                                                                                                           («namespace».Short
                                                                                                              (mlit "safe_mk_eq")),
                                                                                                         Con
                                                                                                           (some
                                                                                                              («namespace».Short
                                                                                                                 (mlit "Comb")))
                                                                                                           [ast.Ident
                                                                                                              («namespace».Short (mlit "v9")),
                                                                                                            ast.Ident
                                                                                                              («namespace».Short (mlit "v6"))]],
                                                                                                      ast.Ident («namespace».Short (mlit "v8"))])
                                                                                                  (Let (some (mlit "v4"))
                                                                                                     (App Opapp
                                                                                                        [ast.Ident
                                                                                                           («namespace».Short
                                                                                                              (mlit "mk_comb")),
                                                                                                         Con none
                                                                                                           [ast.Ident
                                                                                                              («namespace».Short (mlit "v9")),
                                                                                                            ast.Ident
                                                                                                              («namespace».Short (mlit "v7"))]])
                                                                                                     (Let (some (mlit "v3"))
                                                                                                        (App Opapp
                                                                                                           [ast.Ident
                                                                                                              («namespace».Short
                                                                                                                 (mlit "mk_comb")),
                                                                                                            Con none
                                                                                                              [ast.Ident
                                                                                                                 («namespace».Short
                                                                                                                    (mlit "v10")),
                                                                                                               ast.Ident
                                                                                                                 («namespace».Short
                                                                                                                    (mlit "v4"))]])
                                                                                                        (Let (some (mlit "v2"))
                                                                                                           (App Opapp
                                                                                                              [App Opapp
                                                                                                                 [ast.Ident
                                                                                                                    («namespace».Short
                                                                                                                       (mlit "safe_mk_eq")),
                                                                                                                  ast.Ident
                                                                                                                    («namespace».Short
                                                                                                                       (mlit "v3"))],
                                                                                                               ast.Ident
                                                                                                                 («namespace».Short
                                                                                                                    (mlit "v7"))])
                                                                                                           (Let
                                                                                                              (some (mlit "v1"))
                                                                                                              (App Opapp
                                                                                                                 [App
                                                                                                                    Opapp
                                                                                                                    [ast.Ident
                                                                                                                       («namespace».Short
                                                                                                                          (mlit "safe_mk_eq")),
                                                                                                                     Con
                                                                                                                       (some
                                                                                                                          («namespace».Short
                                                                                                                             (mlit "Comb")))
                                                                                                                       [ast.Ident
                                                                                                                          («namespace».Short
                                                                                                                             (mlit "v21")),
                                                                                                                        ast.Ident
                                                                                                                          («namespace».Short
                                                                                                                             (mlit "v7"))]],
                                                                                                                  ast.Ident
                                                                                                                    («namespace».Short
                                                                                                                       (mlit "v2"))])
                                                                                                              (Con none
                                                                                                                 [Con
                                                                                                                    (some
                                                                                                                       («namespace».Short
                                                                                                                          (mlit "Sequent")))
                                                                                                                    [Con
                                                                                                                       (some
                                                                                                                          («namespace».Short
                                                                                                                             (mlit "[]")))
                                                                                                                       [],
                                                                                                                     ast.Ident
                                                                                                                       («namespace».Short
                                                                                                                          (mlit "v5"))],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                       («namespace».Short
                                                                                                                          (mlit "Sequent")))
                                                                                                                    [Con
                                                                                                                       (some
                                                                                                                          («namespace».Short
                                                                                                                             (mlit "[]")))
                                                                                                                       [],
                                                                                                                     ast.Ident
                                                                                                                       («namespace».Short
                                                                                                                          (mlit "v1"))]]))))))))))))))))))])))))))))]))))])])])

/- HOL4: ml_hol_kernel_funsProg_env_114 =
  write «new_basic_type_definition» new_basic_type_definition_v ml_hol_kernel_funsProg_env_113 -/
def ml_hol_kernel_funsProg_env_114 : sem_env v :=
  write (mlit "new_basic_type_definition") new_basic_type_definition_v ml_hol_kernel_funsProg_env_113

/- HOL4: list_to_hypset_1_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_114
          (merge_env ml_hol_kernel_funsProg_env_103
             (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                   (merge_env ml_hol_kernel_funsProg_env_98
                      (merge_env ml_hol_kernel_funsProg_env_93
                         (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                               (merge_env ml_hol_kernel_funsProg_env_87
                                  (merge_env ml_hol_kernel_funsProg_env_83
                                     (merge_env ml_hol_kernel_funsProg_env_76
                                        (merge_env ml_hol_kernel_funsProg_env_64
                                           (merge_env ml_hol_kernel_funsProg_env_52
                                              (merge_env ml_hol_kernel_funsProg_env_49
                                                 (merge_env ml_hol_kernel_funsProg_env_48
                                                    (merge_env ml_hol_kernel_funsProg_env_41
                                                       (merge_env ml_hol_kernel_funsProg_env_34
                                                          (merge_env ml_hol_kernel_funsProg_env_29
                                                             (merge_env ml_hol_kernel_funsProg_env_26
                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                   (merge_env ml_hol_kernel_funsProg_env_23
                                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                                         (merge_env empty_env
                                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                                               init_env)))))))))))))))))))))))))
    [(«list_to_hypset_1»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «list_to_hypset_1»); Var (Short «v1»)];
                App Opapp
                  [App Opapp
                     [Var (Short «term_union»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                   Var (Short «v3»)]])]))] «list_to_hypset_1» -/
def list_to_hypset_1_v : v :=
  Recclosure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
               (merge_env ml_hol_kernel_funsProg_env_100
                  (merge_env ml_hol_kernel_funsProg_env_99
                     (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                           (merge_env ml_hol_kernel_funsProg_env_91
                              (merge_env ml_hol_kernel_funsProg_env_90
                                 (merge_env ml_hol_kernel_funsProg_env_87
                                    (merge_env ml_hol_kernel_funsProg_env_83
                                       (merge_env ml_hol_kernel_funsProg_env_76
                                          (merge_env ml_hol_kernel_funsProg_env_64
                                             (merge_env ml_hol_kernel_funsProg_env_52
                                                (merge_env ml_hol_kernel_funsProg_env_49
                                                   (merge_env ml_hol_kernel_funsProg_env_48
                                                      (merge_env ml_hol_kernel_funsProg_env_41
                                                         (merge_env ml_hol_kernel_funsProg_env_34
                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                               (merge_env ml_hol_kernel_funsProg_env_26
                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                     (merge_env ml_hol_kernel_funsProg_env_23
                                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                                           (merge_env empty_env
                                                                              (merge_env ml_hol_kernel_funsProg_env_4
                                                                                 init_env)))))))))))))))))))))))))
      [((mlit "list_to_hypset_1"),(mlit "v4"),
        Fun (mlit "v3")
          (Mat (ast.Ident («namespace».Short (mlit "v4")))
             [(Pcon (some («namespace».Short (mlit "[]"))) [],ast.Ident («namespace».Short (mlit "v3"))),
              (Pcon (some («namespace».Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
               App Opapp
                 [App Opapp [ast.Ident («namespace».Short (mlit "list_to_hypset_1")), ast.Ident («namespace».Short (mlit "v1"))],
                  App Opapp
                    [App Opapp
                       [ast.Ident («namespace».Short (mlit "term_union")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]],
                     ast.Ident («namespace».Short (mlit "v3"))]])]))] (mlit "list_to_hypset_1")

/- HOL4: ml_hol_kernel_funsProg_env_115 = write «list_to_hypset_1» list_to_hypset_1_v empty_env -/
def ml_hol_kernel_funsProg_env_115 : sem_env v :=
  write (mlit "list_to_hypset_1") list_to_hypset_1_v empty_env

/- HOL4: axioms_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1» (Mat (Var (Short «v1»)) [(Pcon NONE [],App Opderef [Var (Short «the_axioms»)])]) -/
def axioms_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1") (Mat (ast.Ident («namespace».Short (mlit "v1"))) [(Pcon none [],App Opderef [ast.Ident («namespace».Short (mlit "the_axioms"))])])

/- HOL4: ml_hol_kernel_funsProg_env_116 = write «axioms» axioms_v empty_env -/
def ml_hol_kernel_funsProg_env_116 : sem_env v :=
  write (mlit "axioms") axioms_v empty_env

/- HOL4: types_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_116
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1» (Mat (Var (Short «v1»)) [(Pcon NONE [],App Opderef [Var (Short «the_type_constants»)])]) -/
def types_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_116
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1") (Mat (ast.Ident («namespace».Short (mlit "v1"))) [(Pcon none [],App Opderef [ast.Ident («namespace».Short (mlit "the_type_constants"))])])

/- HOL4: ml_hol_kernel_funsProg_env_117 = write «types» types_v ml_hol_kernel_funsProg_env_116 -/
def ml_hol_kernel_funsProg_env_117 : sem_env v :=
  write (mlit "types") types_v ml_hol_kernel_funsProg_env_116

/- HOL4: constants_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_117
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1» (Mat (Var (Short «v1»)) [(Pcon NONE [],App Opderef [Var (Short «the_term_constants»)])]) -/
def constants_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_117
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1") (Mat (ast.Ident («namespace».Short (mlit "v1"))) [(Pcon none [],App Opderef [ast.Ident («namespace».Short (mlit "the_term_constants"))])])

/- HOL4: ml_hol_kernel_funsProg_env_118 = write «constants» constants_v ml_hol_kernel_funsProg_env_117 -/
def ml_hol_kernel_funsProg_env_118 : sem_env v :=
  write (mlit "constants") constants_v ml_hol_kernel_funsProg_env_117

/- HOL4: ml_hol_kernel_funsProg$@temp____vsubst_code____ -/
opaque temp_vsubst_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____union_1_code____ -/
opaque temp_union_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____types_code____ -/
opaque temp_types_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____try_code____ -/
opaque temp_try_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____trans_code____ -/
opaque temp_trans_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____to_of_linearorder_code____ -/
opaque temp_to_of_linearorder_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____subtract_code____ -/
opaque temp_subtract_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____subset_code____ -/
opaque temp_subset_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____string_le_code____ -/
opaque temp_string_le_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____safe_mk_eq_code____ -/
opaque temp_safe_mk_eq_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____refl_code____ -/
opaque temp_refl_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____rator_code____ -/
opaque temp_rator_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____rand_code____ -/
opaque temp_rand_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_type_code____ -/
opaque temp_new_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_specification_code____ -/
opaque temp_new_specification_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_constant_code____ -/
opaque temp_new_constant_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_basic_type_definition_code____ -/
opaque temp_new_basic_type_definition_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_basic_definition_code____ -/
opaque temp_new_basic_definition_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____new_axiom_code____ -/
opaque temp_new_axiom_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_vartype_code____ -/
opaque temp_mk_vartype_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_var_code____ -/
opaque temp_mk_var_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_type_code____ -/
opaque temp_mk_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_fun_ty_code____ -/
opaque temp_mk_fun_ty_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_eq_code____ -/
opaque temp_mk_eq_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_const_code____ -/
opaque temp_mk_const_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_comb_code____ -/
opaque temp_mk_comb_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_comb_1_code____ -/
opaque temp_mk_comb_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____mk_abs_code____ -/
opaque temp_mk_abs_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_vartype_code____ -/
opaque temp_is_vartype_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_var_code____ -/
opaque temp_is_var_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_type_code____ -/
opaque temp_is_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_eq_code____ -/
opaque temp_is_eq_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_const_code____ -/
opaque temp_is_const_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_comb_code____ -/
opaque temp_is_comb_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____is_abs_code____ -/
opaque temp_is_abs_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____inst_type_code____ -/
opaque temp_inst_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____inst_code____ -/
opaque temp_inst_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____inst_1_code____ -/
opaque temp_inst_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____insert_1_code____ -/
opaque temp_insert_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____init_type_constants_code____ -/
opaque temp_init_type_constants_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____init_term_constants_code____ -/
opaque temp_init_term_constants_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____init_context_code____ -/
opaque temp_init_context_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____init_axioms_code____ -/
opaque temp_init_axioms_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____hyp_code____ -/
opaque temp_hyp_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____get_type_arity_code____ -/
opaque temp_get_type_arity_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____get_const_type_code____ -/
opaque temp_get_const_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____freesl_code____ -/
opaque temp_freesl_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____eq_mp_code____ -/
opaque temp_eq_mp_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_vartype_code____ -/
opaque temp_dest_vartype_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_var_code____ -/
opaque temp_dest_var_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_type_code____ -/
opaque temp_dest_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_thm_code____ -/
opaque temp_dest_thm_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_eq_code____ -/
opaque temp_dest_eq_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_const_code____ -/
opaque temp_dest_const_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_comb_code____ -/
opaque temp_dest_comb_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____dest_abs_code____ -/
opaque temp_dest_abs_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____deduct_antisym_rule_code____ -/
opaque temp_deduct_antisym_rule_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____constants_code____ -/
opaque temp_constants_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____concl_code____ -/
opaque temp_concl_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____codomain_code____ -/
opaque temp_codomain_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____can_code____ -/
opaque temp_can_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_vfree_in_code____ -/
opaque temp_call_vfree_in_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_variant_code____ -/
opaque temp_call_variant_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_tyvars_code____ -/
opaque temp_call_tyvars_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_type_vars_in_term_code____ -/
opaque temp_call_type_vars_in_term_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_type_subst_code____ -/
opaque temp_call_type_subst_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_type_of_code____ -/
opaque temp_call_type_of_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_new_type_code____ -/
opaque temp_call_new_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_freesin_code____ -/
opaque temp_call_freesin_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____call_frees_code____ -/
opaque temp_call_frees_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____bty_code____ -/
opaque temp_bty_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____bool_ty_code____ -/
opaque temp_bool_ty_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____beta_code____ -/
opaque temp_beta_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____axioms_code____ -/
opaque temp_axioms_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____aty_code____ -/
opaque temp_aty_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____assume_code____ -/
opaque temp_assume_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____add_type_code____ -/
opaque temp_add_type_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____add_def_code____ -/
opaque temp_add_def_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____add_constants_code____ -/
opaque temp_add_constants_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____aconv_code____ -/
opaque temp_aconv_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernel_funsProg$@temp____abs_1_code____ -/
opaque temp_abs_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: Overload abs_v = “abs_1_v” -/
abbrev abs_v := abs_1_v

/- HOL4: (∀m t. TERM_v (Var m t) = Conv (SOME (TypeStamp «Var» 42 0)) [STRING_v m; TYPE_v t]) ∧
  (∀m t. TERM_v (Const m t) = Conv (SOME (TypeStamp «Const» 42 1)) [STRING_v m; TYPE_v t]) ∧
  (∀t t0. TERM_v (Comb t t0) = Conv (SOME (TypeStamp «Comb» 42 2)) [TERM_v t; TERM_v t0]) ∧
  ∀t t0. TERM_v (Abs t t0) = Conv (SOME (TypeStamp «Abs» 42 3)) [TERM_v t; TERM_v t0] -/
def TERM_v : holSyntax.term → v
  | .Var a0 a1 => Conv (some (TypeStamp (mlit "Var") 42 0)) [STRING_v a0,TYPE_v a1]
  | .Const a0 a1 => Conv (some (TypeStamp (mlit "Const") 42 1)) [STRING_v a0,TYPE_v a1]
  | .Comb a0 a1 => Conv (some (TypeStamp (mlit "Comb") 42 2)) [TERM_v a0,TERM_v a1]
  | .Abs a0 a1 => Conv (some (TypeStamp (mlit "Abs") 42 3)) [TERM_v a0,TERM_v a1]

/- HOL4: ∀l t. THM_v (Sequent l t) = Conv (SOME (TypeStamp «Sequent» 43 0)) [LIST_v TERM_v l; TERM_v t] -/
def THM_v : holKernel.thm → v
  | .Sequent a0 a1 => Conv (some (TypeStamp (mlit "Sequent") 43 0)) [LIST_v TERM_v a0,TERM_v a1]

/- HOL4: (∀l t.
     UPDATE_v (ConstSpec l t) = Conv (SOME (TypeStamp «Constspec» 44 0)) [LIST_v (PAIR_v STRING_v TERM_v) l; TERM_v t]) ∧
  (∀m t m0 m1.
     UPDATE_v (TypeDefn m t m0 m1) =
     Conv (SOME (TypeStamp «Typedefn» 44 1)) [STRING_v m; TERM_v t; STRING_v m0; STRING_v m1]) ∧
  (∀m n. UPDATE_v (NewType m n) = Conv (SOME (TypeStamp «Newtype» 44 2)) [STRING_v m; NUM_v n]) ∧
  (∀m t. UPDATE_v (NewConst m t) = Conv (SOME (TypeStamp «Newconst» 44 3)) [STRING_v m; TYPE_v t]) ∧
  ∀t. UPDATE_v (NewAxiom t) = Conv (SOME (TypeStamp «Newaxiom» 44 4)) [TERM_v t] -/
def UPDATE_v : holSyntax.update → v
  | .ConstSpec a0 a1 => Conv (some (TypeStamp (mlit "Constspec") 44 0)) [LIST_v (PAIR_v STRING_v TERM_v) a0,TERM_v a1]
  | .TypeDefn a0 a1 a2 a3 => Conv (some (TypeStamp (mlit "Typedefn") 44 1)) [STRING_v a0,TERM_v a1,STRING_v a2,STRING_v a3]
  | .NewType a0 a1 => Conv (some (TypeStamp (mlit "Newtype") 44 2)) [STRING_v a0,NUM_v a1]
  | .NewConst a0 a1 => Conv (some (TypeStamp (mlit "Newconst") 44 3)) [STRING_v a0,TYPE_v a1]
  | .NewAxiom a0 => Conv (some (TypeStamp (mlit "Newaxiom") 44 4)) [TERM_v a0]

/- HOL4: (∀m. HOL_EXN_v (Failure m) = Conv (SOME (ExnStamp 11)) [STRING_v m]) ∧
  ∀t. HOL_EXN_v (Clash t) = Conv (SOME (ExnStamp 12)) [TERM_v t] -/
def HOL_EXN_v : holKernel.hol_exn → v
  | .Failure a0 => Conv (some (ExnStamp 11)) [STRING_v a0]
  | .Clash a0 => Conv (some (ExnStamp 12)) [TERM_v a0]

open ml_monad_translator cfHeapsBase
open std_prelude (ORDERING_TYPE)

end ml_hol_kernel_funsProg
namespace Aux.M24PartC
open Classical HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep ml_monad_translator cfHeapsBase ml_hol_kernel_funsProg
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
open evaluate
theorem closureEval {B : v → Prop} {env : sem_env v}
    {n : mlstring} {e : exp} {w : v}
    (h : Eval (write n w env) e B) :
    ∀ rs po, ∃ env' a more po' u,
      do_opapp [Closure env n e,w] = some (env',a) ∧ eval_rel (build_state rs po) env' a
        (build_state (rs ++ more) po') u ∧ B u := by
  intro rs po
  obtain ⟨u,j,p,he,hb⟩ := h rs po
  exact ⟨_,_,j,p,u,rfl,he,hb⟩

theorem letAssert {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n : mlstring) (sa : shape_assert) (e : exp) {w : v}
    (hv : nsLookup env.v (Short n) = some w) (hs : check_shape env.c sa w) :
    evaluate s env [Let none (Assert (ast.Ident (Short n)) sa) e] =
      evaluate s env [e] := by
  have h : evaluate s env [Assert (ast.Ident (Short n)) sa] = (s,Rval [w]) := by
    rw [evaluate.eq_18,evaluate.eq_7,hv]
    simp [HD,hs]
  rw [evaluate.eq_13,Aux.M6PartA.fix h]
  rfl

open Aux.M6PartC
theorem fromEval {env : sem_env v} {e : exp} {P : v → Prop} {w : v}
    (hp : P w) (he : ∀ s : semanticPrimitives.state Unit, evaluate s env [e] = (s,Rval [w])) :
    Eval env e P := by
  intro rs po
  refine ⟨w,[],po,?_,hp⟩
  rw [List.append_nil]
  exact ⟨rfl,0,0,he _⟩

abbrev constructors := (merge_env ml_hol_kernel_funsProg_env_4 init_env).c
theorem findTyvar :
    nsLookup constructors (Short (mlit "Tyvar")) = some (1,TypeStamp (mlit "Tyvar") 41 0) := by
  rw [lookup_eq]
  rfl
theorem findTyapp :
    nsLookup constructors (Short (mlit "Tyapp")) = some (2,TypeStamp (mlit "Tyapp") 41 1) := by
  rw [lookup_eq]
  rfl
theorem findVar :
    nsLookup constructors (Short (mlit "Var")) = some (2,TypeStamp (mlit "Var") 42 0) := by
  rw [lookup_eq]
  rfl
theorem findConst :
    nsLookup constructors (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1) := by
  rw [lookup_eq]
  rfl
theorem findComb :
    nsLookup constructors (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2) := by
  rw [lookup_eq]
  rfl
theorem findAbs :
    nsLookup constructors (Short (mlit "Abs")) = some (2,TypeStamp (mlit "Abs") 42 3) := by
  rw [lookup_eq]
  rfl
theorem findSequent :
    nsLookup constructors (Short (mlit "Sequent")) = some (2,TypeStamp (mlit "Sequent") 43 0) := by
  rw [lookup_eq]
  rfl
theorem findFailure :
    nsLookup constructors (Short (mlit "Failure")) = some (1,ExnStamp 11) := by
  rw [lookup_eq]
  rfl
theorem findCons :
    nsLookup constructors (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
  rw [lookup_eq]
  rfl
theorem findNil :
    nsLookup constructors (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
  rw [lookup_eq]
  rfl

theorem evalIdent {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n : mlstring) {w : v} (h : lookup env.v (Short n) = some w) :
    evaluate s env [ast.Ident (Short n)] = (s,Rval [w]) :=
  Aux.M6PartA.evVar (env := env) (n := n) ((lookup_eq _ _).trans h) _

theorem ctor1 {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n c : mlstring) {w : v} {st : stamp}
    (hv : lookup env.v (Short n) = some w)
    (hc : nsLookup env.c (Short c) = some (1,st)) :
    evaluate s env [Con (some (Short c)) [ast.Ident (Short n)]] = (s,Rval [Conv (some st) [w]]) := by
  rw [evaluate.eq_6]
  simp [do_con_check,hc,LENGTH,REVERSE,evalIdent s env n hv,build_conv]

theorem ctor2 {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n m : mlstring) (c : Option («namespace».id modN conN)) {x y : v} {st : Option stamp}
    (hx : lookup env.v (Short n) = some x) (hy : lookup env.v (Short m) = some y)
    (hc : do_con_check env.c c 2) (hb : build_conv env.c c [x,y] = some (Conv st [x,y])) :
    evaluate s env [Con c [ast.Ident (Short n), ast.Ident (Short m)]] =
      (s,Rval [Conv st [x,y]]) := by
  rw [evaluate.eq_6]
  simp only [LENGTH,List.length_cons,List.length_nil,Nat.reduceAdd,if_pos hc]
  change (match evaluate s env [ast.Ident (Short m),ast.Ident (Short n)] with
    | (s',Rval vs) => match build_conv env.c c (REVERSE vs) with
      | none => (s',Rerr (Rabort Rtype_error))
      | some z => (s', Rval [z])
    | (s',Rerr er) => (s',Rerr er)) = _
  rw [evaluate.eq_2,Aux.M6PartA.fix (evalIdent s env m hy)]
  simp [evalIdent s env n hx,HD,REVERSE,hb]

theorem evalMat {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n : mlstring) (ps : List (pat × exp)) {w : v}
    (hv : lookup env.v (Short n) = some w)
    (hc : can_pmatch_all env.c s.refs (MAP Prod.fst ps) w) :
    evaluate s env [Mat (ast.Ident (Short n)) ps] =
      evaluate_match s env w ps bind_exn_v := by
  rw [evaluate.eq_12,Aux.M6PartA.fix (evalIdent s env n hv)]
  simp [HD,hc]

theorem written (d : sem_env v) (n : mlstring) (w : v) :
    lookup (write n w d).v (Short n) = some w := by
  simp only [write]
  cases d.v
  simp [nsBind,lookup,findName,sameName_iff]

theorem evalCmp {φ : Type} (s : semanticPrimitives.state φ) (d : sem_env v) (c : opb) :
    evaluate s d [App (Test (Compare c) IntT) [Lit (IntLit 0), Lit (IntLit 0)]] =
      (s,Rval [BOOL_v (semanticPrimitives.int_cmp c 0 0)]) := by
  have h := evaluate.eq_3 s d (IntLit 0)
  have h2 : evaluate s d [Lit (IntLit 0), Lit (IntLit 0)] =
      (s,Rval [Litv (IntLit 0),Litv (IntLit 0)]) := by
    rw [evaluate.eq_2,Aux.M6PartA.fix h]
    simp [h,HD]
  rw [evaluate.eq_9]
  rw [show REVERSE [Lit (IntLit 0), Lit (IntLit 0)] = [Lit (IntLit 0), Lit (IntLit 0)] from rfl,
      Aux.M6PartA.fix h2]
  simp
  rfl

theorem matSequent {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (hc : env.c = constructors) (e : exp) (x y : v) :
    evaluate_match s env (Conv (some (TypeStamp (mlit "Sequent") 43 0)) [x,y])
      [(Pcon (some (Short (mlit "Sequent"))) [Pvar (mlit "v2"), Pvar (mlit "v1")], e)] bind_exn_v =
    evaluate s {env with v := nsAppend (alist_to_ns [(mlit "v1",y),(mlit "v2",x)]) env.v} [e] := by
  have hn : mlit "v1" ≠ mlit "v2" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evaluate_match.eq_2]
  simp [hc,pat_bindings,pats_bindings,ALL_DISTINCT,hn,pmatch,pmatch_list,findSequent,same_type,same_ctor,LENGTH]

theorem shapeTerm {t : holSyntax.term} {w : v} (h : TERM_TYPE t w) :
    check_shape constructors (ConsA (Short (mlit "Const"))) w := by
  cases t <;> obtain ⟨x,y,rfl,_,_⟩ := h <;>
    simp [check_shape,pmatch,pmatch_list,con_arity,findConst,same_type,same_ctor,LENGTH,REPLICATE]

theorem seqEval {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (hc : env.c = constructors) (e : exp) (x y : v) :
    let w := Conv (some (TypeStamp (mlit "Sequent") 43 0)) [x,y]
    let d := write (mlit "v3") w env
    evaluate s d [Mat (ast.Ident (Short (mlit "v3")))
      [(Pcon (some (Short (mlit "Sequent"))) [Pvar (mlit "v2"), Pvar (mlit "v1")], e)]] =
    evaluate s {d with v := nsAppend (alist_to_ns [(mlit "v1",y),(mlit "v2",x)]) d.v} [e] := by
  intro w d
  have hd : d.c = constructors := hc
  rw [evalMat _ _ _ _ (w := w) (written _ _ _), matSequent _ _ hd]
  simp [write,hc,w,MAP,can_pmatch_all,pmatch,pmatch_list,findSequent,same_type,same_ctor,LENGTH]

theorem pairEval {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (e : exp) (x y : v) :
    let d := write (mlit "v3") (Conv none [x,y]) env
    evaluate s d [Mat (ast.Ident (Short (mlit "v3")))
      [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")], e)]] =
    evaluate s {d with v := nsAppend (alist_to_ns [(mlit "v1",y),(mlit "v2",x)]) d.v} [e] := by
  intro d
  have hn : mlit "v1" ≠ mlit "v2" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ (written _ _ _),evaluate_match.eq_2]
  · simp [d,pat_bindings,pats_bindings,ALL_DISTINCT,hn,pmatch,pmatch_list,LENGTH]
  · simp [MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH]

theorem shapeType (t : holSyntax.type) :
    check_shape constructors (ConsA (Short (mlit "Tyvar"))) (TYPE_v t) := by
  cases t <;> simp [TYPE_v,check_shape,pmatch,pmatch_list,con_arity,findTyvar,same_type,same_ctor,LENGTH,REPLICATE]

theorem termTest (env : sem_env v) (hc : env.c = constructors)
    (k : mlstring) (i : Nat) (hk : nsLookup constructors (Short k) = some (2,TypeStamp k 42 i))
    (m : mlstring) (j : Nat) (x y : v) (P : Prop) (hp : P ↔ k = m ∧ i = j) :
    let w := Conv (some (TypeStamp m 42 j)) [x,y]
    let d := write (mlit "v13") w env
    Eval d (Let none (Assert (ast.Ident (Short (mlit "v13"))) (ConsA (Short (mlit "Const"))))
         (Mat (ast.Ident (Short (mlit "v13")))
            [(Pcon (some (Short k)) [Pvar (mlit "v8"), Pvar (mlit "v7")],
              App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pvar (mlit "v12"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])]))
         (BOOL P) := by
  rw [propext hp]
  intro w d
  refine fromEval (w := BOOL_v _) rfl ?_
  intro s
  have h : mlit "v7" ≠ mlit "v8" := by
    intro he
    cases (sameName_iff _ _).mpr he
  have he : lookup d.v (Short (mlit "v13")) = some w := written _ _ _
  have hd : d.c = constructors := hc
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans he),evalMat _ _ _ _ he]
  · rw [evaluate_match.eq_2]
    by_cases hh : k = m ∧ i = j
    · obtain ⟨rfl,rfl⟩ := hh
      simp [hd,w,pat_bindings,pats_bindings,ALL_DISTINCT,h,pmatch,pmatch_list,hk,same_type,same_ctor,
        LENGTH,evalCmp,semanticPrimitives.int_cmp]
    ·
      simp [hd,w,pat_bindings,pats_bindings,ALL_DISTINCT,h,pmatch,pmatch_list,hk,same_type,same_ctor,
        LENGTH,hh,evaluate_match.eq_2,evalCmp,semanticPrimitives.int_cmp]
  · rw [hd]
    simp [w,MAP,can_pmatch_all,pmatch,pmatch_list,hk,same_type,same_ctor,LENGTH]
    split <;> simp
  · rw [hd]
    simp [w,check_shape,pmatch,pmatch_list,con_arity,findConst,same_type,same_ctor,LENGTH,REPLICATE]
    split <;> simp

theorem typeTest (env : sem_env v) (hc : env.c = constructors)
    (t : holSyntax.type) (c c' : opb) (P : Prop)
    (hp : P ↔ match t with
      | .Tyvar _ => semanticPrimitives.int_cmp c 0 0
      | .Tyapp _ _ => semanticPrimitives.int_cmp c' 0 0) :
    let d := write (mlit "v4") (TYPE_v t) env
    Eval d (Let none (Assert (ast.Ident (Short (mlit "v4"))) (ConsA (Short (mlit "Tyvar"))))
         (Mat (ast.Ident (Short (mlit "v4")))
            [(Pcon (some (Short (mlit "Tyvar"))) [Pvar (mlit "v1")],App (Test (Compare c) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
             (Pcon (some (Short (mlit "Tyapp"))) [Pvar (mlit "v3"), Pvar (mlit "v2")],
              App (Test (Compare c') IntT) [Lit (IntLit 0), Lit (IntLit 0)])])) (BOOL P) := by
  intro d
  refine fromEval (w := BOOL_v _) rfl ?_
  intro s
  have h : mlit "v2" ≠ mlit "v3" := by
    intro he
    cases (sameName_iff _ _).mpr he
  have he := written env (mlit "v4") (TYPE_v t)
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans he),evalMat _ _ _ _ he]
  · rw [propext hp,evaluate_match.eq_2]
    cases t <;> simp [write,hc,TYPE_v,pat_bindings,pats_bindings,ALL_DISTINCT,h,pmatch,pmatch_list,
      findTyvar,findTyapp,same_type,same_ctor,LENGTH,evaluate_match.eq_2,evalCmp]
  · cases t <;> simp [write,hc,TYPE_v,MAP,can_pmatch_all,pmatch,pmatch_list,findTyvar,findTyapp,same_type,same_ctor,LENGTH]
  · cases t <;> simp [write,hc,TYPE_v,check_shape,pmatch,pmatch_list,con_arity,findTyvar,same_type,same_ctor,LENGTH,REPLICATE]

theorem monadicClosure {α β φ : Type} {p : ffi_proj φ} {A : α → v → Prop}
    {B : H β holKernel.hol_refs} {f : α → β} {env : sem_env v} {n : mlstring} {e : exp}
    (h : ∀ x w, A x w → ∀ st, EvalM False (write n w env) st e (B (f x)) (HOL_STORE,p)) :
    ArrowP False (HOL_STORE,p) (PURE A) B f (Closure env n e) := by
  rintro x st s _ _ ⟨⟨w,rfl,rfl,hw⟩,hr⟩
  refine ⟨w,_,_,rfl,rfl,rfl,?_⟩
  intro j
  obtain ⟨s',r,t,k,he,hb,hf⟩ := h x w hw _ _ (REFS_PRED_append j _ _ _ hr)
  exact ⟨t,s',r,k,he,hb,REFS_PRED_FRAME_remove_junk False _ _ _ j _ _ hf⟩

theorem staticEval {φ : Type} {p : ffi_proj φ} {env : sem_env v} {e : exp}
    {P : holKernel.hol_refs → holKernel.hol_refs × result (List v) v → Prop} {st : holKernel.hol_refs}
    {r : result (List v) v} (he : ∀ s : semanticPrimitives.state φ, evaluate s env [e] = (s,r))
    (hp : P st (st,r)) : EvalM False env st e P (HOL_STORE,p) := by
  intro s _
  exact ⟨s,r,st,s.clock,he s,hp,REFS_PRED_FRAME_same False _ _ _⟩

theorem unitMatch {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (e : exp) :
    let d := write (mlit "v1") (Conv none []) env
    evaluate s d [Mat (ast.Ident (Short (mlit "v1"))) [(Pcon none [],e)]] =
      evaluate s d [e] := by
  intro d
  rw [evalMat _ _ _ _ (written _ _ _),evaluate_match.eq_2]
  · simp [pat_bindings,pats_bindings,ALL_DISTINCT,pmatch,pmatch_list,LENGTH]
    have eq : nsAppend (alist_to_ns []) d.v = d.v := by cases d.v; rfl
    rw [eq]
  · simp [MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH]

theorem evalFailure {φ : Type} (s : semanticPrimitives.state φ) (d : sem_env v)
    (hc : d.c = constructors) (msg : mlstring) :
    evaluate s d [Raise (Con (some (Short (mlit "Failure"))) [Lit (StrLit msg)])] =
      (s,Rerr (Rraise (Conv (some (ExnStamp 11)) [STRING_v msg]))) := by
  have h : evaluate s d [Con (some (Short (mlit "Failure"))) [Lit (StrLit msg)]] =
      (s,Rval [Conv (some (ExnStamp 11)) [STRING_v msg]]) := by
    rw [evaluate.eq_6]
    simp [hc,do_con_check,findFailure,LENGTH,REVERSE,evaluate.eq_3,build_conv,STRING_v]
  rw [evaluate.eq_4,h]
  rfl

theorem termDestEval {φ : Type} (s : semanticPrimitives.state φ)
    (env : sem_env v) (hc : env.c = constructors)
    (k : mlstring) (i : Nat) (hk : nsLookup constructors (Short k) = some (2,TypeStamp k 42 i))
    (m : mlstring) (j : Nat) (x y : v) (e : exp) (msg : mlstring) :
    let w := Conv (some (TypeStamp m 42 j)) [x,y]
    let d := write (mlit "v13") w env
    evaluate s d [Let none (Assert (ast.Ident (Short (mlit "v13"))) (ConsA (Short (mlit "Const"))))
         (Mat (ast.Ident (Short (mlit "v13")))
            [(Pcon (some (Short k)) [Pvar (mlit "v8"), Pvar (mlit "v7")],e),
             (Pvar (mlit "v12"),Raise (Con (some (Short (mlit "Failure"))) [Lit (StrLit msg)]))])] =
      if k = m ∧ i = j then
        evaluate s {d with v := nsAppend (alist_to_ns [(mlit "v7",y),(mlit "v8",x)]) d.v} [e]
      else (s,Rerr (Rraise (Conv (some (ExnStamp 11)) [STRING_v msg]))) := by
  intro w d
  have h : mlit "v7" ≠ mlit "v8" := by
    intro he
    cases (sameName_iff _ _).mpr he
  have he : lookup d.v (Short (mlit "v13")) = some w := written _ _ _
  have hd : d.c = constructors := hc
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans he),evalMat _ _ _ _ he]
  · rw [evaluate_match.eq_2]
    by_cases hh : k = m ∧ i = j
    · obtain ⟨rfl,rfl⟩ := hh
      simp [hd,w,pat_bindings,pats_bindings,ALL_DISTINCT,h,pmatch,pmatch_list,hk,same_type,same_ctor,LENGTH]
    · simp [hd,w,pat_bindings,pats_bindings,ALL_DISTINCT,h,pmatch,pmatch_list,hk,same_type,same_ctor,
        LENGTH,hh,evaluate_match.eq_2]
      apply evalFailure; rfl
  · rw [hd]
    simp [w,MAP,can_pmatch_all,pmatch,pmatch_list,hk,same_type,same_ctor,LENGTH]
    split <;> simp
  · rw [hd]
    simp [w,check_shape,pmatch,pmatch_list,con_arity,findConst,same_type,same_ctor,LENGTH,REPLICATE]
    split <;> simp

theorem readTypes {φ : Type} [Nonempty φ]
    (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_type_constants")) = some the_type_constants →
    EvalM ro env st (App Opderef [ast.Ident (Short (mlit "the_type_constants"))])
      (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE holKernel.get_the_type_constants) (HOL_STORE, p) := by
  intro hv
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rfl
  rw [eq]
  exact EvalM_read_heap ro env st p _ the_type_constants (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE rest
    holKernel.hol_refs.the_type_constants hv

theorem typeDestEval {φ : Type} (s : semanticPrimitives.state φ)
    (env : sem_env v) (hc : env.c = constructors) (t : holSyntax.type) (a b : exp) :
    let d := write (mlit "v4") (TYPE_v t) env
    evaluate s d [Let none (Assert (ast.Ident (Short (mlit "v4"))) (ConsA (Short (mlit "Tyvar"))))
      (Mat (ast.Ident (Short (mlit "v4")))
        [(Pcon (some (Short (mlit "Tyvar"))) (MAP Pvar [mlit "v1"]),a),
         (Pcon (some (Short (mlit "Tyapp"))) (MAP Pvar [mlit "v3",mlit "v2"]),b)])] =
      match t with
      | .Tyvar n => evaluate s {d with v := nsAppend (alist_to_ns [(mlit "v1",STRING_v n)]) d.v} [a]
      | .Tyapp n l => evaluate s {d with v := nsAppend (alist_to_ns
           [(mlit "v2",LIST_v id (l.map TYPE_v)),(mlit "v3",STRING_v n)]) d.v} [b] := by
  intro d
  have hn : mlit "v2" ≠ mlit "v3" := by
    intro he
    cases (sameName_iff _ _).mpr he
  have he := written env (mlit "v4") (TYPE_v t)
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans he) (by simp only [write,hc]; exact shapeType t),evalMat _ _ _ _ he]
  · rw [evaluate_match.eq_2]
    cases t <;> simp [d,write,hc,TYPE_v,MAP,pat_bindings,pats_bindings,ALL_DISTINCT,hn,pmatch,pmatch_list,
      findTyvar,findTyapp,same_type,same_ctor,LENGTH,evaluate_match.eq_2]
  · cases t <;> simp [write,hc,TYPE_v,MAP,can_pmatch_all,pmatch,pmatch_list,findTyvar,findTyapp,same_type,same_ctor,LENGTH]

theorem listTypes (l : List holSyntax.type) : LIST_TYPE TYPE_TYPE l (LIST_v id (l.map TYPE_v)) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem evalConPair {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (n : mlstring) (a b : exp) {x y : v} {st : stamp}
    (hc : nsLookup env.c (Short n) = some (2,st))
    (ha : evaluate s env [a] = (s,Rval [x]))
    (hb : evaluate s env [b] = (s,Rval [y])) :
    evaluate s env [Con (some (Short n)) [a,b]] = (s,Rval [Conv (some st) [x,y]]) := by
  have hab : evaluate s env [b,a] = (s,Rval [y,x]) := by
    rw [evaluate.eq_2,Aux.M6PartA.fix hb]
    simp [ha,HD]
  rw [evaluate.eq_6]
  simp [LENGTH,do_con_check,hc,REVERSE,hab,build_conv]

theorem evalNil {φ : Type} (s : semanticPrimitives.state φ) (env : sem_env v)
    (hc : env.c = constructors) :
    evaluate s env [Con (some (Short (mlit "[]"))) []] = (s,Rval [LIST_v id ([] : List v)]) := by
  rw [evaluate.eq_6]
  simp [LENGTH,do_con_check,hc,findNil,REVERSE,evaluate.eq_1,build_conv,LIST_v]

theorem codomainEval (env : sem_env v) (hc : env.c = constructors) (t : holSyntax.type) :
    let d := write (mlit "v25") (TYPE_v t) env
    Eval d (Let none (Assert (ast.Ident (Short (mlit "v25"))) (ConsA (Short (mlit "Tyvar"))))
         (Mat (ast.Ident (Short (mlit "v25")))
            [(Pcon (some (Short (mlit "Tyapp")))
                [Pvar (mlit "v20"), Pcon (some (Short (mlit "::"))) [Pvar (mlit "v18"), Pcon (some (Short (mlit "::"))) [Pvar (mlit "v16"), Pvar (mlit "v15")]]],
              ast.Ident (Short (mlit "v16"))), (Pvar (mlit "v24"),ast.Ident (Short (mlit "v25")))]))
      (TYPE_TYPE (holSyntax.codomain t)) := by
  intro d
  refine fromEval (w := TYPE_v (holSyntax.codomain t)) rfl ?_
  intro s
  have h1 : mlit "v15" ≠ mlit "v16" := by intro h; cases (sameName_iff _ _).mpr h
  have h2 : mlit "v15" ≠ mlit "v18" := by intro h; cases (sameName_iff _ _).mpr h
  have h3 : mlit "v15" ≠ mlit "v20" := by intro h; cases (sameName_iff _ _).mpr h
  have h4 : mlit "v16" ≠ mlit "v18" := by intro h; cases (sameName_iff _ _).mpr h
  have h5 : mlit "v16" ≠ mlit "v20" := by intro h; cases (sameName_iff _ _).mpr h
  have h6 : mlit "v18" ≠ mlit "v20" := by intro h; cases (sameName_iff _ _).mpr h
  have he := written env (mlit "v25") (TYPE_v t)
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans he) (by simp only [write,hc]; exact shapeType t),
      evalMat _ _ _ _ he]
  all_goals
    rcases t with n | ⟨n, _ | ⟨a, _ | ⟨b,l⟩⟩⟩
  all_goals
    simp [write,hc,holSyntax.codomain,TYPE_v,LIST_v,MAP,pat_bindings,pats_bindings,ALL_DISTINCT,
      h1,h2,h3,h4,h5,h6,pmatch,pmatch_list,can_pmatch_all,
      findTyvar,findTyapp,findCons,same_type,same_ctor,LENGTH,evaluate_match.eq_2]
  all_goals apply evalIdent; cases env.v <;> rfl

theorem withAssert {env : sem_env v} {n : mlstring} {sa : shape_assert} {e : exp}
    {w : v} {P : v → Prop} (hs : check_shape constructors sa w) (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some w) (h : Eval env e P) :
    Eval env (Let none (Assert (ast.Ident (Short n)) sa) e) P := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := h rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans hv) (hc.symm ▸ hs)]
  exact he

theorem withAssertM {φ : Type} {p : ffi_proj φ} {st : holKernel.hol_refs}
    {env : sem_env v} {n : mlstring} {sa : shape_assert} {e : exp}
    {w : v} {P : holKernel.hol_refs → holKernel.hol_refs × result (List v) v → Prop}
    (hs : check_shape constructors sa w) (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some w) (h : EvalM False env st e P (HOL_STORE,p)) :
    EvalM False env st (Let none (Assert (ast.Ident (Short n)) sa) e) P (HOL_STORE,p) := by
  intro s hr
  obtain ⟨t,r,y,k,he,hp,hf⟩ := h s hr
  refine ⟨t,r,y,k,?_,hp,hf⟩
  rw [letAssert _ _ _ _ _ ((lookup_eq _ _).trans hv) (hc.symm ▸ hs)]
  exact he

theorem lookupEval {env : sem_env v} {n : mlstring} {w : v} {P : v → Prop}
    (hp : P w) (hv : lookup env.v (Short n) = some w) :
    Eval env (ast.Ident (Short n)) P :=
  fromEval hp (fun s => evalIdent s _ _ hv)

theorem shapeList {α : Type} {A : α → v → Prop} {sa : shape_assert}
    (ha : ∀ {x w}, A x w → check_shape constructors sa w)
    {xs : List α} {w : v} (hw : LIST_TYPE A xs w) :
    check_shape constructors (ListA sa) w := by
  induction xs generalizing w with
  | nil =>
    change w = _ at hw
    subst w
    simp [check_shape,v_to_list,list_type_num,EVERY]
  | cons x xs ih =>
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    specialize ih hz
    rw [check_shape] at ih
    cases he : v_to_list z <;> simp [he] at ih
    simp [check_shape,v_to_list,list_type_num,he,EVERY,ha hu,ih]

theorem shapeTyPair {x : holSyntax.type × holSyntax.type} {w : v}
    (h : PAIR_TYPE TYPE_TYPE TYPE_TYPE x w) :
    check_shape constructors (TupleA [ConsA (Short (mlit "Tyvar")), ConsA (Short (mlit "Tyvar"))]) w := by
  obtain ⟨u,z,rfl,hu,hz⟩ := h
  change u = TYPE_v x.1 at hu
  change z = TYPE_v x.2 at hz
  subst u z
  exact ⟨shapeType _,shapeType _,trivial⟩

theorem shapeTy {x : holSyntax.type} {w : v} (h : TYPE_TYPE x w) :
    check_shape constructors (ConsA (Short (mlit "Tyvar"))) w := by
  change w = TYPE_v x at h
  subst w
  exact shapeType x

theorem recEval {env : sem_env v} {n f : mlstring} {e : exp} {B : v → Prop} {w : v}
    (h : Eval (write n w (write_rec [(f,n,e)] env env)) e B) :
    ∀ rs po, ∃ env' a more po' u,
      do_opapp [Recclosure env [(f,n,e)] f,w] = some (env',a) ∧ eval_rel (build_state rs po) env' a
        (build_state (rs ++ more) po') u ∧ B u := by
  intro rs po
  obtain ⟨u,j,p,he,hb⟩ := h rs po
  refine ⟨_,_,j,p,u,?_,he,hb⟩
  simp [do_opapp,find_recfun,ALL_DISTINCT,MAP,write_rec,write,build_rec_env]

theorem matchNil {env : sem_env v} {n : mlstring} {a b : exp} {B : v → Prop}
    (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some (Conv (some (TypeStamp (mlit "[]") 1 0)) []))
    (ha : Eval env a B) :
    Eval env (Mat (ast.Ident (Short n))
        [(Pcon (some (Short (mlit "[]"))) [],a),
         (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"),Pvar (mlit "v1")],b)]) B := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := ha rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  have hn : mlit "v1" ≠ mlit "v2" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ hv]
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor,
    evaluate_match.eq_2,pat_bindings,pats_bindings,ALL_DISTINCT,hn]
  rw [← hc]
  have hem : nsAppend (alist_to_ns []) env.v = env.v := by cases env.v <;> rfl
  rw [hem]
  exact he
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor]

theorem matchCons {env : sem_env v} {n : mlstring} {a b : exp} {B : v → Prop} {x y : v}
    (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]))
    (ha : Eval {env with v := nsAppend (alist_to_ns [(mlit "v1",y),(mlit "v2",x)]) env.v} b B) :
    Eval env (Mat (ast.Ident (Short n))
        [(Pcon (some (Short (mlit "[]"))) [],a),
         (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"),Pvar (mlit "v1")],b)]) B := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := ha rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  have hn : mlit "v1" ≠ mlit "v2" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ hv]
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor,
    evaluate_match.eq_2,pat_bindings,pats_bindings,ALL_DISTINCT,hn]
  rw [← hc]
  exact he
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor]

theorem insertArrow {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.insert insert_1_v := by
  intro ha x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  unfold holSyntaxExtra.insert
  refine Aux.M5PartA.ifBool (p := MEM x y) ?_ ?_ ?_
  · refine Eval_Arrow (LIST_TYPE a) _ (MEMBER x) _ _ _ y ?_ (lookupEval hz rfl)
    refine Eval_Arrow a _ MEMBER _ _ _ x ?_ (lookupEval hu rfl)
    exact Eval_Var_Long _ _ (memberArrow a ha) _ _ _ (by rw [lookup_eq]; rfl)
  · intro h
    rw [if_pos h]
    exact lookupEval hz rfl
  · intro h
    rw [if_neg h]
    refine fromEval (w := Conv (some (TypeStamp (mlit "::") 1 1)) [u,z]) ⟨u,z,rfl,hu,hz⟩ ?_
    intro s
    exact evalConPair s _ _ _ _ (by exact findCons) (evalIdent _ _ _ rfl) (evalIdent _ _ _ rfl)

theorem itlistArrow {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow a a)) (Arrow (LIST_TYPE b) (Arrow a a)) holSyntaxExtra.itlist itlist_v := by
  intro f u hu
  apply recEval
  apply Eval_Fun
  intro z l hz
  induction l generalizing z u with
  | nil =>
    change z = _ at hz
    subst z
    apply Eval_Fun
    intro w x hw
    refine matchNil ?_ ?_ ?_ <;> try rfl
    exact lookupEval hw rfl
  | cons y ys ih =>
    obtain ⟨v,t,rfl,hv,ht⟩ := hz
    apply Eval_Fun
    intro w x hw
    refine matchCons (x := v) (y := t) ?_ ?_ ?_ <;> try rfl
    rw [holSyntaxExtra.itlist]
    refine Eval_Arrow a a (f y) _ _ _ (holSyntaxExtra.itlist f ys x) ?_ ?_
    · exact Eval_Arrow b _ f _ _ _ y (lookupEval hu rfl) (lookupEval hv rfl)
    refine Eval_Arrow a a (holSyntaxExtra.itlist f ys) _ _ _ x ?_ (lookupEval hw rfl)
    refine Eval_Arrow (ml_translator.Eq (LIST_TYPE b) ys) _ (holSyntaxExtra.itlist f) _ _ _ ys ?_ ?_
    · refine Eval_Arrow (ml_translator.Eq (Arrow b (Arrow a a)) f) _ holSyntaxExtra.itlist _ _ _ f ?_ ?_
      · refine lookupEval (w := itlist_v) ?_ rfl
        rintro _ u₂ ⟨rfl,h⟩
        apply recEval
        apply Eval_Fun_Eq
        intro t ht
        exact ih u₂ h t ht
      · exact lookupEval ⟨rfl,hu⟩ rfl
    · exact lookupEval ⟨rfl,ht⟩ rfl

open std_prelude (ORDERING_TYPE)
theorem orderingEval (env : sem_env v) (n : mlstring) (o : ordering)
    {t : stamp} (hl : nsLookup env.c (Short n) = some (0,t))
    (ht : ORDERING_TYPE o (Conv (some t) [])) :
    Eval env (Con (some (Short n)) []) (ORDERING_TYPE o) := by
  apply fromEval ht
  intro s
  rw [evaluate.eq_6]
  simp [LENGTH,do_con_check,hl,REVERSE,evaluate.eq_1,build_conv]

theorem curriedM {α β φ : Type} {p : ffi_proj φ} {A : α → v → Prop}
    {B : H β holKernel.hol_refs} {f : α → β} {env : sem_env v} {n : mlstring} {e : exp}
    {st : holKernel.hol_refs}
    (h : ∀ x w, A x w → ∀ s, EvalM False (write n w env) s e (B (f x)) (HOL_STORE,p)) :
    EvalM False env st (Fun n e) (ArrowM False (HOL_STORE,p) (PURE A) B f) (HOL_STORE,p) := by
  apply Eval_IMP_PURE
  exact fromEval (monadicClosure h) (fun _ => evaluate.eq_8 _ _ _ _)

theorem evalFunType {env : sem_env v} {s : semanticPrimitives.state Unit}
    {a b : exp} {x y : holSyntax.type} (hc : env.c = constructors)
    (hx : evaluate s env [a] = (s,Rval [TYPE_v x]))
    (hy : evaluate s env [b] = (s,Rval [TYPE_v y])) :
    evaluate s env [Con (some (Short (mlit "Tyapp")))
      [Lit (StrLit (mlit "fun")),Con (some (Short (mlit "::")))
      [a,Con (some (Short (mlit "::"))) [b,Con (some (Short (mlit "[]"))) []]]]] =
      (s,Rval [TYPE_v (holSyntax.Fun x y)]) := by
  simp only [holSyntax.Fun,TYPE_v,List.map_cons,List.map_nil,LIST_v,MAP]
  exact evalConPair s env _ _ _ (by rw [hc]; exact findTyapp) (evaluate.eq_3 _ _ (StrLit (mlit "fun")))
    (evalConPair s env _ _ _ (by rw [hc]; exact findCons) hx
      (evalConPair s env _ _ _ (by rw [hc]; exact findCons) hy (evalNil s env hc)))

theorem matchNil43 {env : sem_env v} {n : mlstring} {a b : exp} {B : v → Prop}
    (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some (Conv (some (TypeStamp (mlit "[]") 1 0)) []))
    (ha : Eval env a B) :
    Eval env (Mat (ast.Ident (Short n))
        [(Pcon (some (Short (mlit "[]"))) [],a),
         (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v4"),Pvar (mlit "v3")],b)]) B := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := ha rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  have hn : mlit "v3" ≠ mlit "v4" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ hv]
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor,
    evaluate_match.eq_2,pat_bindings,pats_bindings,ALL_DISTINCT,hn]
  rw [← hc]
  have hem : nsAppend (alist_to_ns []) env.v = env.v := by cases env.v <;> rfl
  rw [hem]
  exact he
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor]

theorem matchCons43 {env : sem_env v} {n : mlstring} {a b : exp} {B : v → Prop} {x y : v}
    (hc : env.c = constructors)
    (hv : lookup env.v (Short n) = some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]))
    (ha : Eval {env with v := nsAppend (alist_to_ns [(mlit "v3",y),(mlit "v4",x)]) env.v} b B) :
    Eval env (Mat (ast.Ident (Short n))
        [(Pcon (some (Short (mlit "[]"))) [],a),
         (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v4"),Pvar (mlit "v3")],b)]) B := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := ha rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  have hn : mlit "v3" ≠ mlit "v4" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ hv]
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor,
    evaluate_match.eq_2,pat_bindings,pats_bindings,ALL_DISTINCT,hn]
  rw [← hc]
  exact he
  simp [hc,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,findNil,findCons,same_type,same_ctor]

theorem matchPair {env : sem_env v} {n : mlstring} {e : exp} {B : v → Prop} {x y : v}
    (hv : lookup env.v (Short n) = some (Conv none [x,y]))
    (ha : Eval {env with v := nsAppend (alist_to_ns [(mlit "v1",y),(mlit "v2",x)]) env.v} e B) :
    Eval env (Mat (ast.Ident (Short n))
      [(Pcon none [Pvar (mlit "v2"),Pvar (mlit "v1")],e)]) B := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := ha rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  have hn : mlit "v1" ≠ mlit "v2" := by
    intro h
    cases (sameName_iff _ _).mpr h
  rw [evalMat _ _ _ _ hv,evaluate_match.eq_2]
  · simp [pat_bindings,pats_bindings,ALL_DISTINCT,hn,pmatch,pmatch_list,LENGTH]
    exact he
  · simp [MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH]

end Aux.M24PartC

/-! certificates of the kernel functions, found by the tactic `hk_core` of `CakeML.Aux.M24PartC.Tactic` -/
namespace Aux.M24PartC
open Classical HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep ml_monad_translator cfHeapsBase ml_hol_kernel_funsProg
open evaluate
open std_prelude (ORDERING_TYPE)
open _root_.Aux.M7PartE (getName getName_eq con0 con1 con2 con4 Ap arr2)
open _root_.Aux.MCUPartC (recA1 recA2 recA3)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-! values of the types of the kernel -/

inductive StringV : mlstring → v → Prop
  | mk {n : mlstring} : StringV n (Litv (StrLit n))

theorem inv_STRING_TYPE {n : mlstring} {w : v} (h : STRING_TYPE n w) : StringV n w := by
  cases h; exact .mk

inductive TypeV : holSyntax.type → v → Prop
  | tyvar {n : mlstring} {u : v} (h1 : STRING_TYPE n u) :
      TypeV (.Tyvar n) (Conv (some (TypeStamp (mlit "Tyvar") 41 0)) [u])
  | tyapp {n : mlstring} {l : List holSyntax.type} {u w : v} (h1 : STRING_TYPE n u) (h2 : LIST_TYPE TYPE_TYPE l w) :
      TypeV (.Tyapp n l) (Conv (some (TypeStamp (mlit "Tyapp") 41 1)) [u,w])

theorem listTy_iff {l : List holSyntax.type} {w : v} : LIST_TYPE TYPE_TYPE l w ↔ w = LIST_v id (l.map TYPE_v) := by
  induction l generalizing w with
  | nil => exact Iff.rfl
  | cons x l ih =>
    constructor
    · rintro ⟨u,z,rfl,hu,hz⟩
      cases hu
      cases ih.mp hz
      rfl
    · rintro rfl
      exact ⟨_,_,rfl,rfl,ih.mpr rfl⟩

theorem inv_TYPE_TYPE {t : holSyntax.type} {w : v} (h : TYPE_TYPE t w) : TypeV t w := by
  cases h
  cases t with
  | Tyvar n => simp only [TYPE_v]; exact .tyvar rfl
  | Tyapp n l => simp only [TYPE_v]; exact .tyapp rfl (listTy_iff.mpr rfl)

inductive TermV : holSyntax.term → v → Prop
  | var {n : mlstring} {t : holSyntax.type} {u w : v} (h1 : STRING_TYPE n u) (h2 : TYPE_TYPE t w) :
      TermV (.Var n t) (Conv (some (TypeStamp (mlit "Var") 42 0)) [u,w])
  | const {n : mlstring} {t : holSyntax.type} {u w : v} (h1 : STRING_TYPE n u) (h2 : TYPE_TYPE t w) :
      TermV (.Const n t) (Conv (some (TypeStamp (mlit "Const") 42 1)) [u,w])
  | comb {x y : holSyntax.term} {u w : v} (h1 : TERM_TYPE x u) (h2 : TERM_TYPE y w) :
      TermV (.Comb x y) (Conv (some (TypeStamp (mlit "Comb") 42 2)) [u,w])
  | abs {x y : holSyntax.term} {u w : v} (h1 : TERM_TYPE x u) (h2 : TERM_TYPE y w) :
      TermV (.Abs x y) (Conv (some (TypeStamp (mlit "Abs") 42 3)) [u,w])

theorem inv_TERM_TYPE {t : holSyntax.term} {w : v} (h : TERM_TYPE t w) : TermV t w := by
  cases t <;> obtain ⟨u,z,rfl,h1,h2⟩ := h
  · exact .var h1 h2
  · exact .const h1 h2
  · exact .comb h1 h2
  · exact .abs h1 h2

inductive ThmV : holKernel.thm → v → Prop
  | mk {l : List holSyntax.term} {t : holSyntax.term} {u w : v} (h1 : LIST_TYPE TERM_TYPE l u) (h2 : TERM_TYPE t w) :
      ThmV (.Sequent l t) (Conv (some (TypeStamp (mlit "Sequent") 43 0)) [u,w])

theorem inv_THM_TYPE {t : holKernel.thm} {w : v} (h : THM_TYPE t w) : ThmV t w := by
  cases t; obtain ⟨u,z,rfl,h1,h2⟩ := h; exact .mk h1 h2

section Con
variable {env : sem_env v} {a b c d : exp}

theorem con_Tyvar {n : mlstring} (h : getName env.c (Short (mlit "Tyvar")) = some (1,TypeStamp (mlit "Tyvar") 41 0))
    (ha : ml_translator.Eval env a (STRING_TYPE n)) :
    ml_translator.Eval env (Con (some (Short (mlit "Tyvar"))) [a]) (TYPE_TYPE (.Tyvar n)) :=
  con1 h ha fun u hu => by cases hu; simp only [TYPE_TYPE, TYPE_v]

theorem con_Tyapp {n : mlstring} {l : List holSyntax.type}
    (h : getName env.c (Short (mlit "Tyapp")) = some (2,TypeStamp (mlit "Tyapp") 41 1))
    (ha : ml_translator.Eval env a (STRING_TYPE n)) (hb : ml_translator.Eval env b (LIST_TYPE TYPE_TYPE l)) :
    ml_translator.Eval env (Con (some (Short (mlit "Tyapp"))) [a,b]) (TYPE_TYPE (.Tyapp n l)) :=
  con2 h ha hb fun u w hu hw => by cases hu; cases listTy_iff.mp hw; simp only [TYPE_TYPE, TYPE_v]

theorem con_Var {n : mlstring} {t : holSyntax.type}
    (h : getName env.c (Short (mlit "Var")) = some (2,TypeStamp (mlit "Var") 42 0))
    (ha : ml_translator.Eval env a (STRING_TYPE n)) (hb : ml_translator.Eval env b (TYPE_TYPE t)) :
    ml_translator.Eval env (Con (some (Short (mlit "Var"))) [a,b]) (TERM_TYPE (.Var n t)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Const {n : mlstring} {t : holSyntax.type}
    (h : getName env.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1))
    (ha : ml_translator.Eval env a (STRING_TYPE n)) (hb : ml_translator.Eval env b (TYPE_TYPE t)) :
    ml_translator.Eval env (Con (some (Short (mlit "Const"))) [a,b]) (TERM_TYPE (.Const n t)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Comb {x y : holSyntax.term}
    (h : getName env.c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2))
    (ha : ml_translator.Eval env a (TERM_TYPE x)) (hb : ml_translator.Eval env b (TERM_TYPE y)) :
    ml_translator.Eval env (Con (some (Short (mlit "Comb"))) [a,b]) (TERM_TYPE (.Comb x y)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Abs {x y : holSyntax.term}
    (h : getName env.c (Short (mlit "Abs")) = some (2,TypeStamp (mlit "Abs") 42 3))
    (ha : ml_translator.Eval env a (TERM_TYPE x)) (hb : ml_translator.Eval env b (TERM_TYPE y)) :
    ml_translator.Eval env (Con (some (Short (mlit "Abs"))) [a,b]) (TERM_TYPE (.Abs x y)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Sequent {l : List holSyntax.term} {t : holSyntax.term}
    (h : getName env.c (Short (mlit "Sequent")) = some (2,TypeStamp (mlit "Sequent") 43 0))
    (ha : ml_translator.Eval env a (LIST_TYPE TERM_TYPE l)) (hb : ml_translator.Eval env b (TERM_TYPE t)) :
    ml_translator.Eval env (Con (some (Short (mlit "Sequent"))) [a,b]) (THM_TYPE (.Sequent l t)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Constspec {l : List (mlstring × holSyntax.term)} {t : holSyntax.term}
    (h : getName env.c (Short (mlit "Constspec")) = some (2,TypeStamp (mlit "Constspec") 44 0))
    (ha : ml_translator.Eval env a (LIST_TYPE (PAIR_TYPE STRING_TYPE TERM_TYPE) l))
    (hb : ml_translator.Eval env b (TERM_TYPE t)) :
    ml_translator.Eval env (Con (some (Short (mlit "Constspec"))) [a,b]) (UPDATE_TYPE (.ConstSpec l t)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Typedefn {x : mlstring} {y : holSyntax.term} {z t : mlstring}
    (h : getName env.c (Short (mlit "Typedefn")) = some (4,TypeStamp (mlit "Typedefn") 44 1))
    (ha : ml_translator.Eval env a (STRING_TYPE x)) (hb : ml_translator.Eval env b (TERM_TYPE y))
    (hc : ml_translator.Eval env c (STRING_TYPE z)) (hd : ml_translator.Eval env d (STRING_TYPE t)) :
    ml_translator.Eval env (Con (some (Short (mlit "Typedefn"))) [a,b,c,d]) (UPDATE_TYPE (.TypeDefn x y z t)) :=
  con4 h ha hb hc hd fun u w r s h1 h2 h3 h4 => ⟨u,w,r,s,rfl,h1,h2,h3,h4⟩

theorem con_Newtype {x : mlstring} {y : Nat}
    (h : getName env.c (Short (mlit "Newtype")) = some (2,TypeStamp (mlit "Newtype") 44 2))
    (ha : ml_translator.Eval env a (STRING_TYPE x)) (hb : ml_translator.Eval env b (NUM y)) :
    ml_translator.Eval env (Con (some (Short (mlit "Newtype"))) [a,b]) (UPDATE_TYPE (.NewType x y)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Newconst {x : mlstring} {y : holSyntax.type}
    (h : getName env.c (Short (mlit "Newconst")) = some (2,TypeStamp (mlit "Newconst") 44 3))
    (ha : ml_translator.Eval env a (STRING_TYPE x)) (hb : ml_translator.Eval env b (TYPE_TYPE y)) :
    ml_translator.Eval env (Con (some (Short (mlit "Newconst"))) [a,b]) (UPDATE_TYPE (.NewConst x y)) :=
  con2 h ha hb fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem con_Newaxiom {x : holSyntax.term}
    (h : getName env.c (Short (mlit "Newaxiom")) = some (1,TypeStamp (mlit "Newaxiom") 44 4))
    (ha : ml_translator.Eval env a (TERM_TYPE x)) :
    ml_translator.Eval env (Con (some (Short (mlit "Newaxiom"))) [a]) (UPDATE_TYPE (.NewAxiom x)) :=
  con1 h ha fun u hu => ⟨u,rfl,hu⟩
end Con

/-! shapes -/

theorem sh_STRING_TYPE : ShOK constructors (PrimA StrT) STRING_TYPE := by
  rintro x _ rfl; simp [check_shape, check_type, STRING_v]
theorem sh_TERM_TYPE : ShOK constructors (ConsA (Short (mlit "Const"))) TERM_TYPE := fun _ _ h => shapeTerm h
theorem sh_TYPE_TYPE : ShOK constructors (ConsA (Short (mlit "Tyvar"))) TYPE_TYPE := fun _ _ h => shapeTy h
theorem sh_LIST_TYPE {α : Type} {A : α → v → Prop} {sa : shape_assert} (h : ShOK constructors sa A) :
    ShOK constructors (ListA sa) (LIST_TYPE A) := fun _ _ g => shapeList (h _ _) g
theorem sh_PAIR_TYPE {α β : Type} {A : α → v → Prop} {B : β → v → Prop} {sa sb : shape_assert}
    (h : ShOK constructors sa A) (g : ShOK constructors sb B) :
    ShOK constructors (TupleA [sa,sb]) (PAIR_TYPE A B) := by
  rintro x _ ⟨u,w,rfl,hu,hw⟩
  exact ⟨h _ _ hu, g _ _ hw, trivial⟩

/-! equality types -/

mutual
theorem eqTy : ∀ t : holSyntax.type, no_closures (TYPE_v t) ∧
    ∀ t', (TYPE_v t = TYPE_v t' ↔ t = t') ∧ types_match (TYPE_v t) (TYPE_v t')
  | .Tyvar n => by
    refine ⟨by simp [TYPE_v, STRING_v, no_closures], ?_⟩
    intro t'
    cases t' <;> simp [TYPE_v, STRING_v, types_match, types_match_list, ctor_same_type, same_type, lit_same_type]
  | .Tyapp n l => by
    have h := eqTys l
    refine ⟨by simp [TYPE_v, STRING_v, no_closures, h.1], ?_⟩
    intro t'
    cases t' with
    | Tyvar m => simp [TYPE_v, STRING_v, types_match, ctor_same_type, same_type]
    | Tyapp m k =>
      have g := h.2 k
      simp [TYPE_v, STRING_v, types_match, types_match_list, ctor_same_type, same_type, lit_same_type, g.1, g.2]
theorem eqTys : ∀ l : List holSyntax.type, no_closures (LIST_v id (l.map TYPE_v)) ∧
    ∀ k : List holSyntax.type, (LIST_v id (l.map TYPE_v) = LIST_v id (k.map TYPE_v) ↔ l = k) ∧
      types_match (LIST_v id (l.map TYPE_v)) (LIST_v id (k.map TYPE_v))
  | [] => by
    refine ⟨by simp [LIST_v, no_closures], ?_⟩
    intro k
    cases k <;> simp [LIST_v, types_match, types_match_list, ctor_same_type, same_type]
  | t :: l => by
    have h1 := eqTy t
    have h2 := eqTys l
    refine ⟨by simp [LIST_v, no_closures, h1.1, h2.1], ?_⟩
    intro k
    cases k with
    | nil => simp [LIST_v, types_match, ctor_same_type, same_type]
    | cons t' k =>
      have g1 := h1.2 t'
      have g2 := h2.2 k
      simp [LIST_v, types_match, types_match_list, ctor_same_type, same_type, g1.1, g1.2, g2.1, g2.2]
end

theorem eqty_TYPE_TYPE : EqualityType TYPE_TYPE := by
  refine ⟨?_,?_,?_⟩
  · rintro t _ rfl; exact (eqTy t).1
  · rintro t _ t' _ ⟨rfl,rfl⟩; exact ((eqTy t).2 t').1
  · rintro t _ t' _ ⟨rfl,rfl⟩; exact ((eqTy t).2 t').2

theorem eqty_TERM_TYPE : EqualityType TERM_TYPE := by
  have hs := _root_.Aux.MCUPartC.eqty_STRING_TYPE
  have ht := eqty_TYPE_TYPE
  refine ⟨?_,?_,?_⟩
  · intro t
    induction t with
    | Var n t => rintro _ ⟨u,w,rfl,h1,h2⟩; simp [no_closures, hs.1 _ _ h1, ht.1 _ _ h2]
    | Const n t => rintro _ ⟨u,w,rfl,h1,h2⟩; simp [no_closures, hs.1 _ _ h1, ht.1 _ _ h2]
    | Comb x y hx hy => rintro _ ⟨u,w,rfl,h1,h2⟩; simp [no_closures, hx _ h1, hy _ h2]
    | Abs x y hx hy => rintro _ ⟨u,w,rfl,h1,h2⟩; simp [no_closures, hx _ h1, hy _ h2]
  · suffices h : ∀ t t' u w, TERM_TYPE t u → TERM_TYPE t' w → (u = w ↔ t = t') from
      fun t u t' w ⟨h1,h2⟩ => h t t' u w h1 h2
    intro t
    induction t with
    | Var n t | Const n t =>
      intro t'; cases t' <;> rintro _ _ ⟨u,w,rfl,h1,h2⟩ ⟨u',w',rfl,h3,h4⟩ <;> first
        | (simp; done)
        | simp [hs.2.1 _ _ _ _ ⟨h1,h3⟩, ht.2.1 _ _ _ _ ⟨h2,h4⟩]
    | Comb x y hx hy | Abs x y hx hy =>
      intro t'; cases t' <;> rintro _ _ ⟨u,w,rfl,h1,h2⟩ ⟨u',w',rfl,h3,h4⟩ <;> first
        | (simp; done)
        | simp [hx _ _ _ h1 h3, hy _ _ _ h2 h4]
  · suffices h : ∀ t t' u w, TERM_TYPE t u → TERM_TYPE t' w → types_match u w from
      fun t u t' w ⟨h1,h2⟩ => h t t' u w h1 h2
    intro t
    induction t with
    | Var n t | Const n t =>
      intro t'; cases t' <;> rintro _ _ ⟨u,w,rfl,h1,h2⟩ ⟨u',w',rfl,h3,h4⟩ <;> first
        | (simp [types_match, ctor_same_type, same_type]; done)
        | simp [types_match, types_match_list, ctor_same_type, same_type, hs.2.2 _ _ _ _ ⟨h1,h3⟩, ht.2.2 _ _ _ _ ⟨h2,h4⟩]
    | Comb x y hx hy | Abs x y hx hy =>
      intro t'; cases t' <;> rintro _ _ ⟨u,w,rfl,h1,h2⟩ ⟨u',w',rfl,h3,h4⟩ <;> first
        | (simp [types_match, ctor_same_type, same_type]; done)
        | simp [types_match, types_match_list, ctor_same_type, same_type, hx _ _ _ h1 h3, hy _ _ _ h2 h4]

/-- the side conditions that are statements about equality types -/
local macro "hkEqty" : tactic => `(tactic| (repeat' first
    | assumption | exact eqty_TERM_TYPE | exact eqty_TYPE_TYPE | exact _root_.Aux.MCUPartC.eqty_STRING_TYPE
    | exact _root_.Aux.MCUPartC.eqty_ORDERING_TYPE | exact _root_.Aux.MCUPartC.eqty_NUM | exact _root_.Aux.MCUPartC.eqty_CHAR
    | apply _root_.Aux.MCUPartC.eqty_LIST_TYPE | apply _root_.Aux.MCUPartC.eqty_PAIR_TYPE))

local macro "hkRun" "[" hs:term,* "]" : tactic =>
  `(tactic| (hk_core [$hs,*] <;> try (first | (hkEqty; done) | with_reducible rfl | assumption | exact trivial | contradiction | omega)))

/-! references and exceptions -/

section Ref
open _root_.Aux.MCUPartB (refGet refSet at0 at1 at2 atNext atLast look)
variable {φ : Type} {env : sem_env v} {st : holKernel.hol_refs} {p : ffi_proj φ} {n : mlstring} {e : exp}

theorem rd_the_type_constants (h : getName env.v (Short n) = some the_type_constants) :
    EvalM False env st (App Opderef [ast.Ident (Short n)])
      (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE holKernel.get_the_type_constants) (HOL_STORE, p) :=
  refGet (get := holKernel.hol_refs.the_type_constants) at0 (look h)
theorem rd_the_term_constants (h : getName env.v (Short n) = some the_term_constants) :
    EvalM False env st (App Opderef [ast.Ident (Short n)])
      (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE holKernel.get_the_term_constants) (HOL_STORE, p) :=
  refGet (get := holKernel.hol_refs.the_term_constants) at1 (look h)
theorem rd_the_axioms (h : getName env.v (Short n) = some the_axioms) :
    EvalM False env st (App Opderef [ast.Ident (Short n)])
      (MONAD (LIST_TYPE THM_TYPE) HOL_EXN_TYPE holKernel.get_the_axioms) (HOL_STORE, p) :=
  refGet (get := holKernel.hol_refs.the_axioms) at2 (look h)
theorem rd_the_context (h : getName env.v (Short n) = some the_context) :
    EvalM False env st (App Opderef [ast.Ident (Short n)])
      (MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE holKernel.get_the_context) (HOL_STORE, p) :=
  refGet (get := holKernel.hol_refs.the_context) (atNext (atNext (atNext atLast))) (look h)

theorem wr_the_type_constants {x : List (mlstring × Nat)} (h : getName env.v (Short n) = some the_type_constants)
    (he : ml_translator.Eval env e (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) x)) :
    EvalM False env st (App Opassign [ast.Ident (Short n), e])
      (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_type_constants x)) (HOL_STORE, p) :=
  refSet (get := holKernel.hol_refs.the_type_constants) (set := fun y s => {s with the_type_constants := y})
    at0 (fun _ _ => rfl) (fun _ _ => rfl) (look h) he
theorem wr_the_term_constants {x : List (mlstring × holSyntax.type)} (h : getName env.v (Short n) = some the_term_constants)
    (he : ml_translator.Eval env e (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) x)) :
    EvalM False env st (App Opassign [ast.Ident (Short n), e])
      (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_term_constants x)) (HOL_STORE, p) :=
  refSet (get := holKernel.hol_refs.the_term_constants) (set := fun y s => {s with the_term_constants := y})
    at1 (fun _ _ => rfl) (fun _ _ => rfl) (look h) he
theorem wr_the_axioms {x : List holKernel.thm} (h : getName env.v (Short n) = some the_axioms)
    (he : ml_translator.Eval env e (LIST_TYPE THM_TYPE x)) :
    EvalM False env st (App Opassign [ast.Ident (Short n), e])
      (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_axioms x)) (HOL_STORE, p) :=
  refSet (get := holKernel.hol_refs.the_axioms) (set := fun y s => {s with the_axioms := y})
    at2 (fun _ _ => rfl) (fun _ _ => rfl) (look h) he
theorem wr_the_context {x : List holSyntax.update} (h : getName env.v (Short n) = some the_context)
    (he : ml_translator.Eval env e (LIST_TYPE UPDATE_TYPE x)) :
    EvalM False env st (App Opassign [ast.Ident (Short n), e])
      (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_context x)) (HOL_STORE, p) :=
  refSet (get := holKernel.hol_refs.the_context) (set := fun y s => {s with the_context := y})
    (atNext (atNext (atNext atLast))) (fun _ _ => rfl) (fun _ _ => rfl) (look h) he

variable {α σ : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {st : σ} {a : α → v → Prop}
  {S : α → σ → Prop} {F : holKernel.hol_exn → σ → v → Prop}

theorem rl_Failure {m : mlstring} (hc : getName env.c (Short (mlit "Failure")) = some (1,ExnStamp 11))
    (h : ml_translator.Eval env e (STRING_TYPE m)) (g : ∀ w, F (.Failure m) st w) :
    EvalM ro env st (Raise (Con (some (Short (mlit "Failure"))) [e])) (Post a HOL_EXN_TYPE S F) H :=
  pRaise (P := HOL_EXN_TYPE (.Failure m)) (con1 hc h fun u hu => ⟨u,rfl,hu⟩) fun w hw => ⟨_,hw,g w⟩

theorem rl_Clash {t : holSyntax.term} (hc : getName env.c (Short (mlit "Clash")) = some (1,ExnStamp 12))
    (h : ml_translator.Eval env e (TERM_TYPE t)) (g : ∀ w, F (.Clash t) st w) :
    EvalM ro env st (Raise (Con (some (Short (mlit "Clash"))) [e])) (Post a HOL_EXN_TYPE S F) H :=
  pRaise (P := HOL_EXN_TYPE (.Clash t)) (con1 hc h fun u hu => ⟨u,rfl,hu⟩) fun w hw => ⟨_,hw,g w⟩

theorem hl_Clash {n : mlstring} {e1 e2 : exp}
    (hc : getName env.c (Short (mlit "Clash")) = some (1,ExnStamp 12))
    (h : EvalM ro env st e1 (Post a HOL_EXN_TYPE S (fun y s w =>
      (∀ m, y = .Failure m → F (.Failure m) s w) ∧
      (∀ t, y = .Clash t → ∀ u, TERM_TYPE t u → EvalM ro (write n u env) s e2 (Post a HOL_EXN_TYPE S F) H))) H) :
    EvalM ro env st (Handle e1 [(Pcon (some (Short (mlit "Clash"))) [Pvar n],e2)]) (Post a HOL_EXN_TYPE S F) H := by
  intro s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h s hs
  rcases hp with ⟨x,w,h1,h2,h3⟩ | ⟨y,w,h1,h2,h3⟩
  · dsimp only at h1 h3
    subst h1
    refine ⟨_,_,_,k,?_,.inl ⟨x,w,rfl,h2,h3⟩,hf⟩
    rw [evaluate.eq_5, _root_.Aux.M6PartA.fix he]
  · dsimp only at h1 h3
    subst h1
    rw [getName_eq] at hc
    cases y with
    | Failure m =>
      obtain ⟨u,rfl,hu⟩ := h2
      refine ⟨_,_,_,k,?_,.inr ⟨.Failure m,_,rfl,⟨u,rfl,hu⟩,h3.1 m rfl⟩,hf⟩
      rw [evaluate.eq_5, _root_.Aux.M6PartA.fix he]
      simp [can_pmatch_all, MAP, pmatch, hc, same_type, same_ctor, LENGTH, evaluate_match.eq_2,
        evaluate_match.eq_1, pat_bindings, pats_bindings, ALL_DISTINCT]
    | Clash m =>
      obtain ⟨u,rfl,hu⟩ := h2
      obtain ⟨u',r',t',i,he',hm,hf'⟩ := h3.2 m rfl u hu _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
      obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
      refine ⟨u',r',t',l,?_,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
      rw [evaluate.eq_5, _root_.Aux.M6PartA.fix hl]
      have eq : ({env with v := nsAppend (alist_to_ns [(n,u)]) env.v} : sem_env v) = write n u env := by
        rcases env with ⟨⟨_,_⟩,_⟩
        rfl
      simp [can_pmatch_all, MAP, pmatch, pmatch_list, hc, same_type, same_ctor, LENGTH, evaluate_match.eq_2,
        pat_bindings, pats_bindings, ALL_DISTINCT, eq]
      exact he'
end Ref

theorem type_size {n : mlstring} {l : List holSyntax.type} {t : holSyntax.type} (h : t ∈ l) :
    sizeOf t < sizeOf (holSyntax.type.Tyapp n l) := by
  have := List.sizeOf_lt_of_mem h
  simp; omega

/-- sizes of subterms -/
local macro "hkSize" : tactic => `(tactic| first
  | (simp only [holSyntax.term.Comb.sizeOf_spec, holSyntax.term.Abs.sizeOf_spec, List.cons.sizeOf_spec]; omega)
  | exact type_size (by assumption))

/-! pure functions -/

section Pure
variable {α β : Type}

theorem c_rev_assocd_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType b) :
    Arrow b (Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a a)) holKernel.rev_assocd rev_assocd_v := by
  unfold rev_assocd_v
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  hkRun [] <;> simp_all [holKernel.rev_assocd]

theorem c_insert_1_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.insert insert_1_v := by
  hkRun []
  all_goals simp_all [holSyntaxExtra.insert, MEMBER, MEM]

theorem c_itlist_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow a a)) (Arrow (LIST_TYPE b) (Arrow a a)) holSyntaxExtra.itlist itlist_v := by
  unfold itlist_v
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  hkRun [] <;> simp_all [holSyntaxExtra.itlist]

theorem c_union_1_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.union union_1_v := by
  hkRun [] <;> rfl

theorem c_subtract_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.subtract subtract_v := by
  hkRun [] <;> rfl

theorem c_subset_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) BOOL) holKernel.subset subset_v := by
  hkRun [] <;> rfl

theorem mapOn {a : α → v → Prop} {b : β → v → Prop} {f : β → α} {l : List β} :
    Ap (Arrow (On l b) a f) (Ap (LIST_TYPE b l) (LIST_TYPE a (l.map f))) ListProg.map_1_v :=
  onList (arr2 (ListProg.map_1_v_thm a (On l b)))

theorem c_type_subst_v : Arrow (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)) (Arrow TYPE_TYPE TYPE_TYPE)
    holKernel.type_subst type_subst_v := by
  unfold type_subst_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  hkRun [mapOn]
  all_goals first | hkSize | simp_all [holKernel.type_subst]

theorem c_call_type_subst_v : Arrow (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)) (Arrow TYPE_TYPE TYPE_TYPE)
    holKernel.type_subst call_type_subst_v := by
  hkRun []

theorem c_alphavars_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE (PAIR_TYPE a a)) (Arrow a (Arrow a BOOL)) holKernel.alphavars alphavars_v := by
  unfold alphavars_v
  refine recA3 (fun xs _ _ => xs.length) rfl rfl ?_
  hkRun [] <;> simp_all [holKernel.alphavars]

theorem c_raconv_v : Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE BOOL))
    holKernel.raconv raconv_v := by
  unfold raconv_v
  refine recA3 (fun _ t _ => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holKernel.raconv]

theorem c_aconv_v : Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holKernel.aconv aconv_v := by
  hkRun [] <;> rfl

theorem c_frees_v : Arrow TERM_TYPE (LIST_TYPE TERM_TYPE) holSyntaxExtra.frees frees_v := by
  unfold frees_v
  refine recA1 (fun t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holSyntaxExtra.frees]

theorem c_freesin_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE BOOL) holKernel.freesin freesin_v := by
  unfold freesin_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holKernel.freesin, MEMBER, MEM]

theorem c_vfree_in_v : Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holSyntaxExtra.vfree_in vfree_in_v := by
  unfold vfree_in_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holSyntaxExtra.vfree_in]

theorem c_tyvars_v : Arrow TYPE_TYPE (LIST_TYPE STRING_TYPE) holKernel.tyvars tyvars_v := by
  unfold tyvars_v
  refine recA1 (fun t => sizeOf t) rfl rfl ?_
  hkRun [mapOn]
  all_goals first | hkSize | simp [holKernel.tyvars]

theorem c_type_vars_in_term_v : Arrow TERM_TYPE (LIST_TYPE STRING_TYPE) holKernel.type_vars_in_term type_vars_in_term_v := by
  unfold type_vars_in_term_v
  refine recA1 (fun t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holKernel.type_vars_in_term]

theorem c_is_var_v : Arrow TERM_TYPE BOOL holKernel.is_var is_var_v := by
  hkRun []
  all_goals simp [holKernel.is_var]

theorem c_call_frees_v : Arrow TERM_TYPE (LIST_TYPE TERM_TYPE) holSyntaxExtra.frees call_frees_v := by hkRun []
theorem c_call_tyvars_v : Arrow TYPE_TYPE (LIST_TYPE STRING_TYPE) holKernel.tyvars call_tyvars_v := by hkRun []
theorem c_call_type_vars_in_term_v :
    Arrow TERM_TYPE (LIST_TYPE STRING_TYPE) holKernel.type_vars_in_term call_type_vars_in_term_v := by hkRun []
theorem c_call_vfree_in_v : Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holSyntaxExtra.vfree_in call_vfree_in_v := by hkRun []
theorem c_call_freesin_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE BOOL) holKernel.freesin call_freesin_v := by hkRun []

theorem c_freesl_v : Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE) holKernel.freesl freesl_v := by
  hkRun [] <;> rfl

theorem c_is_eq_v : Arrow TERM_TYPE BOOL holKernel.is_eq is_eq_v := by
  hkRun []
  all_goals simp_all [holKernel.is_eq]

/-! comparisons -/

theorem listCmp (l : List holSyntax.type) (h : ∀ x ∈ l, ∀ y, type_compare x y = holSyntax.type_cmp x y) :
    ∀ k, type_list_compare l k = list_cmp holSyntax.type_cmp l k := by
  induction l with
  | nil => intro k; cases k <;> simp [type_list_compare, list_compare]
  | cons x l ih =>
    intro k
    cases k with
    | nil => simp [type_list_compare, list_compare]
    | cons y k =>
      simp only [type_list_compare, list_compare, h x (.head _), ih (fun z hz => h z (.tail _ hz))]
      cases holSyntax.type_cmp x y <;> rfl

theorem tyCmp (t : holSyntax.type) : ∀ u, type_compare t u = holSyntax.type_cmp t u := by
  induction t using holSyntax.TYPE_SUBST.induct with
  | case1 x => intro u; rw [holSyntaxExtra.type_cmp_thm]; cases u <;> simp [type_compare]
  | case2 c l ih =>
    intro u
    rw [holSyntaxExtra.type_cmp_thm]
    cases u with
    | Tyvar n => simp [type_compare]
    | Tyapp n k =>
      simp only [type_compare, pair_compare, listCmp l ih k]
      cases mlstring.compare c n <;> rfl

theorem c_type_cmp : Arrow TYPE_TYPE (Arrow TYPE_TYPE ORDERING_TYPE) holSyntax.type_cmp type_cmp_v ∧
    Arrow (LIST_TYPE TYPE_TYPE) (Arrow (LIST_TYPE TYPE_TYPE) ORDERING_TYPE) type_list_compare type_list_compare_v := by
  unfold type_cmp_v type_list_compare_v
  refine recMut (fun t => sizeOf t) (fun t => sizeOf t) rfl rfl rfl ?_ ?_
  · hkRun []
    all_goals first | (simp; omega) | simp_all [← tyCmp, type_compare]
  · hkRun []
    all_goals first | (simp; omega) | simp_all [← tyCmp, type_list_compare]
theorem c_type_cmp_v : Arrow TYPE_TYPE (Arrow TYPE_TYPE ORDERING_TYPE) holSyntax.type_cmp type_cmp_v := c_type_cmp.1

theorem tmCmp : holSyntax.term_cmp = term_compare := by
  funext t u
  induction t generalizing u <;> cases u <;> rw [holSyntaxExtra.term_cmp_thm,term_compare] <;>
    simp_all [comparePairs] <;> split <;> rfl

theorem c_term_cmp_v : Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE) holSyntax.term_cmp term_cmp_v := by
  unfold term_cmp_v
  rw [tmCmp]
  refine recA2 (fun t _ => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp_all [term_compare]

theorem c_codomain_v : Arrow TYPE_TYPE TYPE_TYPE holSyntax.codomain codomain_v := by
  hkRun []
  all_goals simp [holSyntax.codomain]

theorem c_typeof_v : Arrow TERM_TYPE TYPE_TYPE holSyntax.typeof typeof_v := by
  unfold typeof_v
  refine recA1 (fun t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp [holSyntax.typeof]

theorem c_ordav_v : Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE))
    holSyntax.ordav ordav_v := by
  unfold ordav_v
  refine recA3 (fun xs _ _ => xs.length) rfl rfl ?_
  hkRun []
  all_goals simp_all [holSyntax.ordav]

theorem c_orda_v : Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE))
    holSyntax.orda orda_v := by
  unfold orda_v
  refine recA3 (fun _ t _ => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first
    | hkSize
    | (conv => rhs; rw [holSyntax.orda.eq_def]
       simp_all)

theorem c_term_remove_v : Arrow TERM_TYPE (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE)) holSyntax.term_remove term_remove_v := by
  unfold term_remove_v
  refine recA2 (fun _ l => l.length) rfl rfl ?_
  hkRun []
  all_goals simp_all [holSyntax.term_remove]

theorem c_term_union_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE))
    holSyntax.term_union term_union_v := by
  unfold term_union_v
  refine recA2 (fun l k => l.length + k.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; omega) | simp_all [holSyntax.term_union]

theorem c_list_to_hypset_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE))
    holKernel.list_to_hypset list_to_hypset_v := by
  unfold list_to_hypset_v
  refine recA2 (fun l _ => l.length) rfl rfl ?_
  hkRun []
  all_goals simp_all [holKernel.list_to_hypset]

theorem c_string_lt_v : Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) BOOL) HOL.string_lt string_lt_v := by
  unfold string_lt_v
  refine recA2 (fun l _ => l.length) rfl rfl ?_
  hkRun []
  all_goals simp_all [string_lt, char_lt]

theorem c_string_le_v : Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) BOOL) HOL.string_le string_le_v := by
  hkRun [] <;> rfl

/-! substitution -/

theorem variantVar {l : List holSyntax.term} {n : mlstring} {t : holSyntax.type}
    (h : EXISTS (holSyntaxExtra.vfree_in (.Var n t)) l) :
    _root_.Aux.var_len_list l + 1 - _root_.Aux.var_name_len (.Var (strcat n (mlit "'")) t) <
      _root_.Aux.var_len_list l + 1 - _root_.Aux.var_name_len (.Var n t) := by
  have h1 := _root_.Aux.EXISTS_vfree_in_var_len _ h
  simp only [_root_.Aux.var_name_len, strlen_strcat, _root_.Aux.strlen_mlit_prime] at h1 ⊢
  omega

theorem c_variant_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE TERM_TYPE) holSyntaxExtra.variant variant_v := by
  unfold variant_v
  refine recA2 (fun l t => _root_.Aux.var_len_list l + 1 - _root_.Aux.var_name_len t) rfl rfl ?_
  hkRun []
  all_goals first
    | exact variantVar (by assumption)
    | (conv => rhs; rw [holSyntaxExtra.variant]
       simp_all; done)
theorem c_call_variant_v : Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE TERM_TYPE) holSyntaxExtra.variant call_variant_v := by
  hkRun []

theorem c_vsubst_aux_v : Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE TERM_TYPE)
    holKernel.vsubst_aux vsubst_aux_v := by
  unfold vsubst_aux_v
  refine recA2 (fun _ t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | simp_all [holKernel.vsubst_aux]

theorem c_mk_fun_ty_v : Arrow TYPE_TYPE (Arrow TYPE_TYPE TYPE_TYPE) holKernel.mk_fun_ty mk_fun_ty_v := by
  hkRun [] <;> rfl
theorem c_mk_var_v : Arrow (PAIR_TYPE STRING_TYPE TYPE_TYPE) TERM_TYPE holKernel.mk_var mk_var_v := by
  hkRun [] <;> rfl
theorem c_bool_ty_v : TYPE_TYPE holKernel.bool_ty bool_ty_v := rfl
theorem c_aty_v : TYPE_TYPE holKernel.aty aty_v := rfl
end Pure

/-! monadic functions -/

section Mon
open ml_monadBase (st_ex_return st_ex_bind otherwise can M_success M_failure)
variable {α β γ δ : Type}

theorem mPure (x : α) (s : holKernel.hol_refs) :
    @pure holKernel.M holKernel.instMonadM.toPure α x s = (M_success x, s) := rfl
theorem mBind (x : holKernel.M α) (f : α → holKernel.M β) (s : holKernel.hol_refs) :
    @bind holKernel.M holKernel.instMonadM.toBind α β x f s =
      match x s with
      | (M_success y, s') => f y s'
      | (M_failure e, s') => (M_failure e, s') := by
  change st_ex_bind x f s = _
  unfold st_ex_bind
  rcases x s with ⟨_ | _, _⟩ <;> rfl

/-- known values of references -/
local macro "hkKnown" : tactic => `(tactic|
  repeat first
    | (rename (M_success _, _) = (_, _) => hk; cases hk)
    | (rename (M_failure _, _) = (_, _) => hk; cases hk))

/-- the equations about runs of monadic programs -/
local macro "hkEqs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try simp only [mBind, mPure, st_ex_return, st_ex_bind, otherwise, can, ml_monadBase.st_ex_ignore_bind,
      holKernel.raise_Failure, holKernel.failwith,
      holKernel.raise_Clash, holKernel.get_the_type_constants, holKernel.get_the_term_constants,
      holKernel.get_the_axioms, holKernel.get_the_context, holKernel.set_the_type_constants,
      holKernel.set_the_term_constants, holKernel.set_the_axioms, holKernel.set_the_context] at *)
    hkKnown
    (try simp_all [mBind, mPure, st_ex_return, st_ex_bind, otherwise, can, ml_monadBase.st_ex_ignore_bind,
      holKernel.raise_Failure,
      holKernel.raise_Clash, holKernel.get_the_type_constants, holKernel.get_the_term_constants,
      holKernel.get_the_axioms, holKernel.get_the_context, holKernel.set_the_type_constants,
      holKernel.set_the_term_constants, holKernel.set_the_axioms, holKernel.set_the_context, $ls,*])
    done))

variable {φ : Type} (p : ffi_proj φ)

theorem c_assoc_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    ArrowP False (HOL_STORE, p) (PURE a) (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE a b))) (MONAD b HOL_EXN_TYPE))
      holKernel.assoc assoc_v := by
  unfold assoc_v
  refine mrec2 (fun _ l => l.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; done) | hkEqs [holKernel.assoc]

theorem c_get_type_arity_v : ArrowP False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD NUM HOL_EXN_TYPE)
    holKernel.get_type_arity get_type_arity_v := by
  hkRun []
  all_goals hkEqs [holKernel.get_type_arity]

theorem c_get_const_type_v : ArrowP False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE)
    holKernel.get_const_type get_const_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.get_const_type]

theorem c_dest_type_v : ArrowP False (HOL_STORE, p) (PURE TYPE_TYPE) (MONAD (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE)) HOL_EXN_TYPE)
    holKernel.dest_type dest_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.dest_type]

theorem c_dest_var_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE STRING_TYPE TYPE_TYPE) HOL_EXN_TYPE)
    holKernel.dest_var dest_var_v := by
  hkRun []
  all_goals hkEqs [holKernel.dest_var]

theorem c_dest_comb_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)
    holKernel.dest_comb dest_comb_v := by
  hkRun []
  all_goals hkEqs [holKernel.dest_comb]

theorem c_dest_eq_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)
    holKernel.dest_eq dest_eq_v := by
  hkRun []
  all_goals hkEqs [holKernel.dest_eq]

theorem c_mk_abs_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
    holKernel.mk_abs mk_abs_v := by
  hkRun []
  all_goals hkEqs [holKernel.mk_abs, holKernel.is_var]

theorem c_type_of_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) holKernel.type_of type_of_v := by
  unfold type_of_v
  refine mrec1 (fun t => sizeOf t) rfl rfl ?_
  hkRun []
  all_goals first | hkSize | hkEqs [holKernel.type_of]
theorem c_call_type_of_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) holKernel.type_of call_type_of_v := by
  hkRun []

theorem c_add_def_v : ArrowP False (HOL_STORE, p) (PURE UPDATE_TYPE) (MONAD UNIT_TYPE HOL_EXN_TYPE) holKernel.add_def add_def_v := by
  hkRun []
  all_goals hkEqs [holKernel.add_def]

theorem c_check_for_dups_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE STRING_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE STRING_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE))
      check_for_dups check_for_dups_v := by
  unfold check_for_dups_v
  refine mrec2 (fun l _ => l.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; done) | hkEqs [check_for_dups]

theorem c_try_v (a : α → v → Prop) (b : β → v → Prop) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE b) (MONAD a HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE b)
        (ArrowM False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD a HOL_EXN_TYPE)))
      holKernel.try try_v := by
  hkRun []
  all_goals hkEqs [holKernel.try]

theorem c_can_v (c : γ → v → Prop) (d : δ → v → Prop) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD d HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD BOOL HOL_EXN_TYPE))
      ml_monadBase.can can_v := by
  hkRun []
  all_goals hkEqs []

theorem c_map_1_v (b : β → v → Prop) (d : δ → v → Prop) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE d) (MONAD b HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE d)) (MONAD (LIST_TYPE b) HOL_EXN_TYPE))
      holKernel.map map_1_v := by
  unfold map_1_v
  refine mrec2 (fun _ l => l.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; done) | hkEqs [holKernel.map]

theorem c_forall_v (c : γ → v → Prop) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD BOOL HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE c)) (MONAD BOOL HOL_EXN_TYPE))
      holKernel.forall forall_v := by
  unfold forall_v
  refine mrec2 (fun _ l => l.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; done) | hkEqs [holKernel.forall]

theorem c_image_v :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE TERM_TYPE)) (MONAD (LIST_TYPE TERM_TYPE) HOL_EXN_TYPE))
      holKernel.image image_v := by
  unfold image_v
  refine mrec2 (fun _ l => l.length) rfl rfl ?_
  hkRun []
  all_goals first | (simp; done) | hkEqs [holKernel.image]

theorem substSize (n : mlstring) (t : holSyntax.type) (y u : holSyntax.term) :
    holKernel.my_term_size (holKernel.vsubst_aux [(.Var n t,y)] u) = holKernel.my_term_size u :=
  holKernel.Aux.subst_size _ _ (by simp [holKernel.my_term_size])

theorem ifVar (n : mlstring) (t u : holSyntax.type) :
    (if u = t then holSyntax.Var n t else holSyntax.Var n u) = holSyntax.Var n u := by
  split
  · rename_i h; rw [h]
  · rfl

theorem c_inst_aux_v :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
        (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)))
      holKernel.inst_aux inst_aux_v := by
  unfold inst_aux_v
  refine mrec3 (fun _ _ t => holKernel.my_term_size t) rfl rfl ?_
  hkRun []
  all_goals try simp only [ifVar] at *
  all_goals first
    | (simp only [holKernel.my_term_size, substSize]; omega)
    | hkEqs [holKernel.inst_aux, holKernel.handle_Clash]

theorem c_mk_type_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE))) (MONAD TYPE_TYPE HOL_EXN_TYPE)
    holKernel.mk_type mk_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.mk_type]

theorem c_mk_const_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE))))
    (MONAD TERM_TYPE HOL_EXN_TYPE) holKernel.mk_const mk_const_v := by
  hkRun []
  all_goals hkEqs [holKernel.mk_const]

theorem c_mk_comb_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
    holKernel.mk_comb mk_comb_v := by
  hkRun []
  all_goals hkEqs [holKernel.mk_comb]

theorem c_eq_mp_v : ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.EQ_MP eq_mp_v := by
  hkRun []
  all_goals hkEqs [holKernel.EQ_MP]

theorem c_assume_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.ASSUME assume_v := by
  hkRun []
  all_goals hkEqs [holKernel.ASSUME]

theorem c_new_axiom_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.new_axiom new_axiom_v := by
  hkRun []
  all_goals hkEqs [holKernel.new_axiom, holKernel.add_def]

theorem c_safe_mk_eq_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
    (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)) holKernel.safe_mk_eq safe_mk_eq_v := by
  hkRun []
  all_goals hkEqs [holKernel.safe_mk_eq, holKernel.bool_ty]

theorem c_inst_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
    (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)) holKernel.inst inst_v := by
  hkRun []
  all_goals hkEqs [holKernel.inst]

theorem c_deduct_antisym_rule_v : ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.DEDUCT_ANTISYM_RULE deduct_antisym_rule_v := by
  hkRun []
  all_goals hkEqs [holKernel.DEDUCT_ANTISYM_RULE]

theorem c_beta_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.BETA beta_v := by
  hkRun []
  all_goals hkEqs [holKernel.BETA]

theorem c_add_type_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
    holKernel.add_type add_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.add_type]

theorem c_new_type_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
    holKernel.new_type new_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.new_type, holKernel.add_def]

attribute [local instance] holKernel.instMonadM in
/-- the test in `vsubst` -/
def substOk : holSyntax.term × holSyntax.term → holKernel.M Prop := fun (a,x) => (do
    let u ← holKernel.type_of a
    let v ← holKernel.dest_var x
    return u = v.2)

theorem vsubstEq (i : List (holSyntax.term × holSyntax.term)) (t : holSyntax.term) (s : holKernel.hol_refs) :
    holKernel.vsubst i t s = if i = [] then (M_success t, s) else
      match holKernel.forall substOk i s with
      | (M_success ok, s') => if ok then (M_success (holKernel.vsubst_aux i t), s')
          else (M_failure (.Failure (mlit "vsubst: Bad substitution list")), s')
      | (M_failure e, s') => (M_failure e, s') := by
  unfold holKernel.vsubst
  split
  · rfl
  · rw [mBind, mPure]
    dsimp only
    rw [mBind]
    unfold substOk
    dsimp only
    generalize holKernel.forall _ i s = r
    rcases r with ⟨ok | _, _⟩
    · dsimp only
      split <;> rfl
    · rfl

theorem c_vsubst_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
    (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)) holKernel.vsubst vsubst_v := by
  hkRun [use substOk]
  all_goals hkEqs [substOk, vsubstEq]

theorem transNo {h k : List holSyntax.term} {c b r : holSyntax.term} {n : mlstring} {t : holSyntax.type}
    (hn : ¬ n = mlit "=") : holKernel.TRANS (.Sequent h c) (.Sequent k (.Comb (.Comb (.Const n t) b) r)) =
      holKernel.raise_Failure (mlit "TRANS") := by
  rcases c with _ | _ | ⟨l,m⟩ | _ <;> try rfl
  rcases l with _ | _ | ⟨l,_⟩ | _ <;> try rfl
  rcases l with _ | _ | _ | _ <;> try rfl
  simp [holKernel.TRANS, hn]

theorem c_trans_v : ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.TRANS trans_v := by
  hkRun []
  all_goals first
    | hkEqs [holKernel.TRANS]
    | hkEqs [transNo]

theorem c_inst_type_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.INST_TYPE inst_type_v := by
  hkRun []
  all_goals hkEqs [holKernel.INST_TYPE]

theorem c_inst_1_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.INST inst_1_v := by
  hkRun []
  all_goals hkEqs [holKernel.INST]

theorem dupsEq (xs ys : List mlstring) :
    check_for_dups xs ys = (match holKernel.first_dup xs ys with
      | some n => holKernel.raise_Failure (strcat (strcat (mlit "add_constants: ") n)
          (mlit " appears twice or has already been declared"))
      | none => st_ex_return ()) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ ys <;> simp [check_for_dups,holKernel.first_dup,MEMBER,MEM,h,ih]

theorem addConst (ls : List (mlstring × holSyntax.type)) (s : holKernel.hol_refs) :
    holKernel.add_constants ls s =
      match check_for_dups (ls.map Prod.fst) (s.the_term_constants.map Prod.fst) s with
      | (M_success _, s') => (M_success (), {s' with the_term_constants := ls ++ s.the_term_constants})
      | (M_failure e, s') => (M_failure e, s') := by
  rw [holKernel.add_constants, mBind, dupsEq]
  simp only [holKernel.get_the_term_constants]
  cases holKernel.first_dup (ls.map Prod.fst) (s.the_term_constants.map Prod.fst) <;> rfl

theorem c_add_constants_v : ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)))
    (MONAD UNIT_TYPE HOL_EXN_TYPE) holKernel.add_constants add_constants_v := by
  hkRun []
  all_goals hkEqs [addConst]

theorem c_new_constant_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
    holKernel.new_constant new_constant_v := by
  hkRun []
  all_goals hkEqs [holKernel.new_constant, holKernel.add_def]

theorem absValue {env : sem_env v} {n : mlstring} {i : Int} (h : ml_translator.Eval env (ast.Ident (Short n)) (INT i)) :
    ml_translator.Eval env (Let (some (mlit "k")) (ast.Ident (Short n))
      (If (App (Test (Compare ast.Lt) IntT) [ast.Ident (Short (mlit "k")), Lit (IntLit 0)])
        (App (Arith ast.Sub IntT) [Lit (IntLit 0), ast.Ident (Short (mlit "k"))]) (ast.Ident (Short (mlit "k"))))) (NUM i.natAbs) := by
  refine _root_.Aux.M7PartE.letE h fun u hu => ?_
  have h1 : ml_translator.Eval (write (mlit "k") u env) (ast.Ident (Short (mlit "k"))) (INT i) := by
    rcases env with ⟨⟨_,_⟩,_⟩
    exact _root_.Aux.M7PartE.varE rfl hu
  have h0 : ml_translator.Eval (write (mlit "k") u env) (Lit (IntLit 0)) (INT 0) := _root_.Aux.M7PartE.intE 0
  refine _root_.Aux.M7PartE.ifE (_root_.Aux.M7PartE.intLt h1 h0) (fun hi => ?_) (fun hi => ?_)
  · have h2 := _root_.Aux.M7PartE.intSub h0 h1
    rwa [show (0 : Int) - i = (i.natAbs : Int) by omega] at h2
  · rwa [show i = (i.natAbs : Int) by omega] at h1

theorem absPair {env : sem_env v} {n : mlstring} {i : Int} {x : mlstring} {a : exp}
    (ha : ml_translator.Eval env a (STRING_TYPE x)) (h : ml_translator.Eval env (ast.Ident (Short n)) (INT i)) :
    ml_translator.Eval env (Con none [a, Let (some (mlit "k")) (ast.Ident (Short n))
      (If (App (Test (Compare ast.Lt) IntT) [ast.Ident (Short (mlit "k")), Lit (IntLit 0)])
        (App (Arith ast.Sub IntT) [Lit (IntLit 0), ast.Ident (Short (mlit "k"))]) (ast.Ident (Short (mlit "k"))))])
      (PAIR_TYPE STRING_TYPE NUM (x,i.natAbs)) :=
  _root_.Aux.M7PartE.pairE ha (absValue h)

theorem c_call_new_type_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE INT)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
    call_new_type call_new_type_v := by
  hkRun [absPair]
  all_goals first
    | hkEqs [call_new_type]
    | (rw [call_new_type, if_neg (by assumption)]; rfl)

theorem absC {n : mlstring} {t : holSyntax.type} {h : holKernel.thm} :
    holKernel.ABS (.Const n t) h = holKernel.raise_Failure (mlit "ABS: not an equation") := rfl
theorem absCo {x y : holSyntax.term} {h : holKernel.thm} :
    holKernel.ABS (.Comb x y) h = holKernel.raise_Failure (mlit "ABS: not an equation") := rfl
theorem absA {x y : holSyntax.term} {h : holKernel.thm} :
    holKernel.ABS (.Abs x y) h = holKernel.raise_Failure (mlit "ABS: not an equation") := rfl
theorem absNo {w : holSyntax.term} {h : List holSyntax.term} {n : mlstring} {t : holSyntax.type} {l r : holSyntax.term}
    (hn : ¬ n = mlit "=") : holKernel.ABS w (.Sequent h (.Comb (.Comb (.Const n t) l) r)) =
      holKernel.raise_Failure (mlit "ABS: not an equation") := by
  cases w <;> simp [holKernel.ABS, hn]

theorem c_abs_1_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
    (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.ABS abs_1_v := by
  hkRun []
  all_goals first
    | hkEqs [holKernel.ABS]
    | hkEqs [absC, absCo, absA, absNo]

theorem c_mk_comb_1_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE THM_TYPE THM_TYPE)) (MONAD THM_TYPE HOL_EXN_TYPE)
    holKernel.MK_COMB mk_comb_1_v := by
  hkRun []
  all_goals first
    | hkEqs [holKernel.MK_COMB]
    | (simp only [holKernel.MK_COMB]; split <;> hkEqs [])

attribute [local instance] holKernel.instMonadM in
/-- the program of `mk_eq` -/
def eqProg : holSyntax.term × holSyntax.term → holKernel.M holSyntax.term := fun (l,r) => (do
    let ty ← holKernel.type_of l
    let e ← holKernel.mk_const (mlit "=",[])
    let e' ← holKernel.inst [(ty,holKernel.aty)] e
    let a ← holKernel.mk_comb (e',l)
    holKernel.mk_comb (a,r))

theorem c_mk_eq_v : ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
    holKernel.mk_eq mk_eq_v := by
  have h : holKernel.mk_eq = fun q => holKernel.try eqProg q (mlit "mk_eq") := rfl
  rw [h]
  hkRun [use eqProg]
  all_goals hkEqs [eqProg]

attribute [local instance] holKernel.instMonadM in
/-- the function that `new_specification` maps over the equations -/
def specFun : holSyntax.term → holKernel.M ((mlstring × holSyntax.type) × holSyntax.term) := fun e => (do
    let (l,r) ← holKernel.dest_eq e
    let (s,t) ← holKernel.dest_var l
    if ¬ holKernel.freesin [] r then
      holKernel.failwith (strcat (strcat (mlit "new_specification: witness for ") s) (mlit " not closed"))
    else if ¬ holKernel.subset (holKernel.type_vars_in_term r) (holKernel.tyvars t) then
      holKernel.failwith (strcat (strcat (mlit "new_specification: type variables for ") s)
        (mlit " not contained in the type"))
    else return ((s,t),r))

attribute [local instance] holKernel.instMonadM in
theorem specEq (eqs : List holSyntax.term) (q : holSyntax.term) :
    holKernel.new_specification (.Sequent eqs q) = (do
      let es ← holKernel.map specFun eqs
      let vs := es.map Prod.fst
      if ¬ holKernel.freesin (vs.map holKernel.mk_var) q then
        holKernel.failwith (mlit "new_specification: specification not closed by the definitions")
      else
        holKernel.add_constants vs
        holKernel.add_def (.ConstSpec (es.map fun ((s,_),r) => (s,r)) q)
        return .Sequent [] (holKernel.vsubst_aux (vs.map fun (s,t) => (.Const s t,.Var s t)) q)) := rfl

theorem mkVarFun : holKernel.mk_var = fun x => .Var x.1 x.2 := rfl

theorem c_new_specification_v : ArrowP False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)
    holKernel.new_specification new_specification_v := by
  hkRun [use specFun]
  all_goals hkEqs [specFun, specEq, mkVarFun, holKernel.add_def]

theorem c_new_basic_definition_v : ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)
    holKernel.new_basic_definition new_basic_definition_v := by
  hkRun []
  all_goals hkEqs [holKernel.new_basic_definition]

theorem c_new_basic_type_definition_v :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE THM_TYPE))))
      (MONAD (PAIR_TYPE THM_TYPE THM_TYPE) HOL_EXN_TYPE)
      holKernel.new_basic_type_definition new_basic_type_definition_v := by
  hkRun []
  all_goals hkEqs [holKernel.new_basic_type_definition, holKernel.add_def, Function.comp_def]
end Mon

end Aux.M24PartC
namespace ml_hol_kernel_funsProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep ml_monad_translator cfHeapsBase
open std_prelude (ORDERING_TYPE)
open Aux.M24PartC Aux.M6PartC evaluate
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

attribute [local simp] Aux.M24PartC.noLeftCons Aux.M24PartC.noRightCons Aux.M24PartC.comparePairs

/- HOL4: init_axioms = case [Sequent [] (Var «» (Tyvar «»))] of
                | [] => []
                | (_ :: xs) => xs -/
theorem init_axioms_alt :
    init_axioms = (match [holKernel.Sequent [] (holSyntax.Var (mlit "") (holSyntax.Tyvar (mlit "")))] with
      | [] => []
      | _ :: xs => xs) := by
  rfl

/- HOL4: ORACLE_ACCESSORS hol_refs_oracle (λoracle s. s with oracle := oracle)
    (HOL_STORE, p:'ffi ffi_proj) -/
theorem hol_refs_oracle_accessors {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ml_monad_oracle.ORACLE_ACCESSORS holKernel.hol_refs.oracle
      (fun oracle s => { s with oracle := oracle }) (HOL_STORE, p) := by
  exact fun _ _ => ⟨rfl,rfl⟩

/- HOL4: ⊢ ∀P0 P1.
    (∀t1 t2.
       (∀v v1 x1' a1 x2' a2.
          (t1,t2) = (v,v1) ∧ v = Tyapp x1' a1 ∧ v1 = Tyapp x2' a2 ∧ compare x1' x2' = Equal ⇒ P1 a1 a2) ⇒
       P0 t1 t2) ∧
    (∀ts1 ts2.
       (∀v v1 t1 ts1' t2' ts2'.
          (ts1,ts2) = (v,v1) ∧ v = t1::ts1' ∧ v1 = t2'::ts2' ∧ type_cmp t1 t2' = Equal ⇒ P1 ts1' ts2') ∧
       (∀v v1 t1 ts1' t2' ts2'. (ts1,ts2) = (v,v1) ∧ v = t1::ts1' ∧ v1 = t2'::ts2' ⇒ P0 t1 t2') ⇒
       P1 ts1 ts2) ⇒
    (∀v0 v1. P0 v0 v1) ∧ ∀v0 v1. P1 v0 v1 -/
theorem type_cmp_ind :
    ∀ (P0 : holSyntax.type → holSyntax.type → Prop)
      (P1 : List holSyntax.type → List holSyntax.type → Prop),
      (∀ t1 t2,
        (∀ v v1 x1' a1 x2' a2,
          (t1, t2) = (v, v1) ∧ v = holSyntax.Tyapp x1' a1 ∧ v1 = holSyntax.Tyapp x2' a2 ∧
          mlstring.compare x1' x2' = HOL.Equal → P1 a1 a2) → P0 t1 t2) ∧
      (∀ ts1 ts2,
        (∀ v v1 t1 ts1' t2' ts2',
          (ts1, ts2) = (v, v1) ∧ v = t1 :: ts1' ∧ v1 = t2' :: ts2' ∧
          holSyntax.type_cmp t1 t2' = HOL.Equal → P1 ts1' ts2') ∧
        (∀ v v1 t1 ts1' t2' ts2',
          (ts1, ts2) = (v, v1) ∧ v = t1 :: ts1' ∧ v1 = t2' :: ts2' → P0 t1 t2') →
        P1 ts1 ts2) →
      (∀ v0 v1, P0 v0 v1) ∧ ∀ v0 v1, P1 v0 v1 := by
  rintro P Q ⟨hp,hq⟩
  have lists (l k : List holSyntax.type)
      (h : ∀ x y, x ∈ l → y ∈ k → P x y) : Q l k := by
    induction l generalizing k with
    | nil => apply hq; simp
    | cons a l ih =>
      cases k with
      | nil => apply hq; simp
      | cons b k =>
        apply hq
        simp only [Prod.mk.injEq]
        constructor
        · rintro _ _ _ _ _ _ ⟨⟨rfl,rfl⟩,e,f,_⟩
          cases e
          cases f
          exact ih k (fun x y hx hy => h x y (.tail _ hx) (.tail _ hy))
        · rintro _ _ _ _ _ _ ⟨⟨rfl,rfl⟩,e,f⟩
          cases e
          cases f
          exact h _ _ (.head _) (.head _)
  have terms : ∀ x y, P x y := by
    apply holSyntaxExtra.type_cmp_ind
    intro x y ih
    apply hp
    rintro _ _ a l b k ⟨e,hx,hy,_⟩
    cases e
    exact lists l k (fun u v hu hv => ih a l b k u v ⟨hx,hy,hu,hv⟩)
  exact ⟨terms,fun l k => lists l k (fun x y _ _ => terms x y)⟩

/- HOL4: term_cmp = term_compare -/
theorem term_cmp_thm : holSyntax.term_cmp = term_compare := by
  funext t u
  induction t generalizing u <;> cases u <;> rw [holSyntaxExtra.term_cmp_thm,term_compare] <;>
    simp_all [HOL.pair_cmp] <;> split <;> rfl

/- HOL4: ⊢ ∀P. (∀t1 t2.
         (∀v v1 s1' t1' s2' t2'.
            (t1,t2) = (v,v1) ∧ v = Abs s1' t1' ∧ v1 = Abs s2' t2' ∧ term_cmp s1' s2' = Equal ⇒ P t1' t2') ∧
         (∀v v1 s1' t1' s2' t2'. (t1,t2) = (v,v1) ∧ v = Abs s1' t1' ∧ v1 = Abs s2' t2' ⇒ P s1' s2') ∧
         (∀v v1 s1 t1' s2 t2'.
            (t1,t2) = (v,v1) ∧ v = Comb s1 t1' ∧ v1 = Comb s2 t2' ∧ term_cmp s1 s2 = Equal ⇒ P t1' t2') ∧
         (∀v v1 s1 t1' s2 t2'. (t1,t2) = (v,v1) ∧ v = Comb s1 t1' ∧ v1 = Comb s2 t2' ⇒ P s1 s2) ⇒
         P t1 t2) ⇒
      ∀v v1. P v v1 -/
theorem term_cmp_ind :
    ∀ P : holSyntax.term → holSyntax.term → Prop,
      (∀ t1 t2,
        (∀ v v1 s1' t1' s2' t2',
          (t1, t2) = (v, v1) ∧ v = holSyntax.Abs s1' t1' ∧ v1 = holSyntax.Abs s2' t2' ∧
          holSyntax.term_cmp s1' s2' = HOL.Equal → P t1' t2') ∧
        (∀ v v1 s1' t1' s2' t2',
          (t1, t2) = (v, v1) ∧ v = holSyntax.Abs s1' t1' ∧ v1 = holSyntax.Abs s2' t2' → P s1' s2') ∧
        (∀ v v1 s1 t1' s2 t2',
          (t1, t2) = (v, v1) ∧ v = holSyntax.Comb s1 t1' ∧ v1 = holSyntax.Comb s2 t2' ∧
          holSyntax.term_cmp s1 s2 = HOL.Equal → P t1' t2') ∧
        (∀ v v1 s1 t1' s2 t2',
          (t1, t2) = (v, v1) ∧ v = holSyntax.Comb s1 t1' ∧ v1 = holSyntax.Comb s2 t2' → P s1 s2) →
        P t1 t2) →
      ∀ v v1, P v v1 := by
  intro P step
  apply holSyntaxExtra.term_cmp_ind
  rintro t u ⟨h1,h2,h3,h4⟩
  apply step
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨e,h,k,_⟩; cases e; exact h4 _ _ _ _ ⟨h,k⟩
  · rintro _ _ _ _ _ _ ⟨e,h,k⟩; cases e; exact h3 _ _ _ _ ⟨h,k⟩
  · rintro _ _ _ _ _ _ ⟨e,h,k,_⟩; cases e; exact h2 _ _ _ _ ⟨h,k⟩
  · rintro _ _ _ _ _ _ ⟨e,h,k⟩; cases e; exact h1 _ _ _ _ ⟨h,k⟩

/- HOL4: add_constants ls =
       st_ex_bind get_the_term_constants (λcs.
       st_ex_bind (check_for_dups (MAP FST ls) (MAP FST cs)) (λ_.
         (set_the_term_constants (ls ++ cs)))) -/
theorem add_constants_alt (ls : List (mlstring × holSyntax.type)) :
    holKernel.add_constants ls =
      ml_monadBase.st_ex_bind holKernel.get_the_term_constants (fun cs =>
        ml_monadBase.st_ex_bind (check_for_dups (MAP Prod.fst ls) (MAP Prod.fst cs)) (fun _ =>
          holKernel.set_the_term_constants (ls ++ cs))) := by
  have aux (xs ys : List mlstring) :
      check_for_dups xs ys = (match holKernel.first_dup xs ys with
        | some n => holKernel.raise_Failure (strcat (strcat (mlit "add_constants: ") n)
            (mlit " appears twice or has already been declared"))
        | none => ml_monadBase.st_ex_return ()) := by
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x ∈ ys <;> simp [check_for_dups,holKernel.first_dup,MEMBER,MEM,h,ih]
  unfold holKernel.add_constants
  change ml_monadBase.st_ex_bind _ _ = _
  congr 1
  funext cs
  rw [aux]
  unfold MAP
  cases holKernel.first_dup (ls.map Prod.fst) (cs.map Prod.fst) <;> rfl

/- HOL4: ⊢ abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_106
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v40»
    (Fun «v41»
       (Mat (Var (Short «v41»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v39»; «v38»]),
            Let NONE (Assert (Var (Short «v40»)) (ConsA (Short «Const»)))
              (Mat (Con NONE [Var (Short «v40»); Var (Short «v38»)])
                 [(Pcon NONE
                     [Pcon (SOME (Short «Var»)) [Pvar «v27»; Pvar «v25»];
                      Pcon (SOME (Short «Comb»))
                        [Pcon (SOME (Short «Comb»))
                           [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v23»]; Pvar «v21»]; Pvar «v20»]],
                   If
                     (App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «exists»));
                            App Opapp [Var (Short «vfree_in_aux»); Var (Short «v40»)]]; Var (Short «v39»)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: variable is free in assumptions»)]))
                     (Let (SOME «v19»)
                        (App Opapp
                           [App Opapp
                              [Var (Short «safe_mk_eq»);
                               Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v21»)]];
                            Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v20»)]])
                        (Con (SOME (Short «Sequent»)) [Var (Short «v39»); Var (Short «v19»)])));
                  (Pcon NONE [Pvar «v36»; Pvar «v35»],
                   Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: not an equation»)]))]))])) -/
theorem abs_v_def :
    abs_v =
      Closure
          (merge_env ml_hol_kernel_funsProg_env_106
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env)))))))))))))))))))))))) (mlit "v40")
          (Fun (mlit "v41")
             (Mat (ast.Ident («namespace».Short (mlit "v41")))
                [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v39"), (mlit "v38")]),
                  Let none (Assert (ast.Ident («namespace».Short (mlit "v40"))) (ConsA («namespace».Short (mlit "Const"))))
                    (Mat (Con none [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v38"))])
                       [(Pcon none
                           [Pcon (some («namespace».Short (mlit "Var"))) [Pvar (mlit "v27"), Pvar (mlit "v25")],
                            Pcon (some («namespace».Short (mlit "Comb")))
                              [Pcon (some («namespace».Short (mlit "Comb")))
                                 [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v23")], Pvar (mlit "v21")], Pvar (mlit "v20")]],
                         If
                           (App Opapp
                              [App Opapp
                                 [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "exists"))),
                                  App Opapp [ast.Ident («namespace».Short (mlit "vfree_in_aux")), ast.Ident («namespace».Short (mlit "v40"))]], ast.Ident («namespace».Short (mlit "v39"))])
                           (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ABS: variable is free in assumptions"))]))
                           (Let (some (mlit "v19"))
                              (App Opapp
                                 [App Opapp
                                    [ast.Ident («namespace».Short (mlit "safe_mk_eq")),
                                     Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v21"))]],
                                  Con (some («namespace».Short (mlit "Abs"))) [ast.Ident («namespace».Short (mlit "v40")), ast.Ident («namespace».Short (mlit "v20"))]])
                              (Con (some («namespace».Short (mlit "Sequent"))) [ast.Ident («namespace».Short (mlit "v39")), ast.Ident («namespace».Short (mlit "v19"))]))),
                        (Pcon none [Pvar (mlit "v36"), Pvar (mlit "v35")],
                         Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ABS: not an equation"))]))]))])) := by
  rfl

/- HOL4: ⊢ ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) ABS
    abs_v -/
theorem abs_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.ABS abs_v := c_abs_1_v p

/- HOL4: axioms u = one_CASE u get_the_axioms -/
theorem axioms_eq {ε : Type} [Nonempty ε] (u : Unit) :
    holKernel.axioms (ε := ε) u = one_CASE u holKernel.get_the_axioms := by
  cases u; rfl

/- HOL4: types u = one_CASE u get_the_type_constants -/
theorem types_eq {ε : Type} [Nonempty ε] (u : Unit) :
    holKernel.types (ε := ε) u = one_CASE u holKernel.get_the_type_constants := by
  cases u; rfl

/- HOL4: constants u = one_CASE u get_the_term_constants -/
theorem constants_eq {ε : Type} [Nonempty ε] (u : Unit) :
    holKernel.constants (ε := ε) u = one_CASE u holKernel.get_the_term_constants := by
  cases u; rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
  (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)) vsubst vsubst_v -/
theorem vsubst_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
      holKernel.vsubst vsubst_v := c_vsubst_v p

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE) --> TERM_TYPE --> TERM_TYPE) vsubst_aux vsubst_aux_v -/
theorem vsubst_aux_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE TERM_TYPE)
      holKernel.vsubst_aux vsubst_aux_v := c_vsubst_aux_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> TERM_TYPE --> BOOL) vfree_in vfree_in_v -/
theorem vfree_in_v_thm :
    Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holSyntaxExtra.vfree_in vfree_in_v := c_vfree_in_v

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> TERM_TYPE --> TERM_TYPE) variant variant_v -/
theorem variant_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE TERM_TYPE) holSyntaxExtra.variant variant_v := c_variant_v

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) union union_1_v -/
theorem union_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.union union_1_v := by
  intro ha x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  unfold holSyntaxExtra.union
  refine Eval_Arrow (LIST_TYPE a) _ (holSyntaxExtra.itlist holSyntaxExtra.insert x) _ _ _ y ?_ (lookupEval hz rfl)
  refine Eval_Arrow (LIST_TYPE a) _ (holSyntaxExtra.itlist holSyntaxExtra.insert) _ _ _ x ?_ (lookupEval hu rfl)
  exact Eval_Arrow (Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a))) _ holSyntaxExtra.itlist _ _ _ holSyntaxExtra.insert
    (lookupEval (itlistArrow (LIST_TYPE a) a) rfl) (lookupEval (insertArrow a ha) rfl)

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> LIST_TYPE STRING_TYPE) tyvars tyvars_v -/
theorem tyvars_v_thm :
    Arrow TYPE_TYPE (LIST_TYPE STRING_TYPE) holKernel.tyvars tyvars_v := c_tyvars_v

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE UNIT_TYPE) (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE) types types_v -/
theorem types_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE UNIT_TYPE)
          (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE)
      holKernel.types types_v := by
  apply monadicClosure
  rintro ⟨⟩ w hw st
  change w = Conv none [] at hw
  subst w
  intro s hs
  simp only [unitMatch]
  exact readTypes _ False st p (by rw [lookup_eq]; rfl) s hs

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> TYPE_TYPE) typeof typeof_v -/
theorem typeof_v_thm :
    Arrow TERM_TYPE TYPE_TYPE holSyntax.typeof typeof_v := c_typeof_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> LIST_TYPE STRING_TYPE) type_vars_in_term type_vars_in_term_v -/
theorem type_vars_in_term_v_thm :
    Arrow TERM_TYPE (LIST_TYPE STRING_TYPE) holKernel.type_vars_in_term type_vars_in_term_v := c_type_vars_in_term_v

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE) --> TYPE_TYPE --> TYPE_TYPE) type_subst type_subst_v -/
theorem type_subst_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)) (Arrow TYPE_TYPE TYPE_TYPE)
      holKernel.type_subst type_subst_v := c_type_subst_v

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) type_of type_of_v -/
theorem type_of_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) holKernel.type_of type_of_v := c_type_of_v p

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TYPE_TYPE --> LIST_TYPE TYPE_TYPE --> ORDERING_TYPE) type_list_compare type_list_compare_v -/
theorem type_list_compare_v_thm :
    Arrow (LIST_TYPE TYPE_TYPE) (Arrow (LIST_TYPE TYPE_TYPE) ORDERING_TYPE)
      type_list_compare type_list_compare_v := c_type_cmp.2

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> TYPE_TYPE --> ORDERING_TYPE) type_cmp type_cmp_v -/
theorem type_cmp_v_thm :
    Arrow TYPE_TYPE (Arrow TYPE_TYPE ORDERING_TYPE) holSyntax.type_cmp type_cmp_v := c_type_cmp_v

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE b) (MONAD a HOL_EXN_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE b) (ArrowM F (HOL_STORE,p) (PURE STRING_TYPE) (MONAD a HOL_EXN_TYPE))) try try_v -/
theorem try_v_thm {α β φ : Type} [Nonempty α] [Nonempty β] [Nonempty φ]
    (a : α → v → Prop) (b : β → v → Prop) (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE b) (MONAD a HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE b)
        (ArrowM False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD a HOL_EXN_TYPE)))
      holKernel.try try_v := c_try_v p a b

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) TRANS
  trans_v -/
theorem trans_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.TRANS trans_v := c_trans_v p

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  ((a --> a --> BOOL) --> a --> a --> ORDERING_TYPE) TO_of_LinearOrder to_of_linearorder_v -/
theorem to_of_linearorder_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow a ORDERING_TYPE))
      HOL.TO_of_LinearOrder to_of_linearorder_v := by
  intro ha f u hu
  apply closureEval
  apply Eval_Fun
  intro w x hw
  apply Eval_Fun
  intro z y hz
  unfold TO_of_LinearOrder
  refine Aux.M5PartA.ifBool (p := x = y) ?_ ?_ ?_
  · exact Eval_Equality _ _ _ a x y ⟨lookupEval hw rfl,lookupEval hz rfl⟩ ha
  · intro h
    rw [if_pos h]
    exact orderingEval _ _ .EQUAL (by rw [lookup_eq]; rfl) rfl
  intro h
  rw [if_neg h]
  refine Aux.M5PartA.ifBool (p := f x y) ?_ ?_ ?_
  · refine Eval_Arrow a _ (f x) _ _ _ y ?_ (lookupEval hz rfl)
    exact Eval_Arrow a _ f _ _ _ x (lookupEval hu rfl) (lookupEval hw rfl)
  · intro h
    rw [if_pos h]
    exact orderingEval _ _ .LESS (by rw [lookup_eq]; rfl) rfl
  · intro h
    rw [if_neg h]
    exact orderingEval _ _ .GREATER (by rw [lookup_eq]; rfl) rfl

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE) term_union term_union_v -/
theorem term_union_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE))
      holSyntax.term_union term_union_v := c_term_union_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE) term_remove term_remove_v -/
theorem term_remove_v_thm :
    Arrow TERM_TYPE (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE)) holSyntax.term_remove term_remove_v := c_term_remove_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> TERM_TYPE --> ORDERING_TYPE) term_cmp term_cmp_v -/
theorem term_cmp_v_thm :
    Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE) holSyntax.term_cmp term_cmp_v := c_term_cmp_v

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) subtract subtract_v -/
theorem subtract_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.subtract subtract_v := by
  intro ha x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  unfold holSyntaxExtra.subtract
  refine Eval_Arrow (LIST_TYPE a) _ (FILTER (fun t => ¬ MEM t y)) _ _ _ x ?_ (lookupEval hu rfl)
  refine Eval_Arrow (Arrow a BOOL) _ FILTER _ _ _ (fun t => ¬ MEM t y) ?_ ?_
  · exact Eval_Var_Long _ _ (ListProg.filter_1_v_thm a) _ _ _ (by rw [lookup_eq]; rfl)
  apply Eval_Fun
  intro w t hw
  apply Eval_Bool_Not
  refine Eval_Arrow (LIST_TYPE a) _ (MEMBER t) _ _ _ y ?_ (lookupEval hz rfl)
  refine Eval_Arrow a _ MEMBER _ _ _ t ?_ (lookupEval hw rfl)
  exact Eval_Var_Long _ _ (memberArrow a ha) _ _ _ (by rw [lookup_eq]; rfl)

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  (LIST_TYPE a --> LIST_TYPE a --> BOOL) subset subset_v -/
theorem subset_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) BOOL) holKernel.subset subset_v := by
  intro ha x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  unfold holKernel.subset
  refine Eval_Arrow (LIST_TYPE a) _ (EVERY (fun t => MEM t y)) _ _ _ x ?_ (lookupEval hu rfl)
  refine Eval_Arrow (Arrow a BOOL) _ EVERY _ _ _ (fun t => MEM t y) ?_ ?_
  · exact Eval_Var_Long _ _ (ListProg.every_v_thm a) _ _ _ (by rw [lookup_eq]; rfl)
  apply Eval_Fun
  intro w t hw
  refine Eval_Arrow (LIST_TYPE a) _ (MEMBER t) _ _ _ y ?_ (lookupEval hz rfl)
  refine Eval_Arrow a _ MEMBER _ _ _ t ?_ (lookupEval hw rfl)
  exact Eval_Var_Long _ _ (memberArrow a ha) _ _ _ (by rw [lookup_eq]; rfl)

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE CHAR --> LIST_TYPE CHAR --> BOOL) string_lt string_lt_v -/
theorem string_lt_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) BOOL) HOL.string_lt string_lt_v := by
  intro xs
  induction xs with
  | nil =>
    intro u hu
    change u = _ at hu
    subst u
    apply recEval
    apply Eval_Fun
    intro w ys hw
    cases ys with
    | nil =>
      change w = _ at hw
      subst w
      refine matchNil43 ?_ ?_ ?_ <;> try rfl
      refine fromEval (w := BOOL_v _) rfl ?_
      intro s
      rw [evalCmp]
      simp [HOL.string_lt,semanticPrimitives.int_cmp]
    | cons y ys =>
      obtain ⟨v,t,rfl,hv,ht⟩ := hw
      refine matchCons43 (x := v) (y := t) ?_ ?_ ?_ <;> try rfl
      refine matchNil ?_ ?_ ?_ <;> try rfl
      refine fromEval (w := BOOL_v _) rfl ?_
      intro s
      rw [evalCmp]
      simp [HOL.string_lt,semanticPrimitives.int_cmp]
  | cons x xs ih =>
    rintro _ ⟨u,l,rfl,hu,hl⟩
    apply recEval
    apply Eval_Fun
    intro w ys hw
    cases ys with
    | nil =>
      change w = _ at hw
      subst w
      refine matchNil43 ?_ ?_ ?_ <;> try rfl
      refine fromEval (w := BOOL_v _) rfl ?_
      intro s
      rw [evalCmp]
      simp [HOL.string_lt,semanticPrimitives.int_cmp]
    | cons y ys =>
      obtain ⟨v,t,rfl,hv,ht⟩ := hw
      refine matchCons43 (x := v) (y := t) ?_ ?_ ?_ <;> try rfl
      refine matchCons (x := u) (y := l) ?_ ?_ ?_ <;> try rfl
      rw [HOL.string_lt]
      refine Eval_Or _ _ _ True True _ _ ⟨fun _ => ?_,fun _ => ?_⟩ ⟨trivial,fun _ => trivial⟩
      · exact Eval_char_lt _ _ _ x y (lookupEval hu rfl) (lookupEval hv rfl)
      refine Eval_And _ _ _ True True _ _ ⟨fun _ => ?_,fun _ => ?_⟩ ⟨trivial,fun _ => trivial⟩
      · exact Eval_char_eq _ _ _ x y (lookupEval hu rfl) (lookupEval hv rfl)
      refine Eval_Arrow (LIST_TYPE CHAR) _ (HOL.string_lt xs) _ _ _ ys ?_ (lookupEval ht rfl)
      refine Eval_Arrow (ml_translator.Eq (LIST_TYPE CHAR) xs) _ HOL.string_lt _ _ _ xs ?_ ?_
      · refine lookupEval (w := string_lt_v) ?_ rfl
        rintro _ z ⟨rfl,h⟩
        exact ih z h
      · exact lookupEval ⟨rfl,hl⟩ rfl

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE CHAR --> LIST_TYPE CHAR --> BOOL) string_le string_le_v -/
theorem string_le_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) BOOL) HOL.string_le string_le_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  refine Eval_Or _ _ _ True True (x = y) (HOL.string_lt x y)
    ⟨fun _ => ?_,fun _ => ?_⟩ ⟨trivial,fun _ => trivial⟩
  · refine Eval_Equality _ _ _ (LIST_TYPE CHAR) x y ⟨lookupEval hu rfl,lookupEval hz rfl⟩ ?_
    exact cfLetAuto.EqualityType_LIST_TYPE CHAR
      (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.1
  · refine Eval_Arrow (LIST_TYPE CHAR) _ (HOL.string_lt x) _ _ _ y ?_ (lookupEval hz rfl)
    exact Eval_Arrow (LIST_TYPE CHAR) _ HOL.string_lt _ _ _ x
      (lookupEval string_lt_v_thm rfl) (lookupEval hu rfl)

/- HOL4: hypotheses: none
conclusion:
  ∀x exp env.
  nsLookup env.v (Short «the_type_constants») = SOME the_type_constants ⇒
  CONTAINER T ⇒
  Eval env exp (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_type_constants»); exp])
    (MONAD UNIT_TYPE HOL_EXN_TYPE (set_the_type_constants x)) (HOL_STORE,p) -/
theorem set_the_type_constants_thm {φ : Type} [Nonempty φ]
    (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    ∀ x (e : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_type_constants")) = some the_type_constants →
      CONTAINER True →
      Eval env e (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) x) →
      EvalM ro env st (App Opassign [ast.Ident (Short (mlit "the_type_constants")), e])
        (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_type_constants x)) (HOL_STORE, p) := by
  intro x e env hv _ hx
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rfl
  rw [eq]
  have hw := EvalM_write_heap ro st p (mlit "the_type_constants") the_type_constants (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
    (fun _ => True) HOL_EXN_TYPE rest holKernel.hol_refs.the_type_constants
    (fun y s => {s with the_type_constants := y}) x e env
    (fun _ _ => rfl) (fun _ _ => rfl) hv (fun h => h) hx
  have drop (A : hprop) : STAR A (set_sep.cond True) = A := by
    funext q
    rw [Aux.M6PartA.comm, Aux.M6PartA.pureStar, true_and]
  simp only [drop] at hw
  exact hw

/- HOL4: hypotheses: none
conclusion:
  ∀x exp env.
  nsLookup env.v (Short «the_term_constants») = SOME the_term_constants ⇒
  CONTAINER T ⇒
  Eval env exp (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_term_constants»); exp])
    (MONAD UNIT_TYPE HOL_EXN_TYPE (set_the_term_constants x)) (HOL_STORE,p) -/
theorem set_the_term_constants_thm {φ : Type} [Nonempty φ]
    (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    ∀ x (e : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_term_constants")) = some the_term_constants →
      CONTAINER True →
      Eval env e (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) x) →
      EvalM ro env st (App Opassign [ast.Ident (Short (mlit "the_term_constants")), e])
        (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_term_constants x)) (HOL_STORE, p) := by
  intro x e env hv _ hx
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants), Aux.M6PartA.assoc]
  rw [eq]
  have hw := EvalM_write_heap ro st p (mlit "the_term_constants") the_term_constants (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE))
    (fun _ => True) HOL_EXN_TYPE rest holKernel.hol_refs.the_term_constants
    (fun y s => {s with the_term_constants := y}) x e env
    (fun _ _ => rfl) (fun _ _ => rfl) hv (fun h => h) hx
  have drop (A : hprop) : STAR A (set_sep.cond True) = A := by
    funext q
    rw [Aux.M6PartA.comm, Aux.M6PartA.pureStar, true_and]
  simp only [drop] at hw
  exact hw

/- HOL4: hypotheses: none
conclusion:
  ∀x exp env.
  nsLookup env.v (Short «the_context») = SOME the_context ⇒
  CONTAINER T ⇒
  Eval env exp (LIST_TYPE UPDATE_TYPE x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_context»); exp]) (MONAD UNIT_TYPE HOL_EXN_TYPE (set_the_context x))
    (HOL_STORE,p) -/
theorem set_the_context_thm {φ : Type} [Nonempty φ]
    (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    ∀ x (e : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_context")) = some the_context →
      CONTAINER True →
      Eval env e (LIST_TYPE UPDATE_TYPE x) →
      EvalM ro env st (App Opassign [ast.Ident (Short (mlit "the_context")), e])
        (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_context x)) (HOL_STORE, p) := by
  intro x e env hv _ hx
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, ← Aux.M6PartA.assoc, Aux.M6PartA.comm _ (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context), Aux.M6PartA.assoc]
  rw [eq]
  have hw := EvalM_write_heap ro st p (mlit "the_context") the_context (LIST_TYPE UPDATE_TYPE)
    (fun _ => True) HOL_EXN_TYPE rest holKernel.hol_refs.the_context
    (fun y s => {s with the_context := y}) x e env
    (fun _ _ => rfl) (fun _ _ => rfl) hv (fun h => h) hx
  have drop (A : hprop) : STAR A (set_sep.cond True) = A := by
    funext q
    rw [Aux.M6PartA.comm, Aux.M6PartA.pureStar, true_and]
  simp only [drop] at hw
  exact hw

/- HOL4: hypotheses: none
conclusion:
  ∀x exp env.
  nsLookup env.v (Short «the_axioms») = SOME the_axioms ⇒
  CONTAINER T ⇒
  Eval env exp (LIST_TYPE THM_TYPE x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_axioms»); exp]) (MONAD UNIT_TYPE HOL_EXN_TYPE (set_the_axioms x))
    (HOL_STORE,p) -/
theorem set_the_axioms_thm {φ : Type} [Nonempty φ]
    (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    ∀ x (e : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_axioms")) = some the_axioms →
      CONTAINER True →
      Eval env e (LIST_TYPE THM_TYPE x) →
      EvalM ro env st (App Opassign [ast.Ident (Short (mlit "the_axioms")), e])
        (MONAD UNIT_TYPE HOL_EXN_TYPE (holKernel.set_the_axioms x)) (HOL_STORE, p) := by
  intro x e env hv _ hx
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, ← Aux.M6PartA.assoc, Aux.M6PartA.comm (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants)), Aux.M6PartA.assoc, Aux.M6PartA.assoc]
  rw [eq]
  have hw := EvalM_write_heap ro st p (mlit "the_axioms") the_axioms (LIST_TYPE THM_TYPE)
    (fun _ => True) HOL_EXN_TYPE rest holKernel.hol_refs.the_axioms
    (fun y s => {s with the_axioms := y}) x e env
    (fun _ _ => rfl) (fun _ _ => rfl) hv (fun h => h) hx
  have drop (A : hprop) : STAR A (set_sep.cond True) = A := by
    funext q
    rw [Aux.M6PartA.comm, Aux.M6PartA.pureStar, true_and]
  simp only [drop] at hw
  exact hw

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
  safe_mk_eq safe_mk_eq_v -/
theorem safe_mk_eq_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
      holKernel.safe_mk_eq safe_mk_eq_v := by
  apply monadicClosure
  intro x u hu st
  apply curriedM
  intro y z hz st'
  refine withAssertM (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine withAssertM (shapeTerm hz) ?_ ?_ ?_ <;> try rfl
  unfold holKernel.safe_mk_eq
  refine EvalM_bind _ _ _ _ _ TYPE_TYPE _ (holKernel.type_of x)
    (fun t => ml_monadBase.st_ex_return (holSyntax.term.Comb (.Comb (holSyntax.Equal t) x) y)) _ _ _ True (fun _ => True)
    ⟨fun _ => ?_,?_⟩ ⟨trivial,fun _ _ => trivial⟩
  · refine EvalM_ArrowM False _ _ _ TERM_TYPE _ holKernel.type_of _ _ x ?_ ?_
    · apply Eval_IMP_PURE
      exact lookupEval (type_of_v_thm p) rfl
    · apply Eval_IMP_PURE
      exact lookupEval hu rfl
  intro t w hw _
  change w = TYPE_v t at hw
  subst w
  apply EvalM_return
  let c := Conv (some (TypeStamp (mlit "Const") 42 1))
    [STRING_v (mlit "="),TYPE_v (holSyntax.Fun t (holSyntax.Fun t holSyntax.Bool))]
  let d := Conv (some (TypeStamp (mlit "Comb") 42 2)) [c,u]
  refine fromEval (w := Conv (some (TypeStamp (mlit "Comb") 42 2)) [d,z])
    ⟨d,z,rfl,⟨c,u,rfl,⟨_,_,rfl,rfl,rfl⟩,hu⟩,hz⟩ ?_
  intro s
  refine evalConPair s _ _ _ _ ?_ ?_ (evalIdent _ _ _ rfl)
  · exact findComb
  refine evalConPair s _ _ _ _ ?_ ?_ (evalIdent _ _ _ rfl)
  · exact findComb
  refine evalConPair s _ _ _ _ ?_ (evaluate.eq_3 _ _ (StrLit (mlit "="))) ?_
  · exact findConst
  refine evalFunType rfl (evalIdent _ _ _ rfl) ?_
  exact evalFunType rfl (evalIdent _ _ _ rfl) (evalIdent _ _ _ rfl)

/- HOL4: hypotheses:
  * EqualityType b
conclusion:
  (b --> LIST_TYPE (PAIR_TYPE a b) --> a --> a) rev_assocd rev_assocd_v -/
theorem rev_assocd_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType b →
    Arrow b (Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a a)) holKernel.rev_assocd rev_assocd_v := by
  intro hb x u hu
  apply recEval
  apply Eval_Fun
  intro z l hz
  induction l generalizing z u with
  | nil =>
    change z = _ at hz
    subst z
    apply Eval_Fun
    intro w d hw
    refine matchNil43 ?_ ?_ ?_ <;> try rfl
    exact lookupEval hw rfl
  | cons xy ys ih =>
    obtain ⟨m,n⟩ := xy
    obtain ⟨_,t,rfl,⟨v₁,v₂,rfl,h₁,h₂⟩,ht⟩ := hz
    apply Eval_Fun
    intro w d hw
    refine matchCons43 (x := Conv none [v₁,v₂]) (y := t) ?_ ?_ ?_ <;> try rfl
    refine matchPair (x := v₁) (y := v₂) ?_ ?_ <;> try rfl
    rw [holKernel.rev_assocd]
    refine Aux.M5PartA.ifBool (p := n = x) ?_ ?_ ?_
    · exact Eval_Equality _ _ _ b n x ⟨lookupEval h₂ rfl,lookupEval hu rfl⟩ hb
    · intro h
      rw [if_pos h]
      exact lookupEval h₁ rfl
    intro h
    rw [if_neg h]
    refine Eval_Arrow a a (holKernel.rev_assocd x ys) _ _ _ d ?_ (lookupEval hw rfl)
    refine Eval_Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE a b)) ys) _ (holKernel.rev_assocd x) _ _ _ ys ?_ ?_
    · refine Eval_Arrow (ml_translator.Eq b x) _ holKernel.rev_assocd _ _ _ x ?_ ?_
      · refine lookupEval (w := rev_assocd_v) ?_ rfl
        rintro _ u₂ ⟨rfl,h⟩
        apply recEval
        apply Eval_Fun_Eq
        intro t ht
        exact ih u₂ h t ht
      · exact lookupEval ⟨rfl,hu⟩ rfl
    · exact lookupEval ⟨rfl,ht⟩ rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) REFL refl_v -/
theorem refl_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.REFL refl_v := by
  apply monadicClosure
  intro x u hu st
  refine withAssertM (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  unfold holKernel.REFL
  refine EvalM_bind _ _ _ _ _ TERM_TYPE _ (holKernel.safe_mk_eq x x)
    (fun t => ml_monadBase.st_ex_return (holKernel.thm.Sequent [] t)) _ _ _ True (fun _ => True)
    ⟨fun _ => ?_,?_⟩ ⟨trivial,fun _ _ => trivial⟩
  · refine EvalM_ArrowM False _ _ _ TERM_TYPE _ (holKernel.safe_mk_eq x) _ _ x ?_ ?_
    · refine EvalM_ArrowM False _ _ _ TERM_TYPE _ holKernel.safe_mk_eq _ _ x ?_ ?_
      · apply Eval_IMP_PURE
        exact lookupEval (safe_mk_eq_v_thm p) rfl
      · apply Eval_IMP_PURE
        exact lookupEval hu rfl
    · apply Eval_IMP_PURE
      exact lookupEval hu rfl
  intro t w hw _
  apply EvalM_return
  refine fromEval (w := Conv (some (TypeStamp (mlit "Sequent") 43 0)) [LIST_v id ([] : List v),w])
    ⟨_,_,rfl,rfl,hw⟩ ?_
  intro s
  exact evalConPair s _ _ _ _ (by exact findSequent) (evalNil _ _ rfl) (evalIdent _ _ _ rfl)

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE) rator rator_v -/
theorem rator_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE) holKernel.rator rator_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rator: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rator: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rval [x]) ?_ ⟨rfl,hx⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact evalIdent _ _ _ rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rator: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE) rand rand_v -/
theorem rand_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE) holKernel.rand rand_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rand: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rand: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rval [y]) ?_ ⟨rfl,hy⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact evalIdent _ _ _ rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "rand: Not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE) --> TERM_TYPE --> TERM_TYPE --> BOOL) raconv raconv_v -/
theorem raconv_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE BOOL))
      holKernel.raconv raconv_v := c_raconv_v

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE) --> TERM_TYPE --> TERM_TYPE --> ORDERING_TYPE) ordav ordav_v -/
theorem ordav_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE))
      holSyntax.ordav ordav_v := c_ordav_v

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE) --> TERM_TYPE --> TERM_TYPE --> ORDERING_TYPE) orda orda_v -/
theorem orda_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (Arrow TERM_TYPE (Arrow TERM_TYPE ORDERING_TYPE))
      holSyntax.orda orda_v := c_orda_v

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE) new_type new_type_v -/
theorem new_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
      holKernel.new_type new_type_v := c_new_type_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) new_specification new_specification_v -/
theorem new_specification_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)
      holKernel.new_specification new_specification_v := c_new_specification_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE) new_constant
  new_constant_v -/
theorem new_constant_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
      holKernel.new_constant new_constant_v := c_new_constant_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE THM_TYPE))))
  (MONAD (PAIR_TYPE THM_TYPE THM_TYPE) HOL_EXN_TYPE) new_basic_type_definition new_basic_type_definition_v -/
theorem new_basic_type_definition_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE THM_TYPE))))
          (MONAD (PAIR_TYPE THM_TYPE THM_TYPE) HOL_EXN_TYPE)
      holKernel.new_basic_type_definition new_basic_type_definition_v := c_new_basic_type_definition_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) new_basic_definition new_basic_definition_v -/
theorem new_basic_definition_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)
      holKernel.new_basic_definition new_basic_definition_v := c_new_basic_definition_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) new_axiom new_axiom_v -/
theorem new_axiom_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)
      holKernel.new_axiom new_axiom_v := c_new_axiom_v p

/- HOL4: hypotheses: none
conclusion:
  (STRING_TYPE --> TYPE_TYPE) mk_vartype mk_vartype_v -/
theorem mk_vartype_v_thm :
    Arrow STRING_TYPE TYPE_TYPE holKernel.mk_vartype mk_vartype_v := by
  rintro n _ hn
  change _ = STRING_v n at hn
  subst_vars
  apply closureEval
  apply fromEval (show TYPE_TYPE _ (TYPE_v (holKernel.mk_vartype n)) from rfl)
  intro s
  rw [letAssert _ _ _ _ _ (w := STRING_v n) (by rw [lookup_eq]; rfl) (by simp [check_shape, check_type,STRING_v])]
  simp only [holKernel.mk_vartype, TYPE_v]
  apply ctor1 <;> first | exact findTyvar | rfl

/- HOL4: hypotheses: none
conclusion:
  (PAIR_TYPE STRING_TYPE TYPE_TYPE --> TERM_TYPE) mk_var mk_var_v -/
theorem mk_var_v_thm :
    Arrow (PAIR_TYPE STRING_TYPE TYPE_TYPE) TERM_TYPE holKernel.mk_var mk_var_v := by
  rintro ⟨n,t⟩ _ ⟨x,y,rfl,hx,hy⟩
  change x = STRING_v n at hx
  change y = TYPE_v t at hy
  subst x y
  apply closureEval
  refine fromEval (w := Conv (some (TypeStamp (mlit "Var") 42 0)) [STRING_v n,TYPE_v t])
    ⟨_,_,rfl,rfl,rfl⟩ ?_
  intro s
  rw [pairEval,letAssert _ _ _ _ _ (w := STRING_v n) (by rw [lookup_eq]; rfl)
    (by simp [check_shape, check_type,STRING_v]),
    letAssert _ _ _ _ _ (w := TYPE_v t) (by rw [lookup_eq]; rfl) (by exact shapeType t)]
  apply ctor2 <;> first
    | rfl
    | change do_con_check constructors _ _; simp [do_con_check,findVar]
    | change build_conv constructors _ _ = _; simp [build_conv,findVar]

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE))) (MONAD TYPE_TYPE HOL_EXN_TYPE) mk_type
  mk_type_v -/
theorem mk_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE)))
          (MONAD TYPE_TYPE HOL_EXN_TYPE)
      holKernel.mk_type mk_type_v := c_mk_type_v p

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> TYPE_TYPE --> TYPE_TYPE) mk_fun_ty mk_fun_ty_v -/
theorem mk_fun_ty_v_thm :
    Arrow TYPE_TYPE (Arrow TYPE_TYPE TYPE_TYPE) holKernel.mk_fun_ty mk_fun_ty_v := by
  intro a x hx
  change x = TYPE_v a at hx
  subst x
  apply closureEval
  apply Eval_Fun
  intro y b hy
  change y = TYPE_v b at hy
  subst y
  refine fromEval (w := TYPE_v (holKernel.mk_fun_ty a b)) rfl ?_
  intro s
  rw [letAssert _ _ _ _ _ (w := TYPE_v a) (by rw [lookup_eq]; rfl) (by exact shapeType a),
    letAssert _ _ _ _ _ (w := TYPE_v b) (by rw [lookup_eq]; rfl) (by exact shapeType b)]
  simp only [holKernel.mk_fun_ty,TYPE_v,List.map,LIST_v,_root_.id]
  refine evalConPair _ _ _ _ _ findTyapp (evaluate.eq_3 _ _ _) ?_
  refine evalConPair _ _ _ _ _ findCons (evalIdent _ _ _ rfl) ?_
  exact evalConPair _ _ _ _ _ findCons (evalIdent _ _ _ rfl) (evalNil _ _ rfl)

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE) mk_eq mk_eq_v -/
theorem mk_eq_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
      holKernel.mk_eq mk_eq_v := c_mk_eq_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE))))
  (MONAD TERM_TYPE HOL_EXN_TYPE) mk_const mk_const_v -/
theorem mk_const_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE))))
          (MONAD TERM_TYPE HOL_EXN_TYPE)
      holKernel.mk_const mk_const_v := c_mk_const_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE) mk_comb mk_comb_v -/
theorem mk_comb_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
      holKernel.mk_comb mk_comb_v := c_mk_comb_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE THM_TYPE THM_TYPE)) (MONAD THM_TYPE HOL_EXN_TYPE) MK_COMB mk_comb_1_v -/
theorem mk_comb_1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE THM_TYPE THM_TYPE)) (MONAD THM_TYPE HOL_EXN_TYPE)
      holKernel.MK_COMB mk_comb_1_v := c_mk_comb_1_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE) mk_abs mk_abs_v -/
theorem mk_abs_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE)
      holKernel.mk_abs mk_abs_v := c_mk_abs_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE d) (MONAD b HOL_EXN_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE d)) (MONAD (LIST_TYPE b) HOL_EXN_TYPE)) map map_1_v -/
theorem map_1_v_thm {β δ φ : Type} [Nonempty β] [Nonempty δ] [Nonempty φ]
    (b : β → v → Prop) (d : δ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE d) (MONAD b HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE d)) (MONAD (LIST_TYPE b) HOL_EXN_TYPE))
      holKernel.map map_1_v := c_map_1_v p b d

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE) list_to_hypset list_to_hypset_v -/
theorem list_to_hypset_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE))
      holKernel.list_to_hypset list_to_hypset_v := by
  intro xs
  induction xs with
  | nil =>
    intro u hu
    change u = _ at hu
    subst u
    apply recEval
    apply Eval_Fun
    intro w x hw
    refine matchNil ?_ ?_ ?_ <;> try rfl
    exact lookupEval hw rfl
  | cons y ys ih =>
    rintro _ ⟨v,t,rfl,hv,ht⟩
    apply recEval
    apply Eval_Fun
    intro w x hw
    refine matchCons (x := v) (y := t) ?_ ?_ ?_ <;> try rfl
    rw [holKernel.list_to_hypset]
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ (holKernel.list_to_hypset ys) _ _ _
      (holSyntax.term_union [y] x) ?_ ?_
    · refine Eval_Arrow (ml_translator.Eq (LIST_TYPE TERM_TYPE) ys) _ holKernel.list_to_hypset _ _ _ ys ?_ ?_
      · refine lookupEval (w := list_to_hypset_v) ?_ rfl
        rintro _ u ⟨rfl,h⟩
        exact ih u h
      · exact lookupEval ⟨rfl,ht⟩ rfl
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ (holSyntax.term_union [y]) _ _ _ x ?_ (lookupEval hw rfl)
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ holSyntax.term_union _ _ _ [y] (lookupEval term_union_v_thm rfl) ?_
    refine fromEval (w := Conv (some (TypeStamp (mlit "::") 1 1)) [v,LIST_v id ([] : List semanticPrimitives.v)])
      ⟨_,_,rfl,hv,rfl⟩ ?_
    intro s
    exact evalConPair s _ _ _ _ (by exact findCons) (evalIdent _ _ _ rfl) (evalNil _ _ rfl)

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE) list_to_hypset list_to_hypset_1_v -/
theorem list_to_hypset_1_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE))
      holKernel.list_to_hypset list_to_hypset_1_v := by
  intro xs
  induction xs with
  | nil =>
    intro u hu
    change u = _ at hu
    subst u
    apply recEval
    apply Eval_Fun
    intro w x hw
    refine matchNil ?_ ?_ ?_ <;> try rfl
    exact lookupEval hw rfl
  | cons y ys ih =>
    rintro _ ⟨v,t,rfl,hv,ht⟩
    apply recEval
    apply Eval_Fun
    intro w x hw
    refine matchCons (x := v) (y := t) ?_ ?_ ?_ <;> try rfl
    rw [holKernel.list_to_hypset]
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ (holKernel.list_to_hypset ys) _ _ _
      (holSyntax.term_union [y] x) ?_ ?_
    · refine Eval_Arrow (ml_translator.Eq (LIST_TYPE TERM_TYPE) ys) _ holKernel.list_to_hypset _ _ _ ys ?_ ?_
      · refine lookupEval (w := list_to_hypset_1_v) ?_ rfl
        rintro _ u ⟨rfl,h⟩
        exact ih u h
      · exact lookupEval ⟨rfl,ht⟩ rfl
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ (holSyntax.term_union [y]) _ _ _ x ?_ (lookupEval hw rfl)
    refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ holSyntax.term_union _ _ _ [y] (lookupEval term_union_v_thm rfl) ?_
    refine fromEval (w := Conv (some (TypeStamp (mlit "::") 1 1)) [v,LIST_v id ([] : List semanticPrimitives.v)])
      ⟨_,_,rfl,hv,rfl⟩ ?_
    intro s
    exact evalConPair s _ _ _ _ (by exact findCons) (evalIdent _ _ _ rfl) (evalNil _ _ rfl)

/- HOL4: hypotheses: none
conclusion:
  ((b --> a --> a) --> LIST_TYPE b --> a --> a) itlist itlist_v -/
theorem itlist_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow a a)) (Arrow (LIST_TYPE b) (Arrow a a)) holSyntaxExtra.itlist itlist_v := by
  exact itlistArrow a b

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> BOOL) is_vartype is_vartype_v -/
theorem is_vartype_v_thm :
    Arrow TYPE_TYPE BOOL holKernel.is_vartype is_vartype_v := by
  intro t w h
  change w = TYPE_v t at h
  subst w
  apply closureEval
  refine typeTest _ ?_ t _ _ _ ?_
  · rfl
  · cases t <;> simp [holKernel.is_vartype,semanticPrimitives.int_cmp]

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> BOOL) is_var is_var_v -/
theorem is_var_v_thm :
    Arrow TERM_TYPE BOOL holKernel.is_var is_var_v := by
  intro t w h
  apply closureEval
  cases t <;> obtain ⟨x,y,rfl,_,_⟩ := h <;> refine termTest _ ?_ _ _ findVar _ _ x y _ ?_ <;>
    first | rfl | simp [holKernel.is_var]

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> BOOL) is_type is_type_v -/
theorem is_type_v_thm :
    Arrow TYPE_TYPE BOOL holKernel.is_type is_type_v := by
  intro t w h
  change w = TYPE_v t at h
  subst w
  apply closureEval
  refine typeTest _ ?_ t _ _ _ ?_
  · rfl
  · cases t <;> simp [holKernel.is_type,semanticPrimitives.int_cmp]

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> BOOL) is_eq is_eq_v -/
theorem is_eq_v_thm :
    Arrow TERM_TYPE BOOL holKernel.is_eq is_eq_v := c_is_eq_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> BOOL) is_const is_const_v -/
theorem is_const_v_thm :
    Arrow TERM_TYPE BOOL holKernel.is_const is_const_v := by
  intro t w h
  apply closureEval
  cases t <;> obtain ⟨x,y,rfl,_,_⟩ := h <;> refine termTest _ ?_ _ _ findConst _ _ x y _ ?_ <;>
    first | rfl | simp [holKernel.is_const]

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> BOOL) is_comb is_comb_v -/
theorem is_comb_v_thm :
    Arrow TERM_TYPE BOOL holKernel.is_comb is_comb_v := by
  intro t w h
  apply closureEval
  cases t <;> obtain ⟨x,y,rfl,_,_⟩ := h <;> refine termTest _ ?_ _ _ findComb _ _ x y _ ?_ <;>
    first | rfl | simp [holKernel.is_comb]

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> BOOL) is_abs is_abs_v -/
theorem is_abs_v_thm :
    Arrow TERM_TYPE BOOL holKernel.is_abs is_abs_v := by
  intro t w h
  apply closureEval
  cases t <;> obtain ⟨x,y,rfl,_,_⟩ := h <;> refine termTest _ ?_ _ _ findAbs _ _ x y _ ?_ <;>
    first | rfl | simp [holKernel.is_abs]

theorem inst_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
      holKernel.inst inst_v := c_inst_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
  (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) INST_TYPE inst_type_v -/
theorem inst_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.INST_TYPE inst_type_v := c_inst_type_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
  (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
     (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))) inst_aux inst_aux_v -/
theorem inst_aux_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)))
        (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE)))
      holKernel.inst_aux inst_aux_v := c_inst_aux_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
  (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) INST inst_1_v -/
theorem inst_1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.INST inst_1_v := c_inst_1_v p

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  (a --> LIST_TYPE a --> LIST_TYPE a) insert insert_1_v -/
theorem insert_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) holSyntaxExtra.insert insert_1_v := by
  exact insertArrow a

/- HOL4: hypotheses: none
conclusion:
  LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) init_type_constants init_type_constants_v -/
theorem init_type_constants_v_thm :
    LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) init_type_constants init_type_constants_v := by
  exact ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

/- HOL4: hypotheses: none
conclusion:
  LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) init_term_constants init_term_constants_v -/
theorem init_term_constants_v_thm :
    LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) init_term_constants init_term_constants_v := by
  exact ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

/- HOL4: hypotheses: none
conclusion:
  ∀state p.
  state.the_type_constants = init_type_constants ∧ state.the_term_constants = init_term_constants ∧
  state.the_axioms = init_axioms ∧ state.the_context = init_context ⇒
  REFS_PRED (HOL_STORE,p) state (ml_hol_kernel_funsProg_st_12 (ffi,po)) -/
theorem INIT_HOL_STORE {φ : Type} [Nonempty φ] (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    ∀ (state : holKernel.hol_refs) (p : ffi_proj φ),
      state.the_type_constants = init_type_constants ∧ state.the_term_constants = init_term_constants ∧
      state.the_axioms = init_axioms ∧ state.the_context = init_context →
      REFS_PRED (HOL_STORE, p) state (ml_hol_kernel_funsProg_st_12 (ffi, po)) := by
  rintro s p ⟨h₁,h₂,h₃,h₄⟩
  have takeRef {α : Type} {T : α → v → Prop} {x : α} {w : v} {l : Nat}
      {H : hprop} {q : heap} (hw : T x w) (hm : q (Mem l (Refv w)))
      (hh : H (fun z => q z ∧ z ≠ Mem l (Refv w))) :
      STAR (REF_REL T (Loc True l) x) H q := by
    let a := Mem l (Refv w)
    refine ⟨INSERT a EMPTY, _, ?_, ⟨w, ?_⟩, hh⟩
    · constructor
      · funext z
        apply propext
        change (z = a ∨ False) ∨ q z ∧ z ≠ a ↔ q z
        by_cases he : z = a
        · subst z
          exact iff_of_true (.inl (.inl rfl)) hm
        · simp [he]
      · funext z
        apply propext
        change (z = a ∨ False) ∧ (q z ∧ z ≠ a) ↔ False
        simp
        exact fun h _ => h
    · dsimp only
      rw [Aux.M6PartA.comm, Aux.M6PartA.pureStar]
      exact ⟨hw, l, (Aux.M6PartA.pureStar _ _ _).mpr ⟨rfl,rfl⟩⟩
  have ctx : LIST_TYPE UPDATE_TYPE init_context init_context_v :=
    ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
  unfold REFS_PRED HOL_STORE
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  simp only [Aux.M6PartA.assoc]
  refine takeRef (l := 2) init_type_constants_v_thm (.inl (.inr (.inr (.inl rfl)))) ?_
  refine takeRef (l := 3) init_term_constants_v_thm ⟨.inl (.inr (.inr (.inr (.inl rfl)))), by simp⟩ ?_
  refine takeRef (l := 4) (show LIST_TYPE THM_TYPE init_axioms init_axioms_v from rfl)
    ⟨⟨.inl (.inr (.inr (.inr (.inr (.inl rfl))))), by simp⟩, by simp⟩ ?_
  refine takeRef (l := 5) ctx
    ⟨⟨⟨.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), by simp⟩, by simp⟩, by simp⟩ ?_
  exact ⟨fun _ => True, trivial⟩

/- HOL4: hypotheses: none
conclusion:
  LIST_TYPE UPDATE_TYPE init_context init_context_v -/
theorem init_context_v_thm :
    LIST_TYPE UPDATE_TYPE init_context init_context_v := by
  exact ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

/- HOL4: hypotheses: none
conclusion:
  LIST_TYPE THM_TYPE init_axioms init_axioms_v -/
theorem init_axioms_v_thm :
    LIST_TYPE THM_TYPE init_axioms init_axioms_v := by
  rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TERM_TYPE HOL_EXN_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE TERM_TYPE)) (MONAD (LIST_TYPE TERM_TYPE) HOL_EXN_TYPE)) image image_v -/
theorem image_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE)
          (MONAD TERM_TYPE HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE TERM_TYPE)) (MONAD (LIST_TYPE TERM_TYPE) HOL_EXN_TYPE))
      holKernel.image image_v := c_image_v p

/- HOL4: hypotheses: none
conclusion:
  (THM_TYPE --> LIST_TYPE TERM_TYPE) hyp hyp_v -/
theorem hyp_v_thm :
    Arrow THM_TYPE (LIST_TYPE TERM_TYPE) holKernel.hyp hyp_v := by
  rintro ⟨hs,c⟩ u ⟨x,y,rfl,hx,hy⟩
  apply closureEval
  apply fromEval (w := x) hx
  intro s
  rw [seqEval _ _ (by rfl)]
  apply evalIdent
  rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE STRING_TYPE) (MONAD NUM HOL_EXN_TYPE) get_type_arity get_type_arity_v -/
theorem get_type_arity_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD NUM HOL_EXN_TYPE)
      holKernel.get_type_arity get_type_arity_v := c_get_type_arity_v p

/- HOL4: hypotheses: none
conclusion:
  nsLookup env.v (Short «the_type_constants») = SOME the_type_constants ⇒
EvalM ro env st (App Opderef [Var (Short «the_type_constants»)])
  (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE get_the_type_constants) (HOL_STORE,p) -/
theorem get_the_type_constants_thm {φ : Type} [Nonempty φ]
    (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_type_constants")) = some the_type_constants →
    EvalM ro env st (App Opderef [ast.Ident (Short (mlit "the_type_constants"))])
      (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE holKernel.get_the_type_constants) (HOL_STORE, p) := by
  intro hv
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rfl
  rw [eq]
  exact EvalM_read_heap ro env st p _ the_type_constants (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) HOL_EXN_TYPE rest
    holKernel.hol_refs.the_type_constants hv

/- HOL4: hypotheses: none
conclusion:
  nsLookup env.v (Short «the_term_constants») = SOME the_term_constants ⇒
EvalM ro env st (App Opderef [Var (Short «the_term_constants»)])
  (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE get_the_term_constants) (HOL_STORE,p) -/
theorem get_the_term_constants_thm {φ : Type} [Nonempty φ]
    (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_term_constants")) = some the_term_constants →
    EvalM ro env st (App Opderef [ast.Ident (Short (mlit "the_term_constants"))])
      (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE holKernel.get_the_term_constants) (HOL_STORE, p) := by
  intro hv
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants), Aux.M6PartA.assoc]
  rw [eq]
  exact EvalM_read_heap ro env st p _ the_term_constants (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE rest
    holKernel.hol_refs.the_term_constants hv

/- HOL4: hypotheses: none
conclusion:
  nsLookup env.v (Short «the_context») = SOME the_context ⇒
EvalM ro env st (App Opderef [Var (Short «the_context»)]) (MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE get_the_context)
  (HOL_STORE,p) -/
theorem get_the_context_thm {φ : Type} [Nonempty φ]
    (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_context")) = some the_context →
    EvalM ro env st (App Opderef [ast.Ident (Short (mlit "the_context"))])
      (MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE holKernel.get_the_context) (HOL_STORE, p) := by
  intro hv
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, ← Aux.M6PartA.assoc, Aux.M6PartA.comm _ (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context), Aux.M6PartA.assoc]
  rw [eq]
  exact EvalM_read_heap ro env st p _ the_context (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE rest
    holKernel.hol_refs.the_context hv

/- HOL4: hypotheses: none
conclusion:
  nsLookup env.v (Short «the_axioms») = SOME the_axioms ⇒
EvalM ro env st (App Opderef [Var (Short «the_axioms»)]) (MONAD (LIST_TYPE THM_TYPE) HOL_EXN_TYPE get_the_axioms)
  (HOL_STORE,p) -/
theorem get_the_axioms_thm {φ : Type} [Nonempty φ]
    (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_axioms")) = some the_axioms →
    EvalM ro env st (App Opderef [ast.Ident (Short (mlit "the_axioms"))])
      (MONAD (LIST_TYPE THM_TYPE) HOL_EXN_TYPE holKernel.get_the_axioms) (HOL_STORE, p) := by
  intro hv
  let rest := fun s : holKernel.hol_refs => (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants) (REF_REL (LIST_TYPE UPDATE_TYPE) the_context s.the_context)))
  have eq : HOL_STORE = fun s => STAR (REF_REL (LIST_TYPE THM_TYPE) the_axioms s.the_axioms) (rest s) := by
    funext s
    unfold HOL_STORE rest
    rw [← Aux.M6PartA.assoc, ← Aux.M6PartA.assoc, Aux.M6PartA.comm (STAR (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) the_type_constants s.the_type_constants) (REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants s.the_term_constants)), Aux.M6PartA.assoc, Aux.M6PartA.assoc]
  rw [eq]
  exact EvalM_read_heap ro env st p _ the_axioms (LIST_TYPE THM_TYPE) HOL_EXN_TYPE rest
    holKernel.hol_refs.the_axioms hv

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE STRING_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) get_const_type get_const_type_v -/
theorem get_const_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE STRING_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE)
      holKernel.get_const_type get_const_type_v := c_get_const_type_v p

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> LIST_TYPE TERM_TYPE) freesl freesl_v -/
theorem freesl_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (LIST_TYPE TERM_TYPE) holKernel.freesl freesl_v := c_freesl_v

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> TERM_TYPE --> BOOL) freesin freesin_v -/
theorem freesin_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE BOOL) holKernel.freesin freesin_v := c_freesin_v

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> LIST_TYPE TERM_TYPE) frees frees_v -/
theorem frees_v_thm :
    Arrow TERM_TYPE (LIST_TYPE TERM_TYPE) holSyntaxExtra.frees frees_v := c_frees_v

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE c) (MONAD BOOL HOL_EXN_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE c)) (MONAD BOOL HOL_EXN_TYPE)) forall forall_v -/
theorem forall_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ]
    (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD BOOL HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE c)) (MONAD BOOL HOL_EXN_TYPE))
      holKernel.forall forall_v := c_forall_v p c

/- HOL4: hypotheses: none
conclusion:
  ∀e1 _expr1 a H.
  lookup_cons $var$(%%holKernel%%hol_exn%%Failure%%) env = SOME (1,ExnStamp 11) ⇒
  Eval env _expr1 (STRING_TYPE e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%holKernel%%hol_exn%%Failure%%)) [_expr1]))
    (MONAD a HOL_EXN_TYPE (raise_Failure e1)) H -/
theorem EvalM_raise_Failure {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) :
    ∀ (e1 : mlstring) (expr1 : ast.exp) (a : α → v → Prop) (H : (holKernel.hol_refs → hprop) × ffi_proj δ),
      lookup_cons ctor env = some (1, ExnStamp 11) →
      Eval env expr1 (STRING_TYPE e1) →
      EvalM ro env st (Raise (Con (some ctor) [expr1]))
        (MONAD a HOL_EXN_TYPE (holKernel.raise_Failure e1)) H := by
  intro e ex a h hc he
  refine EvalM_raise ro env st ctor 11 HOL_EXN_TYPE [STRING_TYPE e] 1
    (holKernel.Failure e) [ex] _ a h ?_ rfl rfl rfl hc ?_
  · rintro (_ | ⟨w, _ | ⟨z,zs⟩⟩) hl hp
    · contradiction
    · exact ⟨w,rfl,hp _ (by simp [ZIP,MAP])⟩
    · simp [LENGTH] at hl
  · intro q hq
    simp [ZIP,MAP] at hq
    exact hq.mpr he

/- HOL4: hypotheses: none
conclusion:
  ∀e1 _expr1 a H.
  lookup_cons $var$(%%holKernel%%hol_exn%%Clash%%) env = SOME (1,ExnStamp 12) ⇒
  Eval env _expr1 (TERM_TYPE e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%holKernel%%hol_exn%%Clash%%)) [_expr1]))
    (MONAD a HOL_EXN_TYPE (raise_Clash e1)) H -/
theorem EvalM_raise_Clash {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs) :
    ∀ (e1 : holSyntax.term) (expr1 : ast.exp) (a : α → v → Prop) (H : (holKernel.hol_refs → hprop) × ffi_proj δ),
      lookup_cons ctor env = some (1, ExnStamp 12) →
      Eval env expr1 (TERM_TYPE e1) →
      EvalM ro env st (Raise (Con (some ctor) [expr1]))
        (MONAD a HOL_EXN_TYPE (holKernel.raise_Clash e1)) H := by
  intro e ex a h hc he
  refine EvalM_raise ro env st ctor 12 HOL_EXN_TYPE [TERM_TYPE e] 1
    (holKernel.Clash e) [ex] _ a h ?_ rfl rfl rfl hc ?_
  · rintro (_ | ⟨w, _ | ⟨z,zs⟩⟩) hl hp
    · contradiction
    · exact ⟨w,rfl,hp _ (by simp [ZIP,MAP])⟩
    · simp [LENGTH] at hl
  · intro q hq
    simp [ZIP,MAP] at hq
    exact hq.mpr he

/- HOL4: hypotheses: none
conclusion:
  ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%holKernel%%hol_exn%%Failure%%) env = SOME (1,ExnStamp 11) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a HOL_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     STRING_TYPE e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a HOL_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Failure e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%holKernel%%hol_exn%%Failure%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a HOL_EXN_TYPE (handle_Failure x1 x2)) H -/
theorem EvalM_handle_Failure {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs)
    (exp1 exp2 : ast.exp) (a1 : Prop) (a2 : holKernel.hol_refs → mlstring → Prop)
    (x1 : holKernel.M α) (x2 : mlstring → holKernel.M α) :
    ∀ (bind_names : List varN) (a : α → v → Prop) (H : (holKernel.hol_refs → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons ctor env = some (1, ExnStamp 11) →
      (a1 → EvalM ro env st exp1 (MONAD a HOL_EXN_TYPE x1) H) →
      (∀ st' e1 v1, STRING_TYPE e1 v1 → a2 st' e1 →
        EvalM ro (ml_monad_translator.write_list bind_names [v1] env) st' exp2
          (MONAD a HOL_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (ml_monadBase.M_failure (holKernel.Failure e1), st')) → a2 st' e1)) →
      EvalM ro env st (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) bind_names), exp2)])
        (MONAD a HOL_EXN_TYPE (holKernel.handle_Failure x1 x2)) H := by
  intro ns a h hd hl hc hx hy ha
  refine EvalM_handle ro env st a1 exp1 exp2 ctor 11
    (fun z => ∃ u, z = holKernel.Failure u)
    (fun z vs => ∃ u w, z = holKernel.Failure u ∧ vs = [w] ∧ STRING_TYPE u w)
    HOL_EXN_TYPE (fun x f => holKernel.handle_Failure x (fun u => f (.Failure u))) x1
    (fun z => match z with | .Failure u => x2 u | _ => x1) 1
    (fun s z => ∀ u, z = holKernel.Failure u → a2 s u) ns a h
    ?_ ?_ ?_ ?_ hd hl hc ⟨hx,?_⟩ ?_
  · rintro s _ t ⟨u,rfl⟩ eq
    simp [holKernel.handle_Failure,eq]
  · intro s miss
    simp only [holKernel.handle_Failure]
    split
    · rename_i u t eq
      exact (miss _ t ⟨u,rfl⟩ eq).elim
    · rfl
  · rintro _ w hw ⟨u,rfl⟩
    obtain ⟨v,rfl,hv⟩ := hw
    exact ⟨[v],rfl,⟨u,v,rfl,rfl,hv⟩,rfl⟩
  · intro z w hw hn
    cases z with
    | Failure u => exact (hn ⟨u,rfl⟩).elim
    | Clash u =>
      obtain ⟨v,rfl,_⟩ := hw
      exact ⟨[v],12,rfl,by decide⟩
  · rintro s _ _ ⟨u,w,rfl,rfl,hw⟩ hu
    exact hy s u w hw (hu u rfl)
  · intro s z
    refine ⟨(ha s (Classical.choice inferInstance)).1,?_⟩
    rintro hcond u rfl
    exact (ha s u).2 hcond.1

/- HOL4: hypotheses: none
conclusion:
  ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%holKernel%%hol_exn%%Clash%%) env = SOME (1,ExnStamp 12) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a HOL_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     TERM_TYPE e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a HOL_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Clash e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%holKernel%%hol_exn%%Clash%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a HOL_EXN_TYPE (handle_Clash x1 x2)) H -/
theorem EvalM_handle_Clash {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : holKernel.hol_refs)
    (exp1 exp2 : ast.exp) (a1 : Prop) (a2 : holKernel.hol_refs → holSyntax.term → Prop)
    (x1 : holKernel.M α) (x2 : holSyntax.term → holKernel.M α) :
    ∀ (bind_names : List varN) (a : α → v → Prop) (H : (holKernel.hol_refs → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons ctor env = some (1, ExnStamp 12) →
      (a1 → EvalM ro env st exp1 (MONAD a HOL_EXN_TYPE x1) H) →
      (∀ st' e1 v1, TERM_TYPE e1 v1 → a2 st' e1 →
        EvalM ro (ml_monad_translator.write_list bind_names [v1] env) st' exp2
          (MONAD a HOL_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (ml_monadBase.M_failure (holKernel.Clash e1), st')) → a2 st' e1)) →
      EvalM ro env st (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) bind_names), exp2)])
        (MONAD a HOL_EXN_TYPE (holKernel.handle_Clash x1 x2)) H := by
  intro ns a h hd hl hc hx hy ha
  refine EvalM_handle ro env st a1 exp1 exp2 ctor 12
    (fun z => ∃ u, z = holKernel.Clash u)
    (fun z vs => ∃ u w, z = holKernel.Clash u ∧ vs = [w] ∧ TERM_TYPE u w)
    HOL_EXN_TYPE (fun x f => holKernel.handle_Clash x (fun u => f (.Clash u))) x1
    (fun z => match z with | .Clash u => x2 u | _ => x1) 1
    (fun s z => ∀ u, z = holKernel.Clash u → a2 s u) ns a h
    ?_ ?_ ?_ ?_ hd hl hc ⟨hx,?_⟩ ?_
  · rintro s _ t ⟨u,rfl⟩ eq
    simp [holKernel.handle_Clash,eq]
  · intro s miss
    simp only [holKernel.handle_Clash]
    split
    · rename_i u t eq
      exact (miss _ t ⟨u,rfl⟩ eq).elim
    · rfl
  · rintro _ w hw ⟨u,rfl⟩
    obtain ⟨v,rfl,hv⟩ := hw
    exact ⟨[v],rfl,⟨u,v,rfl,rfl,hv⟩,rfl⟩
  · intro z w hw hn
    cases z with
    | Clash u => exact (hn ⟨u,rfl⟩).elim
    | Failure u =>
      obtain ⟨v,rfl,_⟩ := hw
      exact ⟨[v],11,rfl,by decide⟩
  · rintro s _ _ ⟨u,w,rfl,rfl,hw⟩ hu
    exact hy s u w hw (hu u rfl)
  · intro s z
    refine ⟨(ha s (Classical.choice inferInstance)).1,?_⟩
    rintro hcond u rfl
    exact (ha s u).2 hcond.1

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) EQ_MP
  eq_mp_v -/
theorem eq_mp_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.EQ_MP eq_mp_v := c_eq_mp_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TYPE_TYPE) (MONAD STRING_TYPE HOL_EXN_TYPE) dest_vartype dest_vartype_v -/
theorem dest_vartype_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TYPE_TYPE) (MONAD STRING_TYPE HOL_EXN_TYPE)
      holKernel.dest_vartype dest_vartype_v := by
  apply monadicClosure
  intro t w hw st
  change w = TYPE_v t at hw
  subst w
  cases t with
  | Tyvar n =>
    refine staticEval (r := Rval [STRING_v n]) ?_ ⟨rfl,rfl⟩
    intro s
    rw [typeDestEval _ _ ?_] <;> try rfl
    exact evalIdent _ _ _ rfl
  | Tyapp n l =>
    refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_vartype: type constructor not a variable")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [typeDestEval _ _ ?_] <;> try rfl
    apply evalFailure; rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE STRING_TYPE TYPE_TYPE) HOL_EXN_TYPE) dest_var dest_var_v -/
theorem dest_var_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE STRING_TYPE TYPE_TYPE) HOL_EXN_TYPE)
      holKernel.dest_var dest_var_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rval [Conv none [x,y]]) ?_ ⟨rfl,⟨x,y,rfl,hx,hy⟩⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findVar, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact ctor2 _ _ _ _ _ rfl rfl trivial rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_var: not a variable")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findVar, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_var: not a variable")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findVar, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_var: not a variable")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findVar, if_neg (by simp)] <;> try rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TYPE_TYPE) (MONAD (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE)) HOL_EXN_TYPE) dest_type
  dest_type_v -/
theorem dest_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TYPE_TYPE)
          (MONAD (PAIR_TYPE STRING_TYPE (LIST_TYPE TYPE_TYPE)) HOL_EXN_TYPE)
      holKernel.dest_type dest_type_v := by
  apply monadicClosure
  intro t w hw st
  change w = TYPE_v t at hw
  subst w
  cases t with
  | Tyvar n =>
    refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_type: type variable not a constructor")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [typeDestEval _ _ ?_] <;> try rfl
    apply evalFailure; rfl
  | Tyapp n l =>
    refine staticEval (r := Rval [Conv none [STRING_v n,LIST_v id (l.map TYPE_v)]])
      ?_ ⟨rfl,_,_,rfl,rfl,listTypes l⟩
    intro s
    rw [typeDestEval _ _ ?_] <;> try rfl
    exact ctor2 _ _ _ _ _ rfl rfl trivial rfl

/- HOL4: hypotheses: none
conclusion:
  (THM_TYPE --> PAIR_TYPE (LIST_TYPE TERM_TYPE) TERM_TYPE) dest_thm dest_thm_v -/
theorem dest_thm_v_thm :
    Arrow THM_TYPE (PAIR_TYPE (LIST_TYPE TERM_TYPE) TERM_TYPE) holKernel.dest_thm dest_thm_v := by
  rintro ⟨hs,c⟩ u ⟨x,y,rfl,hx,hy⟩
  apply closureEval
  refine fromEval (w := Conv none [x,y]) ⟨x,y,rfl,hx,hy⟩ ?_
  intro s
  rw [seqEval _ _ (by rfl)]
  apply ctor2 <;> first | rfl | simp [do_con_check]

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE) dest_eq dest_eq_v -/
theorem dest_eq_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)
      holKernel.dest_eq dest_eq_v := c_dest_eq_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE STRING_TYPE TYPE_TYPE) HOL_EXN_TYPE) dest_const dest_const_v -/
theorem dest_const_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE STRING_TYPE TYPE_TYPE) HOL_EXN_TYPE)
      holKernel.dest_const dest_const_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_const: not a constant")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findConst, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rval [Conv none [x,y]]) ?_ ⟨rfl,⟨x,y,rfl,hx,hy⟩⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findConst, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact ctor2 _ _ _ _ _ rfl rfl trivial rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_const: not a constant")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findConst, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_const: not a constant")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findConst, if_neg (by simp)] <;> try rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE) dest_comb dest_comb_v -/
theorem dest_comb_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)
      holKernel.dest_comb dest_comb_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_comb: not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_comb: not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rval [Conv none [x,y]]) ?_ ⟨rfl,⟨x,y,rfl,hx,hy⟩⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact ctor2 _ _ _ _ _ rfl rfl trivial rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_comb: not a combination")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findComb, if_neg (by simp)] <;> try rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE) dest_abs dest_abs_v -/
theorem dest_abs_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)
      holKernel.dest_abs dest_abs_v := by
  apply monadicClosure
  intro t w hw st
  cases t <;> obtain ⟨x,y,rfl,hx,hy⟩ := hw
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_abs: not an abstraction")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findAbs, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_abs: not an abstraction")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findAbs, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rerr (Rraise (Conv (some (ExnStamp 11))
      [STRING_v (mlit "dest_abs: not an abstraction")]))) ?_ ⟨rfl,_,rfl,rfl⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findAbs, if_neg (by simp)] <;> try rfl
  · refine staticEval (r := Rval [Conv none [x,y]]) ?_ ⟨rfl,⟨x,y,rfl,hx,hy⟩⟩
    intro s
    rw [termDestEval _ _ ?_ _ _ findAbs, if_pos ⟨rfl,rfl⟩] <;> try rfl
    exact ctor2 _ _ _ _ _ rfl rfl trivial rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
  DEDUCT_ANTISYM_RULE deduct_antisym_rule_v -/
theorem deduct_antisym_rule_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.DEDUCT_ANTISYM_RULE deduct_antisym_rule_v := c_deduct_antisym_rule_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE UNIT_TYPE) (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE) constants
  constants_v -/
theorem constants_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE UNIT_TYPE)
          (MONAD (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) HOL_EXN_TYPE)
      holKernel.constants constants_v := by
  apply monadicClosure
  rintro ⟨⟩ w hw st
  change w = Conv none [] at hw
  subst w
  intro s hs
  simp only [unitMatch]
  exact get_the_term_constants_thm _ False st p (by rw [lookup_eq]; rfl) s hs

/- HOL4: hypotheses: none
conclusion:
  (THM_TYPE --> TERM_TYPE) concl concl_v -/
theorem concl_v_thm :
    Arrow THM_TYPE TERM_TYPE holKernel.concl concl_v := by
  rintro ⟨hs,c⟩ u ⟨x,y,rfl,hx,hy⟩
  apply closureEval
  apply fromEval (w := y) hy
  intro s
  rw [seqEval _ _ (by rfl)]
  apply evalIdent
  rfl

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> TYPE_TYPE) codomain codomain_v -/
theorem codomain_v_thm :
    Arrow TYPE_TYPE TYPE_TYPE holSyntax.codomain codomain_v := by
  intro t w hw
  change w = TYPE_v t at hw
  subst w
  apply closureEval
  refine codomainEval _ ?_ t; rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE STRING_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE STRING_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE)) check_for_dups check_for_dups_v -/
theorem check_for_dups_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE STRING_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE STRING_TYPE)) (MONAD UNIT_TYPE HOL_EXN_TYPE))
      check_for_dups check_for_dups_v := c_check_for_dups_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE c) (MONAD d HOL_EXN_TYPE))
  (ArrowM F (HOL_STORE,p) (PURE c) (MONAD BOOL HOL_EXN_TYPE)) can can_v -/
theorem can_v_thm {γ δ φ : Type} [Nonempty γ] [Nonempty δ] [Nonempty φ]
    (c : γ → v → Prop) (d : δ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p)
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD d HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE c) (MONAD BOOL HOL_EXN_TYPE))
      ml_monadBase.can can_v := c_can_v p c d

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> TERM_TYPE --> BOOL) call_vfree_in call_vfree_in_v -/
theorem call_vfree_in_v_thm :
    Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) call_vfree_in call_vfree_in_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro w y hw
  refine withAssert (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine withAssert (shapeTerm hw) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ (call_vfree_in x) _ _ _ y ?_ (lookupEval hw rfl)
  refine Eval_Arrow TERM_TYPE _ call_vfree_in _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval vfree_in_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> TERM_TYPE --> TERM_TYPE) call_variant call_variant_v -/
theorem call_variant_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE TERM_TYPE) call_variant call_variant_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro w y hw
  refine withAssert (shapeList shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine withAssert (shapeTerm hw) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ (call_variant x) _ _ _ y ?_ (lookupEval hw rfl)
  refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ call_variant _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval variant_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  (TYPE_TYPE --> LIST_TYPE STRING_TYPE) call_tyvars call_tyvars_v -/
theorem call_tyvars_v_thm :
    Arrow TYPE_TYPE (LIST_TYPE STRING_TYPE) call_tyvars call_tyvars_v := by
  intro x u hu
  apply closureEval
  refine withAssert (shapeTy hu) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TYPE_TYPE _ call_tyvars _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval tyvars_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> LIST_TYPE STRING_TYPE) call_type_vars_in_term call_type_vars_in_term_v -/
theorem call_type_vars_in_term_v_thm :
    Arrow TERM_TYPE (LIST_TYPE STRING_TYPE) call_type_vars_in_term call_type_vars_in_term_v := by
  intro x u hu
  apply closureEval
  refine withAssert (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ call_type_vars_in_term _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval type_vars_in_term_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE) --> TYPE_TYPE --> TYPE_TYPE) call_type_subst call_type_subst_v -/
theorem call_type_subst_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)) (Arrow TYPE_TYPE TYPE_TYPE)
      call_type_subst call_type_subst_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro w y hw
  refine withAssert (shapeList shapeTyPair hu) ?_ ?_ ?_ <;> try rfl
  refine withAssert (shapeTy hw) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TYPE_TYPE _ (call_type_subst x) _ _ _ y ?_ (lookupEval hw rfl)
  refine Eval_Arrow (LIST_TYPE (PAIR_TYPE TYPE_TYPE TYPE_TYPE)) _ call_type_subst _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval type_subst_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) call_type_of call_type_of_v -/
theorem call_type_of_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD TYPE_TYPE HOL_EXN_TYPE) call_type_of call_type_of_v := by
  apply monadicClosure
  intro x u hu st
  refine withAssertM (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine EvalM_ArrowM False _ st _ TERM_TYPE _ call_type_of _ _ x ?_ ?_
  · apply Eval_IMP_PURE
    exact lookupEval (type_of_v_thm p) rfl
  · apply Eval_IMP_PURE
    exact lookupEval hu rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE INT)) (MONAD UNIT_TYPE HOL_EXN_TYPE) call_new_type call_new_type_v -/
theorem call_new_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE INT)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
      call_new_type call_new_type_v := c_call_new_type_v p

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE TERM_TYPE --> TERM_TYPE --> BOOL) call_freesin call_freesin_v -/
theorem call_freesin_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE BOOL) call_freesin call_freesin_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro w y hw
  refine withAssert (shapeList shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine withAssert (shapeTerm hw) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ (call_freesin x) _ _ _ y ?_ (lookupEval hw rfl)
  refine Eval_Arrow (LIST_TYPE TERM_TYPE) _ call_freesin _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval freesin_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> LIST_TYPE TERM_TYPE) call_frees call_frees_v -/
theorem call_frees_v_thm :
    Arrow TERM_TYPE (LIST_TYPE TERM_TYPE) call_frees call_frees_v := by
  intro x u hu
  apply closureEval
  refine withAssert (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ call_frees _ _ _ x ?_ (lookupEval hu rfl)
  exact lookupEval frees_v_thm rfl

/- HOL4: hypotheses: none
conclusion:
  TYPE_TYPE bty bty_v -/
theorem bty_v_thm :
    TYPE_TYPE holKernel.bty bty_v := by
  rfl

/- HOL4: hypotheses: none
conclusion:
  TYPE_TYPE bool_ty bool_ty_v -/
theorem bool_ty_v_thm :
    TYPE_TYPE holKernel.bool_ty bool_ty_v := by
  rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) BETA beta_v -/
theorem beta_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.BETA beta_v := c_beta_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE UNIT_TYPE) (MONAD (LIST_TYPE THM_TYPE) HOL_EXN_TYPE) axioms axioms_v -/
theorem axioms_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE UNIT_TYPE) (MONAD (LIST_TYPE THM_TYPE) HOL_EXN_TYPE)
      holKernel.axioms axioms_v := by
  apply monadicClosure
  rintro ⟨⟩ w hw st
  change w = Conv none [] at hw
  subst w
  intro s hs
  simp only [unitMatch]
  exact get_the_axioms_thm _ False st p (by rw [lookup_eq]; rfl) s hs

/- HOL4: hypotheses: none
conclusion:
  TYPE_TYPE aty aty_v -/
theorem aty_v_thm :
    TYPE_TYPE holKernel.aty aty_v := by
  rfl

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) ASSUME assume_v -/
theorem assume_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) holKernel.ASSUME assume_v := c_assume_v p

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  ArrowP F (HOL_STORE,p) (PURE a) (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE a b))) (MONAD b HOL_EXN_TYPE)) assoc
  assoc_v -/
theorem assoc_v_thm {α β φ : Type} [Nonempty α] [Nonempty β] [Nonempty φ]
    (a : α → v → Prop) (b : β → v → Prop) (p : ffi_proj φ) :
    EqualityType a →
    ArrowP False (HOL_STORE, p) (PURE a)
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE a b))) (MONAD b HOL_EXN_TYPE))
      holKernel.assoc assoc_v := c_assoc_v p a b

/- HOL4: hypotheses:
  * EqualityType a
conclusion:
  (LIST_TYPE (PAIR_TYPE a a) --> a --> a --> BOOL) alphavars alphavars_v -/
theorem alphavars_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE (PAIR_TYPE a a)) (Arrow a (Arrow a BOOL)) holKernel.alphavars alphavars_v := c_alphavars_v a

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE) add_type add_type_v -/
theorem add_type_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE STRING_TYPE NUM)) (MONAD UNIT_TYPE HOL_EXN_TYPE)
      holKernel.add_type add_type_v := c_add_type_v p

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE UPDATE_TYPE) (MONAD UNIT_TYPE HOL_EXN_TYPE) add_def add_def_v -/
theorem add_def_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE UPDATE_TYPE) (MONAD UNIT_TYPE HOL_EXN_TYPE) holKernel.add_def add_def_v := by
  apply monadicClosure
  intro x u hu st
  unfold holKernel.add_def
  refine EvalM_bind _ _ _ _ _ (LIST_TYPE UPDATE_TYPE) _ _ _ _ _ _ True (fun _ => True)
    ⟨fun _ => get_the_context_thm _ False st p (by rw [lookup_eq]; rfl), ?_⟩ ⟨trivial,fun _ _ => trivial⟩
  intro l z hz _
  apply set_the_context_thm
  · rw [lookup_eq]; rfl
  · exact trivial
  · refine fromEval (w := Conv (some (TypeStamp (mlit "::") 1 1)) [u,z]) ⟨u,z,rfl,hu,hz⟩ ?_
    intro s
    apply ctor2 <;> first
      | rfl
      | change do_con_check constructors _ _; simp [do_con_check,findCons]
      | change build_conv constructors _ _ = _; simp [build_conv,findCons]

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE))) (MONAD UNIT_TYPE HOL_EXN_TYPE) add_constants
  add_constants_v -/
theorem add_constants_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)))
          (MONAD UNIT_TYPE HOL_EXN_TYPE)
      holKernel.add_constants add_constants_v := c_add_constants_v p

/- HOL4: hypotheses: none
conclusion:
  (TERM_TYPE --> TERM_TYPE --> BOOL) aconv aconv_v -/
theorem aconv_v_thm :
    Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holKernel.aconv aconv_v := by
  intro x u hu
  apply closureEval
  apply Eval_Fun
  intro z y hz
  refine withAssert (shapeTerm hu) ?_ ?_ ?_ <;> try rfl
  refine withAssert (shapeTerm hz) ?_ ?_ ?_ <;> try rfl
  refine Eval_Arrow TERM_TYPE _ (holKernel.aconv x) _ _ _ y ?_ (lookupEval hz rfl)
  refine Eval_Arrow TERM_TYPE _ holKernel.aconv _ _ _ x ?_ (lookupEval hu rfl)
  refine Eval_Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) _ holKernel.raconv _ _ _ []
    (lookupEval raconv_v_thm rfl) ?_
  exact fromEval rfl (fun s => evalNil s _ rfl)

/- HOL4: hypotheses: none
conclusion:
  ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) ABS abs_v -/
theorem abs_1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE))
      holKernel.ABS abs_v := c_abs_1_v p

end ml_hol_kernel_funsProg
