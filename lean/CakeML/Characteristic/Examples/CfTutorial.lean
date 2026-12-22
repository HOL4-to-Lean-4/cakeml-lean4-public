-- Translation of CakeML `characteristic/examples/cf_tutorialScript.sml` (milestone 7).
import CakeML.Basis.BasisProg
import CakeML.Characteristic.CfMain
import CakeML.Aux.M7PartC.Bytes

noncomputable section
open Classical
namespace cf_tutorial
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open basisProg
set_option maxRecDepth 8192

/- HOL4: length_v =
  Recclosure (merge_env basisProg_env_9 init_env)
    [(«length»,«l»,
      Mat (Var (Short «l»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «xs»],
          Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «xs»)])
            (App Opapp [App Opapp [Var (Short «+»); Var (Short « v0»)]; Lit (IntLit 1)]))])] «length» -/
def length_v : v :=
  Recclosure (merge_env basisProg_env_9 init_env) [((mlit "length"), (mlit "l"), ast.Mat (ast.Var (Short (mlit "l"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "x"), ast.Pvar (mlit "xs")], ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "xs"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 1)]))])] (mlit "length")
/- HOL4: cf_tutorial_env = write «length» length_v basisProg_env_9 -/
def cf_tutorial_env : sem_env v :=
  write (mlit "length") length_v basisProg_env_9
/- HOL4: fromList_v =
  Recclosure (merge_env cf_tutorial_env init_env)
    [(«fromList»,«ls»,
      Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «ls»)])
           (Let (SOME «a»)
              (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v0»)]; Var (Short « v1»)])
              (Letrec
                 [(«f»,«ls»,
                   Fun «i»
                     (Mat (Var (Short «ls»))
                        [(Pcon (SOME (Short «[]»)) [],Var (Short «a»));
                         (Pcon (SOME (Short «::»)) [Pvar «h»; Pvar «t»],
                          Let NONE
                            (App Opapp
                               [App Opapp
                                  [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «a»)];
                                   Var (Short «i»)]; Var (Short «h»)])
                            (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                               (App Opapp [App Opapp [Var (Short «f»); Var (Short «t»)]; Var (Short « v2»)])))]))]
                 (App Opapp [App Opapp [Var (Short «f»); Var (Short «ls»)]; Lit (IntLit 0)])))))] «fromList» -/
def fromList_v : v :=
  Recclosure (merge_env cf_tutorial_env init_env) [((mlit "fromList"), (mlit "ls"), ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "ls"))]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Letrec [((mlit "f"), (mlit "ls"), ast.Fun (mlit "i") (ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "a"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "h"), ast.Pvar (mlit "t")], ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "h"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "t"))], ast.Var (Short (mlit " v2"))])))]))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "ls"))], ast.Lit (ast.IntLit 0)])))))] (mlit "fromList")
/- HOL4: cf_tutorial_env_0 = write «fromList» fromList_v cf_tutorial_env -/
def cf_tutorial_env_0 : sem_env v :=
  write (mlit "fromList") fromList_v cf_tutorial_env

section SpecificationTheorems
open _root_.Aux.M7PartC
set_option autoImplicit false
open set_sep cfHeapsBase cfApp
open Word8Prog (WORD8)
variable {α φ : Type}

/- HOL4: !a l lv.
     LIST_TYPE a l lv ==>
     app (p:'ffi ffi_proj) length_v [lv]
       emp (POSTv v. & NUM (LENGTH l) v) -/
theorem list_length_spec (p : ffi_proj φ) : ∀ (a : α → v → Prop) l lv,
    LIST_TYPE a l lv →
    app p length_v [lv] emp (POSTv fun u => set_sep.cond (NUM l.length u)) := by
  intro A xs t hx
  have opplus : Arrow NUM (Arrow NUM NUM) (fun x y => x + y) mlbasicsProg.plus_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_NUM_ADD _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  rw [app]
  refine Arrow_IMP_app_basic p (LIST_TYPE A) NUM List.length length_v ?_ xs _ hx
  intro l
  induction l with
  | nil =>
    apply recur
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_NUM _ 0
  | cons y ys ih =>
    apply recur
    intro u hu
    obtain ⟨z,w,rfl,_,hw⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call ih rfl (variableEval hw rfl)) ?_
    intro n hn
    rw [List.length_cons]
    exact applyArg (call (opplus ys.length) rfl (variableEval hn rfl)) (Eval_Val_NUM _ 1)

/- HOL4: !l lv.
     LIST_TYPE WORD l lv ==>
     app (p:'ffi ffi_proj) fromList_v [lv]
       emp (POSTv av. W8ARRAY av l) -/
theorem bytearray_fromlist_spec (p : ffi_proj φ) : ∀ (l : List word8) lv,
    LIST_TYPE WORD8 l lv →
    app p fromList_v [lv] emp (POSTv fun av => W8ARRAY av l) := by
  intro l u hu
  apply hRec
  refine hBind (hPure (Eval_Arrow _ _ _ _ _ _ (0 : Int) (longEval byteFromInt rfl)
    (Eval_Val_INT _ 0))) ?_
  intro w hw
  refine hLet (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (list_length_spec p WORD8 l u hu)) ?_
  intro n
  by_cases hn : NUM l.length n
  case neg => exact fun _ _ _ _ h => (hn h.2).elim
  rw [show (set_sep.cond (NUM l.length n) : hprop) = emp from
    funext fun i => propext (and_iff_left hn)]
  refine hLet (hCall (a := ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))))
    (args := [ast.Var (Short (mlit " v0")),ast.Var (Short (mlit " v1"))])
    ((longLookup _ _ _).trans rfl) ?_
    (Word8ArrayProof.w8array_alloc_spec p _ n _ w ⟨hn,hw⟩)) ?_
  · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]; rfl
  intro av
  exact makeBytes l u hu _ av rfl rfl rfl rfl rfl rfl

end SpecificationTheorems

end cf_tutorial

