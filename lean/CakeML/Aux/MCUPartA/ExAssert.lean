/-
  Auxiliary (certificates of the translated programs, part A): the monadic example with shape assertions.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.AssertShapeProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog assert_shapeProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalM_pure_seq)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type} {ro : Prop} {p : ffi_proj φ} {env : sem_env v} {st : Unit}
  {H : (Unit → hprop) × ffi_proj φ}

theorem as_raise {ctor : «namespace».id modN conN} (e1 : HOL.string) (e : exp) (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4)) (he : Eval env e (LIST_TYPE CHAR e1)) :
    EvalM ro env st (Raise (Con (some ctor) [e])) (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  raise1M (x := .Fail e1) (fun w hw => ⟨w, rfl, hw⟩) rfl hc he

theorem as_handle {ctor : «namespace».id modN conN} {names : List mlstring} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 : M Unit α state_exn} {x2 : HOL.string → M Unit α state_exn} {a1 : Prop} {a2 : Unit → HOL.string → Prop}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 1)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ t e1 w, LIST_TYPE CHAR e1 w → a2 t e1 →
      EvalM ro (ml_monad_translator.write_list names [w] env) t exp2 (MONAD a STATE_EXN_TYPE (x2 e1)) H)
    (h3 : ∀ t e1, a1 ∧ (x1 st = (M_failure (Fail e1), t) → a2 t e1)) :
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) names), exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  refine handle1M (mk := state_exn.Fail) (B := LIST_TYPE CHAR) (x2 := x2)
    (fun e => match e with | .Fail s => x2 s) (fun _ => rfl) ?_ ?_ (fun _ _ h => h) ?_ hd hl hc h1 h2 h3
  · intro s b t h; simp [handle_Fail, h]
  · intro s h
    unfold handle_Fail
    split
    · rename_i b t e; exact absurd e (h b t)
    · rfl
  · intro x w _ hn; cases x with | Fail s => exact absurd rfl (hn s)

theorem as_check (p : ffi_proj φ) :
    ArrowP ro (STATE_STORE, p) (PURE NUM)
      (ArrowM ro (STATE_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE INT STRING_TYPE))) (MONAD NUM STATE_EXN_TYPE))
      check_args check_args_v := by
  refine arrP2 fun n st xs => clE fun _ h1 => funMA fun _ h2 => ?_
  refine EvalM_pure_seq ro _ st _ NUM STATE_EXN_TYPE NUM _ _ _ _
    ⟨Eval_Assert _ _ _ n _ _ ⟨varE rfl h1, NUM_check_shape _ n⟩, ?_⟩
  refine EvalM_pure_seq ro _ st _ NUM STATE_EXN_TYPE (LIST_TYPE (PAIR_TYPE INT STRING_TYPE)) _ _ _ _
    ⟨Eval_Assert _ _ _ xs _ _ ⟨varE rfl h2, LIST_TYPE_check_shape _ _ _
      (PAIR_TYPE_check_shape _ _ _ _ _ (INT_check_shape _) (STRING_TYPE_check_shape _)) xs⟩, ?_⟩
  refine iteM (p := n = 0) (numEq (varE rfl h1) (litNum 0 (by decide))) (fun _ => ?_) (fun _ => retM (varE rfl h1))
  refine as_raise _ _ _ (consL rfl) (congrE (x := [HOL.CHR 122, HOL.CHR 101, HOL.CHR 114, HOL.CHR 111]) ?_ (by decide))
  exact consE rfl (charE _) (consE rfl (charE _) (consE rfl (charE _) (consE rfl (charE _) (nilE rfl))))

end Aux.MCUPartA
