import CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg
import CakeML.Aux.MCUPartB.GlobalCerts

open Classical
noncomputable section

namespace array_global_stateProg

open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase ml_monadBase
open ml_monad_translator (EvalM MONAD ArrowP ArrowM PURE write_list)

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test9 test9_v -/
theorem test9_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test9 test9_v := by
  exact _root_.Aux.MCUPartB.gTest9 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test8 test8_v -/
theorem test8_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test8 test8_v := by
  exact _root_.Aux.MCUPartB.gTest8 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test7 test7_v -/
theorem test7_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test7 test7_v := by
  exact _root_.Aux.MCUPartB.gTest7 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (ArrowM F (STATE_REFERENCES,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
  test6 test6_v -/
theorem test6_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM)
      (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
      test6 test6_v := by
  exact _root_.Aux.MCUPartB.gTest6 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (ArrowM F (STATE_REFERENCES,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
  test5 test5_v -/
theorem test5_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM)
      (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
      test5 test5_v := by
  exact _root_.Aux.MCUPartB.gTest5 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (ArrowM F (STATE_REFERENCES,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
  test4 test4_v -/
theorem test4_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM)
      (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))
      test4 test4_v := by
  exact _root_.Aux.MCUPartB.gTest4 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test3 test3_v -/
theorem test3_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test3 test3_v := by
  exact _root_.Aux.MCUPartB.gTest3 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test2 test2_v -/
theorem test2_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test2 test2_v := by
  exact _root_.Aux.MCUPartB.gTest2 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test1 test1_v -/
theorem test1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test1 test1_v := by
  exact _root_.Aux.MCUPartB.gTest1 p

/- HOL4: ⊢ ArrowP F (STATE_REFERENCES,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test10 test10_v -/
theorem test10_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test10 test10_v := by
  exact _root_.Aux.MCUPartB.gTest10 p

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «ref2») = SOME ref2 ⇒
  CONTAINER T ⇒
  Eval env exp (INT x) ⇒
  EvalM ro env st (App Opassign [Var (Short «ref2»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref2 x))
    (STATE_REFERENCES,p) -/
theorem set_ref2_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (x : Int) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "ref2")) = some ref2 →
      CONTAINER True →
      Eval env exp (INT x) →
      EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "ref2")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref2 x))
      (STATE_REFERENCES, p) := by
  intro x exp env hv _ hx
  exact _root_.Aux.MCUPartB.refSet (get := state_references.ref2)
    (set := fun x s => {s with ref2 := x}) _root_.Aux.MCUPartB.at1 (by intros; rfl) (by intros; rfl) hv hx

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «ref1») = SOME ref1 ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «ref1»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref1 x))
    (STATE_REFERENCES,p) -/
theorem set_ref1_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "ref1")) = some ref1 →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "ref1")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref1 x))
      (STATE_REFERENCES, p) := by
  intro x exp env hv _ hx
  exact _root_.Aux.MCUPartB.refSet (get := state_references.ref1)
    (set := fun x s => {s with ref1 := x}) _root_.Aux.MCUPartB.at0 (by intros; rfl) (by intros; rfl) hv hx

/- HOL4: ⊢ INT ref_init_ref2 ref_init_ref2_v -/
theorem ref_init_ref2_v_thm :
    INT ref_init_ref2 ref_init_ref2_v := by exact rfl

/- HOL4: ⊢ NUM ref_init_ref1 ref_init_ref1_v -/
theorem ref_init_ref1_v_thm :
    NUM ref_init_ref1 ref_init_ref1_v := by exact rfl

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbits») = SOME rarray_init_rbits_ref,
 Eval env nexp (NUM n),
 Eval env xexp (BOOL x)]
⊢ EvalM ro env st (App Aw8updateBit [App Opderef [Var (Short «rbits»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbits n x)) (STATE_REFERENCES,p) -/
theorem rbits_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Prop) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbits")) = some rarray_init_rbits_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (BOOL x) →
    EvalM ro env st (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbits n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.rbitUpd _root_.Aux.MCUPartB.at5 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbits») = SOME rarray_init_rbits_ref]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8subBit [App Opderef [Var (Short «rbits»)]; nexp]) (MONAD BOOL STATE_EXN_TYPE (rbits_sub n))
  (STATE_REFERENCES,p) -/
theorem rbits_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbits")) = some rarray_init_rbits_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], nexp])
      (MONAD BOOL STATE_EXN_TYPE (rbits_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.rbitSub _root_.Aux.MCUPartB.at5 rfl hc hv hn

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «rbits») = SOME rarray_init_rbits_ref ⇒
  EvalM ro env st (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [App Opderef [Var (Short «rbits»)]]])
    (MONAD NUM STATE_EXN_TYPE rbits_length) (STATE_REFERENCES,p) -/
theorem rbits_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "rbits")) = some rarray_init_rbits_ref →
      EvalM ro env st (ast.App (Arith ast.Mul IntT) [ast.Lit (IntLit 8), ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]])
      (MONAD NUM STATE_EXN_TYPE rbits_length)
      (STATE_REFERENCES, p) := by
  intro env hv
  exact _root_.Aux.MCUPartB.rbitLen _root_.Aux.MCUPartB.at5 hv

/- HOL4: [nsLookup env.v (Short «rbits») = SOME rarray_init_rbits_ref]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Opassign [Var (Short «rbits»); App Aw8alloc [nexp; Lit (Word8 0w)]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbits n)) (STATE_REFERENCES,p) -/
theorem rbits_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    nsLookup env.v (Short (mlit "rbits")) = some rarray_init_rbits_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rbits")), ast.App Aw8alloc [nexp, ast.Lit (ast.Word8 0)]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbits n))
      (STATE_REFERENCES, p) := by
  intro hv hn
  exact _root_.Aux.MCUPartB.rbitAlloc _root_.Aux.MCUPartB.at5 (by intros; rfl) (by intros; rfl) hv hn

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbarray») = SOME rarray_init_rbarray_ref,
 Eval env nexp (NUM n),
 Eval env xexp (WORD8 x)]
⊢ EvalM ro env st (App Aw8update [App Opderef [Var (Short «rbarray»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbarray n x)) (STATE_REFERENCES,p) -/
theorem rbarray_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbarray")) = some rarray_init_rbarray_ref →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbarray n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.rbUpd _root_.Aux.MCUPartB.at4 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbarray») = SOME rarray_init_rbarray_ref]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8sub [App Opderef [Var (Short «rbarray»)]; nexp]) (MONAD WORD8 STATE_EXN_TYPE (rbarray_sub n))
  (STATE_REFERENCES,p) -/
theorem rbarray_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbarray")) = some rarray_init_rbarray_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], nexp])
      (MONAD (WORD (α := Fin 8)) STATE_EXN_TYPE (rbarray_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.rbSub _root_.Aux.MCUPartB.at4 rfl hc hv hn

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «rbarray») = SOME rarray_init_rbarray_ref ⇒
  EvalM ro env st (App Aw8length [App Opderef [Var (Short «rbarray»)]]) (MONAD NUM STATE_EXN_TYPE rbarray_length)
    (STATE_REFERENCES,p) -/
theorem rbarray_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "rbarray")) = some rarray_init_rbarray_ref →
      EvalM ro env st (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]])
      (MONAD NUM STATE_EXN_TYPE rbarray_length)
      (STATE_REFERENCES, p) := by
  intro env hv
  exact _root_.Aux.MCUPartB.rbLen _root_.Aux.MCUPartB.at4 hv

/- HOL4: [nsLookup env.v (Short «rbarray») = SOME rarray_init_rbarray_ref]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (WORD8 x) ⇒
EvalM ro env st (App Opassign [Var (Short «rbarray»); App Aw8alloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbarray n x)) (STATE_REFERENCES,p) -/
theorem rbarray_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    nsLookup env.v (Short (mlit "rbarray")) = some rarray_init_rbarray_ref →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rbarray")), ast.App Aw8alloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbarray n x))
      (STATE_REFERENCES, p) := by
  intro hv hn hx
  exact _root_.Aux.MCUPartB.rbAlloc _root_.Aux.MCUPartB.at4 (by intros; rfl) (by intros; rfl) hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray2») = SOME rarray_init_rarray2_ref,
 Eval env nexp (NUM n),
 Eval env xexp (INT x)]
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «rarray2»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray2 n x)) (STATE_REFERENCES,p) -/
theorem rarray2_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray2")) = some rarray_init_rarray2_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray2 n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.rUpd _root_.Aux.MCUPartB.at3 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray2») = SOME rarray_init_rarray2_ref]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «rarray2»)]; nexp]) (MONAD INT STATE_EXN_TYPE (rarray2_sub n))
  (STATE_REFERENCES,p) -/
theorem rarray2_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray2")) = some rarray_init_rarray2_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], nexp])
      (MONAD INT STATE_EXN_TYPE (rarray2_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.rSub _root_.Aux.MCUPartB.at3 rfl hc hv hn

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «rarray2») = SOME rarray_init_rarray2_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «rarray2»)]]) (MONAD NUM STATE_EXN_TYPE rarray2_length)
    (STATE_REFERENCES,p) -/
theorem rarray2_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "rarray2")) = some rarray_init_rarray2_ref →
      EvalM ro env st (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray2"))]])
      (MONAD NUM STATE_EXN_TYPE rarray2_length)
      (STATE_REFERENCES, p) := by
  intro _ env hv
  exact _root_.Aux.MCUPartB.rLen _root_.Aux.MCUPartB.at3 hv

/- HOL4: [nsLookup env.v (Short «rarray2») = SOME rarray_init_rarray2_ref]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (INT x) ⇒
EvalM ro env st (App Opassign [Var (Short «rarray2»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray2 n x)) (STATE_REFERENCES,p) -/
theorem rarray2_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    nsLookup env.v (Short (mlit "rarray2")) = some rarray_init_rarray2_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rarray2")), ast.App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray2 n x))
      (STATE_REFERENCES, p) := by
  intro hv hn hx
  exact _root_.Aux.MCUPartB.rAlloc (get := state_references.rarray2)
    (set := fun x s => {s with rarray2 := x}) _root_.Aux.MCUPartB.at3 (by intros; rfl) (by intros; rfl) hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray1») = SOME rarray_init_rarray1_ref,
 Eval env nexp (NUM n),
 Eval env xexp (NUM x)]
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «rarray1»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray1 n x)) (STATE_REFERENCES,p) -/
theorem rarray1_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray1")) = some rarray_init_rarray1_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray1 n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.rUpd _root_.Aux.MCUPartB.at2 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray1») = SOME rarray_init_rarray1_ref]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «rarray1»)]; nexp]) (MONAD NUM STATE_EXN_TYPE (rarray1_sub n))
  (STATE_REFERENCES,p) -/
theorem rarray1_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray1")) = some rarray_init_rarray1_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], nexp])
      (MONAD NUM STATE_EXN_TYPE (rarray1_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.rSub _root_.Aux.MCUPartB.at2 rfl hc hv hn

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «rarray1») = SOME rarray_init_rarray1_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «rarray1»)]]) (MONAD NUM STATE_EXN_TYPE rarray1_length)
    (STATE_REFERENCES,p) -/
theorem rarray1_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "rarray1")) = some rarray_init_rarray1_ref →
      EvalM ro env st (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray1"))]])
      (MONAD NUM STATE_EXN_TYPE rarray1_length)
      (STATE_REFERENCES, p) := by
  intro _ env hv
  exact _root_.Aux.MCUPartB.rLen _root_.Aux.MCUPartB.at2 hv

/- HOL4: [nsLookup env.v (Short «rarray1») = SOME rarray_init_rarray1_ref]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (NUM x) ⇒
EvalM ro env st (App Opassign [Var (Short «rarray1»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray1 n x)) (STATE_REFERENCES,p) -/
theorem rarray1_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    nsLookup env.v (Short (mlit "rarray1")) = some rarray_init_rarray1_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rarray1")), ast.App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray1 n x))
      (STATE_REFERENCES, p) := by
  intro hv hn hx
  exact _root_.Aux.MCUPartB.rAlloc (get := state_references.rarray1)
    (set := fun x s => {s with rarray1 := x}) _root_.Aux.MCUPartB.at2 (by intros; rfl) (by intros; rfl) hv hn hx

/- HOL4: ⊢ BITS_BYTES init_fbits fbits_v -/
theorem init_fbits_v_thm :
    BITS_BYTES init_fbits fbits_v := by
  exact (bytes_to_bits_REPLICATE 3).symm

/- HOL4: ⊢ init_fbarray = fbarray_v -/
theorem init_fbarray_v_thm :
    init_fbarray = fbarray_v := by rfl

/- HOL4: ⊢ LIST_REL INT init_farray2 farray2_v -/
theorem init_farray2_v_thm :
    LIST_REL INT init_farray2 farray2_v := by
  exact _root_.Aux.M6PartA.replicateRel (T := INT) rfl 7

/- HOL4: ⊢ LIST_REL NUM init_farray1 farray1_v -/
theorem init_farray1_v_thm :
    LIST_REL NUM init_farray1 farray1_v := by
  exact _root_.Aux.M6PartA.replicateRel (T := NUM) rfl 12

/- HOL4: ⊢ nsLookup env.v (Short «ref2») = SOME ref2 ⇒
EvalM ro env st (App Opderef [Var (Short «ref2»)]) (MONAD INT STATE_EXN_TYPE get_ref2) (STATE_REFERENCES,p) -/
theorem get_ref2_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "ref2")) = some ref2 →
    EvalM ro env st (ast.App Opderef [ast.Var (Short (mlit "ref2"))])
      (MONAD INT STATE_EXN_TYPE get_ref2)
      (STATE_REFERENCES, p) := by
  intro hv
  exact _root_.Aux.MCUPartB.refGet _root_.Aux.MCUPartB.at1 hv

/- HOL4: ⊢ nsLookup env.v (Short «ref1») = SOME ref1 ⇒
EvalM ro env st (App Opderef [Var (Short «ref1»)]) (MONAD NUM STATE_EXN_TYPE get_ref1) (STATE_REFERENCES,p) -/
theorem get_ref1_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "ref1")) = some ref1 →
    EvalM ro env st (ast.App Opderef [ast.Var (Short (mlit "ref1"))])
      (MONAD NUM STATE_EXN_TYPE get_ref1)
      (STATE_REFERENCES, p) := by
  intro hv
  exact _root_.Aux.MCUPartB.refGet _root_.Aux.MCUPartB.at0 hv

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbits») = SOME fbits_loc,
 Eval env nexp (NUM n),
 Eval env xexp (BOOL x)]
⊢ EvalM ro env st (App Aw8updateBit [Var (Short «fbits»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbits n x))
  (STATE_REFERENCES,p) -/
theorem fbits_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Prop) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbits")) = some fbits_loc →
    Eval env nexp (NUM n) →
    Eval env xexp (BOOL x) →
    EvalM ro env st (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbits n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.bitUpd _root_.Aux.MCUPartB.at9 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbits») = SOME fbits_loc]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8subBit [Var (Short «fbits»); nexp]) (MONAD BOOL STATE_EXN_TYPE (fbits_sub n))
  (STATE_REFERENCES,p) -/
theorem fbits_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbits")) = some fbits_loc →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), nexp])
      (MONAD BOOL STATE_EXN_TYPE (fbits_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.bitSub _root_.Aux.MCUPartB.at9 rfl hc hv hn

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «fbits») = SOME fbits_loc ⇒
  EvalM ro env st (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [Var (Short «fbits»)]])
    (MONAD NUM STATE_EXN_TYPE fbits_length) (STATE_REFERENCES,p) -/
theorem fbits_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "fbits")) = some fbits_loc →
      EvalM ro env st (ast.App (Arith ast.Mul IntT) [ast.Lit (IntLit 8), ast.App Aw8length [ast.Var (Short (mlit "fbits"))]])
      (MONAD NUM STATE_EXN_TYPE fbits_length)
      (STATE_REFERENCES, p) := by
  intro env hv
  exact _root_.Aux.MCUPartB.bitLen _root_.Aux.MCUPartB.at9 hv

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbarray») = SOME fbarray_loc,
 Eval env nexp (NUM n),
 Eval env xexp (WORD8 x)]
⊢ EvalM ro env st (App Aw8update [Var (Short «fbarray»); nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbarray n x)) (STATE_REFERENCES,p) -/
theorem fbarray_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbarray")) = some fbarray_loc →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbarray n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.bUpd _root_.Aux.MCUPartB.at8 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbarray») = SOME fbarray_loc]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8sub [Var (Short «fbarray»); nexp]) (MONAD WORD8 STATE_EXN_TYPE (fbarray_sub n))
  (STATE_REFERENCES,p) -/
theorem fbarray_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbarray")) = some fbarray_loc →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), nexp])
      (MONAD (WORD (α := Fin 8)) STATE_EXN_TYPE (fbarray_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.bSub _root_.Aux.MCUPartB.at8 rfl hc hv hn

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «fbarray») = SOME fbarray_loc ⇒
  EvalM ro env st (App Aw8length [Var (Short «fbarray»)]) (MONAD NUM STATE_EXN_TYPE fbarray_length) (STATE_REFERENCES,p) -/
theorem fbarray_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "fbarray")) = some fbarray_loc →
      EvalM ro env st (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))])
      (MONAD NUM STATE_EXN_TYPE fbarray_length)
      (STATE_REFERENCES, p) := by
  intro env hv
  exact _root_.Aux.MCUPartB.bLen _root_.Aux.MCUPartB.at8 hv

/- HOL4: ⊢ BOOL farray_init_fbits farray_init_fbits_v -/
theorem farray_init_fbits_v_thm :
    BOOL farray_init_fbits farray_init_fbits_v := by exact rfl

/- HOL4: ⊢ WORD8 farray_init_fbarray farray_init_fbarray_v -/
theorem farray_init_fbarray_v_thm :
    (WORD (α := Fin 8)) farray_init_fbarray farray_init_fbarray_v := by
  exact ⟨by rw [_root_.Aux.dimindex_8]; decide, rfl⟩

/- HOL4: ⊢ INT farray_init_farray2 farray_init_farray2_v -/
theorem farray_init_farray2_v_thm :
    INT farray_init_farray2 farray_init_farray2_v := by exact rfl

/- HOL4: ⊢ NUM farray_init_farray1 farray_init_farray1_v -/
theorem farray_init_farray1_v_thm :
    NUM farray_init_farray1 farray_init_farray1_v := by exact rfl

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray2») = SOME farray2_loc,
 Eval env nexp (NUM n),
 Eval env xexp (INT x)]
⊢ EvalM ro env st (App Aupdate [Var (Short «farray2»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray2 n x))
  (STATE_REFERENCES,p) -/
theorem farray2_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray2")) = some farray2_loc →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Aupdate [ast.Var (Short (mlit "farray2")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray2 n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.fUpd _root_.Aux.MCUPartB.at7 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray2») = SOME farray2_loc]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [Var (Short «farray2»); nexp]) (MONAD INT STATE_EXN_TYPE (farray2_sub n)) (STATE_REFERENCES,p) -/
theorem farray2_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray2")) = some farray2_loc →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.Var (Short (mlit "farray2")), nexp])
      (MONAD INT STATE_EXN_TYPE (farray2_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.fSub _root_.Aux.MCUPartB.at7 rfl hc hv hn

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «farray2») = SOME farray2_loc ⇒
  EvalM ro env st (App Alength [Var (Short «farray2»)]) (MONAD NUM STATE_EXN_TYPE farray2_length) (STATE_REFERENCES,p) -/
theorem farray2_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "farray2")) = some farray2_loc →
      EvalM ro env st (ast.App Alength [ast.Var (Short (mlit "farray2"))])
      (MONAD NUM STATE_EXN_TYPE farray2_length)
      (STATE_REFERENCES, p) := by
  intro _ env hv
  exact _root_.Aux.MCUPartB.fLen _root_.Aux.MCUPartB.at7 hv

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray1») = SOME farray1_loc,
 Eval env nexp (NUM n),
 Eval env xexp (NUM x)]
⊢ EvalM ro env st (App Aupdate [Var (Short «farray1»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray1 n x))
  (STATE_REFERENCES,p) -/
theorem farray1_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray1")) = some farray1_loc →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Aupdate [ast.Var (Short (mlit "farray1")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray1 n x))
      (STATE_REFERENCES, p) := by
  intro hc hv hn hx
  exact _root_.Aux.MCUPartB.fUpd _root_.Aux.MCUPartB.at6 rfl (by intros; rfl) (by intros; rfl) hc hv hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray1») = SOME farray1_loc]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [Var (Short «farray1»); nexp]) (MONAD NUM STATE_EXN_TYPE (farray1_sub n)) (STATE_REFERENCES,p) -/
theorem farray1_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray1")) = some farray1_loc →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.Var (Short (mlit "farray1")), nexp])
      (MONAD NUM STATE_EXN_TYPE (farray1_sub n))
      (STATE_REFERENCES, p) := by
  intro hc hv hn
  exact _root_.Aux.MCUPartB.fSub _root_.Aux.MCUPartB.at6 rfl hc hv hn

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «farray1») = SOME farray1_loc ⇒
  EvalM ro env st (App Alength [Var (Short «farray1»)]) (MONAD NUM STATE_EXN_TYPE farray1_length) (STATE_REFERENCES,p) -/
theorem farray1_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "farray1")) = some farray1_loc →
      EvalM ro env st (ast.App Alength [ast.Var (Short (mlit "farray1"))])
      (MONAD NUM STATE_EXN_TYPE farray1_length)
      (STATE_REFERENCES, p) := by
  intro _ env hv
  exact _root_.Aux.MCUPartB.fLen _root_.Aux.MCUPartB.at6 hv

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%array_global_stateProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%array_global_stateProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Subscript_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_references) :
    ∀ (a : α → v → Prop)
        (H : (state_references → hprop) × ffi_proj δ),
      lookup_cons Subscript_name env = some (0, ExnStamp 3) →
      EvalM ro env st (ast.Raise (ast.Con (some Subscript_name) []))
        (MONAD a STATE_EXN_TYPE raise_Subscript) H := by
  intro a H hc
  exact _root_.Aux.MCUPartB.gRaiseSubscript hc

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%array_global_stateProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%array_global_stateProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_references) :
    ∀ (e1 : string) (_expr1 : ast.exp) (a : α → v → Prop)
        (H : (state_references → hprop) × ffi_proj δ),
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      EvalM ro env st (ast.Raise (ast.Con (some Fail_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (failwith e1)) H := by
  intro e1 _expr1 a H hc hx
  exact _root_.Aux.MCUPartB.gRaiseFail hc hx

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%array_global_stateProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%array_global_stateProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Subscript_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_references)
    (exp1 exp2 : ast.exp) (x1 : M state_references α state_exn)
    (x2 : M state_references α state_exn) (a1 : Prop)
    (a2 : state_references → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop)
        (H : (state_references → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      bind_names = [] →
      lookup_cons Subscript_name env = some (0, ExnStamp 3) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st', a2 st' → EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
      (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
      EvalM ro env st (ast.Handle exp1 [(ast.Pcon (some Subscript_name) [], exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by
  intro _ a H _ _ hc h1 h2 h3
  exact _root_.Aux.MCUPartB.gHandleSubscript hc h1 h2 h3

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%array_global_stateProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%array_global_stateProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_references)
    (exp1 exp2 : ast.exp) (x1 : M state_references α state_exn)
    (x2 : string → M state_references α state_exn) (a1 : Prop)
    (a2 : state_references → string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop)
        (H : (state_references → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
         LIST_TYPE CHAR e1 v1 →
         a2 st' e1 →
         EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
      EvalM ro env st
        (ast.Handle exp1 [(ast.Pcon (some Fail_name) (MAP (fun x => ast.Pvar x) bind_names), exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  intro names a H hd hl hc h1 h2 h3
  exact _root_.Aux.MCUPartB.gHandleFail hd hl hc h1 h2 h3

end array_global_stateProg
