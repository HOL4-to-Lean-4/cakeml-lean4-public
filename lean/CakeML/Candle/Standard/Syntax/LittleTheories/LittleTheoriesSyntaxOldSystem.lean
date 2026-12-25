import CakeML.Candle.Standard.Syntax.LittleTheories.LittleTheoriesSyntax
import CakeML.Candle.Standard.Syntax.HolConservative

noncomputable section
open Classical
namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

/- HOL4: Definition db_esubst_ty_def:
  db_esubst_ty σ (dbVar x ty) = dbVar x (ty_esubst σ ty) ∧
  db_esubst_ty σ (dbBound n) = dbBound n ∧
  db_esubst_ty σ (dbConst x ty) = dbConst x (ty_esubst σ ty) ∧
  db_esubst_ty σ (dbComb t1 t2) = dbComb (db_esubst_ty σ t1) (db_esubst_ty σ t2) ∧
  db_esubst_ty σ (dbAbs ty t) = dbAbs (ty_esubst σ ty) (db_esubst_ty σ t) -/
def db_esubst_ty (σ : fmap mlstring (List mlstring × type) × α) : dbterm_t → dbterm_t
  | dbVar n t => dbVar n (ty_esubst σ t)
  | dbBound k => dbBound k
  | dbConst n t => dbConst n (ty_esubst σ t)
  | dbComb a b => dbComb (db_esubst_ty σ a) (db_esubst_ty σ b)
  | dbAbs t b => dbAbs (ty_esubst σ t) (db_esubst_ty σ b)



/- HOL4: Definition db_esubst_tm_def:
  db_esubst_tm σ (dbVar x ty) = dbVar x ty ∧
  db_esubst_tm σ (dbBound n) = dbBound n ∧
  db_esubst_tm σ (dbConst x ty) = (case FLOOKUP (SND σ) x of
                                    NONE => dbConst x ty
                                  | SOME (repl, decl_ty) =>
                                      case match_type (ty_esubst σ decl_ty) ty of
                                      | NONE => dbConst x ty
                                      | SOME tyin => dbINST tyin (db repl)) ∧
  db_esubst_tm σ (dbComb t1 t2) = dbComb (db_esubst_tm σ t1) (db_esubst_tm σ t2) ∧
  db_esubst_tm σ (dbAbs ty t) = dbAbs ty (db_esubst_tm σ t) -/
def db_esubst_tm (σ : ESub) : dbterm_t → dbterm_t
  | dbVar n t => dbVar n t
  | dbBound k => dbBound k
  | dbConst n t =>
    match FLOOKUP σ.2 n with
    | none => dbConst n t
    | some (r,d) =>
      match match_type (ty_esubst σ d) t with
      | none => dbConst n t
      | some i => dbINST i (db r)
  | dbComb a b => dbComb (db_esubst_tm σ a) (db_esubst_tm σ b)
  | dbAbs t b => dbAbs t (db_esubst_tm σ b)



/- HOL4: Definition db_esubst_def:
  db_esubst σ tm = db_esubst_tm σ (db_esubst_ty σ tm) -/
def db_esubst (σ : ESub) (t : dbterm_t) := db_esubst_tm σ (db_esubst_ty σ t)



/- HOL4: Definition vtys_ok_def:
  (vtys_ok (sig:SIG) (dbVar n ty) ⇔ type_ok (tysof sig) ty) ∧
  (vtys_ok sig (dbConst n ty) ⇔ type_ok (tysof sig) ty) ∧
  (vtys_ok sig (dbBound n) ⇔ T) ∧
  (vtys_ok sig (dbAbs v body) ⇔ type_ok (tysof sig) v ∧ vtys_ok sig body) ∧
  (vtys_ok sig (dbComb e1 e2) ⇔ vtys_ok sig e1 ∧ vtys_ok sig e2) -/
def vtys_ok (s : SIG) : dbterm_t → Prop
  | dbVar _ t | dbConst _ t => type_ok s.1 t
  | dbBound _ => True
  | dbAbs t b => type_ok s.1 t ∧ vtys_ok s b
  | dbComb a b => vtys_ok s a ∧ vtys_ok s b



/- HOL4: Definition dbconsts_ok_def:
  (dbconsts_ok (sig:SIG) (dbVar n ty) ⇔ T) ∧
  (dbconsts_ok sig (dbConst n ty) ⇔
     ∀d. FLOOKUP (tmsof sig) n = SOME d ⇒ is_instance d ty) ∧
  (dbconsts_ok sig (dbBound n) ⇔ T) ∧
  (dbconsts_ok sig (dbAbs v body) ⇔ dbconsts_ok sig body) ∧
  (dbconsts_ok sig (dbComb e1 e2) ⇔ dbconsts_ok sig e1 ∧ dbconsts_ok sig e2) -/
def dbconsts_ok (s : SIG) : dbterm_t → Prop
  | dbVar _ _ | dbBound _ => True
  | dbConst n t => ∀ d, FLOOKUP s.2 n = some d → is_instance d t
  | dbAbs _ b => dbconsts_ok s b
  | dbComb a b => dbconsts_ok s a ∧ dbconsts_ok s b



/- HOL4: Definition dbtyvars_def:
  dbtyvars (dbVar n ty) = tyvars ty ∧
  dbtyvars (dbConst n ty) = tyvars ty ∧
  dbtyvars (dbBound k) = [] ∧
  dbtyvars (dbComb t1 t2) = dbtyvars t1 ++ dbtyvars t2 ∧
  dbtyvars (dbAbs ty t) = tyvars ty ++ dbtyvars t -/
def dbtyvars : dbterm_t → List mlstring
  | dbVar _ t | dbConst _ t => tyvars t
  | dbBound _ => []
  | dbComb a b => dbtyvars a ++ dbtyvars b
  | dbAbs t b => tyvars t ++ dbtyvars b



/- HOL4: Definition FVL_def:
  FVL (Var n ty) = [(n, ty)] ∧
  FVL (Const n ty) = [] ∧
  FVL (Comb e1 e2) = FVL e1 ++ FVL e2 ∧
  FVL (Abs v body) = FILTER (λtm. ¬MEM tm (FVL v)) (FVL body) -/
def FVL : term → List (mlstring × type)
  | Var n t => [(n,t)]
  | Const _ _ => []
  | Comb a b => FVL a ++ FVL b
  | Abs v b => FILTER (fun t => ¬ MEM t (FVL v)) (FVL b)



/- HOL4: Definition alist_dedup_keys_def:
  alist_dedup_keys [] = [] ∧
  alist_dedup_keys ((v,k)::t) = (v,k)::FILTER (λ(v1,k1). k1 ≠ k) (alist_dedup_keys t) -/
def alist_dedup_keys : List (α × β) → List (α × β)
  | [] => []
  | (v,k)::l => (v,k)::FILTER (fun p => p.2 ≠ k) (alist_dedup_keys l)



/- HOL4: Definition esubst_ilist_def:
  esubst_ilist ilist σ avds tm =
  alist_dedup_keys $
  MAP (λ(n,ty).
         (esubst σ avds (REV_ASSOCD (Var n ty) ilist (Var n ty)),
          esubst σ avds (Var n ty)))
      (FVL tm) -/
def esubst_ilist (i : List (term × term)) (σ : ESub) (avds : List mlstring) (t : term) :=
  alist_dedup_keys (MAP (fun (n,u) =>
    (esubst σ avds (REV_ASSOCD (Var n u) i (Var n u)), esubst σ avds (Var n u))) (FVL t))



/- HOL4: Definition dbFVL_def:
  dbFVL (dbVar n ty) = [(n, ty)] ∧
  dbFVL (dbConst n ty) = [] ∧
  dbFVL (dbBound n) = [] ∧
  dbFVL (dbComb e1 e2) = dbFVL e1 ++ dbFVL e2 ∧
  dbFVL (dbAbs v body) = dbFVL body -/
def dbFVL : dbterm_t → List (mlstring × type)
  | dbVar n t => [(n,t)]
  | dbConst _ _ | dbBound _ => []
  | dbComb a b => dbFVL a ++ dbFVL b
  | dbAbs _ b => dbFVL b



/- HOL4: Definition dbFVs_def:
  dbFVs (dbVar n ty) = {(n, ty)} ∧
  dbFVs (dbConst n ty) = {} ∧
  dbFVs (dbBound n) = {} ∧
  dbFVs (dbComb e1 e2) = dbFVs e1 ∪ dbFVs e2 ∧
  dbFVs (dbAbs v body) = dbFVs body -/
def dbFVs : dbterm_t → set (mlstring × type)
  | dbVar n t => INSERT (n,t) EMPTY
  | dbConst _ _ | dbBound _ => EMPTY
  | dbComb a b => UNION (dbFVs a) (dbFVs b)
  | dbAbs _ b => dbFVs b



/- HOL4: Definition db_esubst_ilist_def:
  db_esubst_ilist ilist σ dbtm =
  alist_dedup_keys $
  MAP (λ(n,ty).
         (db_esubst σ (REV_ASSOCD (dbVar n ty) ilist (dbVar n ty)),
          db_esubst σ (dbVar n ty)))
      (dbFVL dbtm) -/
def db_esubst_ilist (i : List (dbterm_t × dbterm_t)) (σ : ESub) (t : dbterm_t) :=
  alist_dedup_keys (MAP (fun (n,u) =>
    (db_esubst σ (REV_ASSOCD (dbVar n u) i (dbVar n u)), db_esubst σ (dbVar n u))) (dbFVL t))



/- HOL4: Definition no_dbvar_collapse:
  no_dbvar_collapse σ tm ⇔
    ∀x ty1 ty2. dbVFREE_IN (dbVar x ty1) tm ∧ dbVFREE_IN (dbVar x ty2) tm ∧ ty1 ≠ ty2 ⇒
                ty_esubst σ ty1 ≠ ty_esubst σ ty2 -/
def no_dbvar_collapse (σ : fmap mlstring (List mlstring × type) × α) (t : dbterm_t) :=
  ∀ x a b, dbVFREE_IN (dbVar x a) t ∧ dbVFREE_IN (dbVar x b) t ∧ a ≠ b →
    ty_esubst σ a ≠ ty_esubst σ b



/- HOL4: Definition no_combined_collapse:
  no_combined_collapse σ ilist dbtm ⇔
    ∀x ty1 ty2.
      (dbVFREE_IN (dbVar x ty1) dbtm ∨ (∃v1. MEM (v1, dbVar x ty1) ilist)) ∧
      (∃v2. MEM (v2, dbVar x ty2) ilist) ∧
      ty1 ≠ ty2 ⇒
      ty_esubst σ ty1 ≠ ty_esubst σ ty2 -/
def no_combined_collapse (σ : fmap mlstring (List mlstring × type) × α)
    (i : List (β × dbterm_t)) (t : dbterm_t) :=
  ∀ x a b, (dbVFREE_IN (dbVar x a) t ∨ ∃ v, MEM (v,dbVar x a) i) ∧
    (∃ v, MEM (v,dbVar x b) i) ∧ a ≠ b → ty_esubst σ a ≠ ty_esubst σ b



/- HOL4: Datatype:
  subst_step = VStep ((term # term) list) | TStep ((type # type) list) -/
inductive subst_step where
  | VStep : List (term × term) → subst_step
  | TStep : List (type × type) → subst_step
  deriving Inhabited
export subst_step (VStep TStep)

/- HOL4: (∀a0 f f0. subst_step_CASE (VStep a0) f f0 = f a0) ∧ ∀a0 f f0. subst_step_CASE (TStep a0) f f0 = f0 a0 -/
def subst_step_CASE (x : subst_step)
    (f0 : List (term × term) → α)
    (f1 : List (type × type) → α) : α :=
  match x with
  | VStep x0 => f0 x0
  | TStep x0 => f1 x0

/- HOL4: (∀a. subst_step_ABS (subst_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ subst_step_REP (subst_step_ABS r) = r -/
opaque subst_step_bij : HOL.Aux.DatatypeBijection ((List (term × term)) ⊕ (List (type × type))) subst_step := {
  abs := fun
    | (Sum.inl (x0)) => VStep x0
    | (Sum.inr (x0)) => TStep x0
  rep := fun
    | VStep x0 => (Sum.inl (x0))
    | TStep x0 => (Sum.inr (x0))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by
    intro x
    rcases x with x|x
    · rfl
    rfl
}

/- HOL4: (∀a. subst_step_ABS (subst_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ subst_step_REP (subst_step_ABS r) = r -/
def subst_step_ABS := subst_step_bij.abs

/- HOL4: (∀a. subst_step_ABS (subst_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ subst_step_REP (subst_step_ABS r) = r -/
def subst_step_REP := subst_step_bij.rep

/- HOL4: subst_step_CONS = subst_step_ABS -/
def subst_step_CONS := subst_step_bij.abs
/- HOL4: (∀a0. subst_step_size (VStep a0) = 1 + list_size (pair_size term_size term_size) a0) ∧
  ∀a0. subst_step_size (TStep a0) = 1 + list_size (pair_size type_size type_size) a0 -/
def subst_step_size : subst_step → Nat
  | VStep i => 1 + list_size (pair_size term_size term_size) i
  | TStep i => 1 + list_size (pair_size type_size type_size) i



/- HOL4: Definition apply_steps_def:
  apply_steps [] c = c ∧
  apply_steps (VStep ilist :: rest) c = VSUBST ilist (apply_steps rest c) ∧
  apply_steps (TStep tyin :: rest) c = INST tyin (apply_steps rest c) -/
def apply_steps : List subst_step → term → term
  | [],t => t
  | VStep i::l,t => VSUBST i (apply_steps l t)
  | TStep i::l,t => INST i (apply_steps l t)



/- HOL4: Definition steps_ok_def:
  steps_ok sig [] = T ∧
  steps_ok sig (VStep ilist :: rest) =
    ((∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ∧
     steps_ok sig rest) ∧
  steps_ok sig (TStep tyin :: rest) =
    (EVERY (type_ok (FST sig)) (MAP FST tyin) ∧ steps_ok sig rest) -/
def steps_ok (s : SIG) : List subst_step → Prop
  | [] => True
  | VStep i::l => (∀ a b, MEM (b,a) i → ∃ x t, a = Var x t ∧ has_type b t ∧ term_ok s b) ∧ steps_ok s l
  | TStep i::l => EVERY (type_ok s.1) (MAP Prod.fst i) ∧ steps_ok s l



/- HOL4: Definition unique_varnames_def:
  unique_varnames tm ⇔
    ∀x ty1 ty2. VFREE_IN (Var x ty1) tm ∧ VFREE_IN (Var x ty2) tm ⇒ ty1 = ty2 -/
def unique_varnames (t : term) :=
  ∀ x a b, VFREE_IN (Var x a) t ∧ VFREE_IN (Var x b) t → a = b



/- HOL4: Definition pick_names_def:
  pick_names c avds [] = [] ∧
  pick_names c avds ((x,ty)::rest) =
    let n = NVARIANT x avds c in
    (Var n ty, Var x ty) :: pick_names c (n :: avds) rest -/
def pick_names (c : term) (avds : List mlstring) : List (mlstring × type) → List (term × term)
  | [] => []
  | (x,t)::l =>
    let n := NVARIANT x avds c
    (Var n t,Var x t)::pick_names c (n::avds) l



/- HOL4: Definition db_ok_def[simp]:
  db_ok k (dbVar x ty) = T ∧
  db_ok k (dbBound m) = (m < k) ∧
  db_ok k (dbConst x ty) = T ∧
  db_ok k (dbComb t1 t2) = (db_ok k t1 ∧ db_ok k t2) ∧
  db_ok k (dbAbs ty t) = db_ok (k+1) t -/
def db_ok (k : Nat) : dbterm_t → Prop
  | dbVar _ _ | dbConst _ _ => True
  | dbBound m => m < k
  | dbComb a b => db_ok k a ∧ db_ok k b
  | dbAbs _ b => db_ok (k+1) b



/- HOL4: Definition unbind_def[simp]:
  unbind val k (dbVar x ty) = dbVar x ty ∧
  unbind val k (dbBound m) = (if m = k then val else dbBound m) ∧
  unbind val k (dbConst x ty) = dbConst x ty ∧
  unbind val k (dbComb t1 t2) = dbComb (unbind val k t1) (unbind val k t2) ∧
  unbind val k (dbAbs ty t) = dbAbs ty (unbind val (k+1) t) -/
def unbind (v : dbterm_t) (k : Nat) : dbterm_t → dbterm_t
  | dbVar n t => dbVar n t
  | dbConst n t => dbConst n t
  | dbBound m => if m = k then v else dbBound m
  | dbComb a b => dbComb (unbind v k a) (unbind v k b)
  | dbAbs t b => dbAbs t (unbind v (k+1) b)

/- HOL4: esubst_ty σ avds (Var n ty) =
  Var n (ty_esubst σ ty) -/
theorem esubst_ty_var (σ : ESub) (avds : List mlstring) (n : mlstring) (ty : type) :
    esubst_ty σ avds (Var n ty) =
      Var n (ty_esubst σ ty) := by
  simp [esubst_ty, esubst_ty0, REV_ASSOCD]

/- HOL4: esubst_ty σ avds (Const n ty) =
  Const n (ty_esubst σ ty) -/
theorem esubst_ty_const (σ : ESub) (avds : List mlstring) (n : mlstring) (ty : type) :
    esubst_ty σ avds (Const n ty) =
      Const n (ty_esubst σ ty) := by
  simp [esubst_ty, esubst_ty0]

/- HOL4: REV_ASSOCD t2 σ d ≠ d ⇒
  ∃t1. MEM (t1, t2) σ ∧ t1 ≠ d -/
theorem REV_ASSOCD_NEQ_DEFAULT {α β : Type} (t2 : β) (σ : List (α × β)) (d : α) :
    REV_ASSOCD t2 σ d ≠ d →
      ∃ t1, MEM (t1, t2) σ ∧ t1 ≠ d := by
  intro h
  exact ⟨_, (REV_ASSOCD_MEM σ t2 d).resolve_right h, h⟩

/- HOL4: try m f = error e ⇔ ∃e1. m = error e1 ∧ f e1 = error e -/
theorem try_eq_error {α β γ : Type} (m : errorMonad.error α β) (f : β → errorMonad.error α γ)
    (e : γ) :
    littleTheoriesSyntax.try m f = errorMonad.error.error e ↔
      ∃ e1, m = errorMonad.error.error e1 ∧ f e1 = errorMonad.error.error e := by
  cases m <;> simp [littleTheoriesSyntax.try]

/- HOL4: try m f = return v ⇔ m = return v ∨ ∃e. m = error e ∧ f e = return v -/
theorem try_eq_return {α β γ : Type} (m : errorMonad.error α β) (f : β → errorMonad.error α γ)
    (v : α) :
    littleTheoriesSyntax.try m f = errorMonad.error.return v ↔
      m = errorMonad.error.return v ∨
      ∃ e, m = errorMonad.error.error e ∧ f e = errorMonad.error.return v := by
  cases m <;> simp [littleTheoriesSyntax.try]

/- HOL4: term_ok sig (REV_ASSOCD t1 env t2) ⇔
  (∃p t s. env = p ++ [(t, t1)] ++ s ∧ (∀e d. MEM (e, d) p ⇒ d ≠ t1)
           ∧ term_ok sig t)
  ∨ (∀e d. MEM (e, d) env ⇒ d ≠ t1) ∧ term_ok sig t2 -/
theorem term_ok_rev_assocd {α : Type} (sig : SIG) (t1 : α) (env : List (term × α)) (t2 : term) :
    term_ok sig (REV_ASSOCD t1 env t2) ↔
      (∃ p t s, env = p ++ [(t, t1)] ++ s ∧ (∀ e d, MEM (e, d) p → d ≠ t1)
               ∧ term_ok sig t)
      ∨ (∀ e d, MEM (e, d) env → d ≠ t1) ∧ term_ok sig t2 := by
  constructor
  · intro h
    induction env with
    | nil => exact .inr ⟨by simp [MEM],h⟩
    | cons p l ih =>
      rcases p with ⟨v,k⟩
      rw [REV_ASSOCD] at h
      by_cases e : k = t1
      · subst k
        exact .inl ⟨[],v,l,rfl,by simp [MEM],by simpa using h⟩
      · rcases ih (by simpa [e] using h) with ⟨a,b,c,rfl,g,q⟩|⟨g,q⟩
        · exact .inl ⟨(v,k)::a,b,c,rfl,by simp [MEM]; grind,q⟩
        · exact .inr ⟨by simp [MEM]; grind,q⟩
  · have skip : ∀ (a b : List (term × α)), (∀ e d, MEM (e,d) a → d ≠ t1) →
        REV_ASSOCD t1 (a ++ b) t2 = REV_ASSOCD t1 b t2 := by
      intro a b
      induction a with
      | nil => intro; rfl
      | cons p l ih =>
        intro g
        rw [List.cons_append,REV_ASSOCD,if_neg (g _ _ (.head _))]
        exact ih (fun e d m => g _ _ (.tail _ m))
    rintro (⟨a,b,c,rfl,g,q⟩|⟨g,q⟩)
    · rw [List.append_assoc,skip _ _ g]; simpa [REV_ASSOCD] using q
    · rw [← List.append_nil env,skip _ _ g]; exact q

/- HOL4: ∀n ty. Var n ty has_type ty -/
theorem has_type_var :
    ∀ n ty, has_type (Var n ty) ty := by
  exact fun _ _ => .var

/- HOL4: ∀n ty. Const n ty has_type ty -/
theorem has_type_const :
    ∀ n ty, has_type (Const n ty) ty := by
  exact fun _ _ => .const

/- HOL4: REV_ASSOCD x l d ≠ d ⇒ MEM (REV_ASSOCD x l d, x) l -/
theorem rev_assocd_neq_mem {α β : Type} (x : β) (l : List (α × β)) (d : α) :
    REV_ASSOCD x l d ≠ d → MEM (REV_ASSOCD x l d, x) l := by
  exact (REV_ASSOCD_MEM l x d).resolve_right

/- HOL4: (∀e. x ≠ error e) ⇔ ∃v. x = return v -/
theorem neq_error {α β : Type} (x : errorMonad.error α β) :
    (∀ e, x ≠ errorMonad.error.error e) ↔
      ∃ v, x = errorMonad.error.return v := by
  cases x <;> simp

/- HOL4: ∀ilist. t has_type τ ∧ vsubst_tys_ok ilist ⇒ (VSUBST ilist t) has_type τ -/
theorem vsubst_has_type (t : term) (τ : type) :
    ∀ ilist, has_type t τ ∧ vsubst_tys_ok ilist → has_type (VSUBST ilist t) τ := by
  exact VSUBST_HAS_TYPE t τ

/- HOL4: welltyped (Comb x y) ∧ vsubst_tys_ok lst
  ⇒ welltyped (Comb (VSUBST lst x) (VSUBST lst y)) -/
theorem welltyped_comb_vsubst (x y : term) (lst : List (term × term)) :
    welltyped (Comb x y) ∧ vsubst_tys_ok lst
      → welltyped (Comb (VSUBST lst x) (VSUBST lst y)) := by
  rintro ⟨⟨ty,h⟩,hl⟩
  have e := vsubst_has_type _ _ lst ⟨h,hl⟩
  rw [VSUBST] at e
  exact ⟨_,e⟩

/- HOL4: vsubst_tys_ok (x::xs) ⇔
    vsubst_tys_ok xs ∧ ∃n ty s'. x = (s', Var n ty) ∧ s' has_type ty -/
theorem vsubst_tys_ok_cons (x : term × term) (xs : List (term × term)) :
    vsubst_tys_ok (x :: xs) ↔
        vsubst_tys_ok xs ∧ ∃ n ty s', x = (s', Var n ty) ∧ has_type s' ty := by
  rcases x with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨n,t,rfl,ht⟩ := h b a (by simp [MEM])
    exact ⟨fun s r m => h s r (.tail _ m),n,t,a,rfl,ht⟩
  · rintro ⟨h,n,t,s,e,ht⟩ u v m
    cases e
    cases m with
    | head => exact ⟨_,_,rfl,ht⟩
    | tail _ m => exact h _ _ m

/- HOL4: vsubst_tys_ok lst ⇒ vsubst_tys_ok (FILTER P lst) -/
theorem vsubst_tys_ok_filter (lst : List (term × term)) (P : term × term → Prop) :
    vsubst_tys_ok lst → vsubst_tys_ok (FILTER P lst) := by
  intro h s r m
  exact h s r ((Aux.PartA.filterMem _ _ _).mp m).1

/- HOL4: ∀x lst.
    EVERY (λp. term_ok sig (FST p)) lst ∧ term_ok sig x ∧ vsubst_tys_ok lst
    ⇒ term_ok sig (VSUBST lst x) -/
theorem term_ok_vsubst_alt (sig : SIG) :
    ∀ x lst,
        EVERY (fun p => term_ok sig (Prod.fst p)) lst ∧ term_ok sig x ∧ vsubst_tys_ok lst
        → term_ok sig (VSUBST lst x) := by
  rintro t l ⟨a,b,c⟩
  apply term_ok_VSUBST
  refine ⟨b,fun s r h => ?_⟩
  obtain ⟨x,u,e,p⟩ := c _ _ h
  exact ⟨x,u,e,p,Aux.PartA.everyMem.mp a _ h⟩

/- HOL4: vsubst_tys_ok [] -/
theorem vsubst_tys_ok_nil :
    vsubst_tys_ok [] := by
  simp [vsubst_tys_ok,MEM]

/- HOL4: ∀tm. VSUBST [] tm = tm -/
theorem VSUBST_nil :
    ∀ tm, VSUBST [] tm = tm := by
  exact VSUBST_NIL

/- HOL4: VSUBST [] = λp. p -/
theorem VSUBST_nil_eta :
    VSUBST [] = fun p => p := by
  exact funext VSUBST_nil

/- HOL4: ∀tm x1 x2 ty.
       term_ok sig tm
       ∧ type_ok (tysof sig) ty
       ⇒ term_ok sig (VSUBST [(Var x1 ty,
                               Var x2 ty)] tm) -/
theorem term_ok_vsubst_variant (sig : SIG) :
    ∀ tm x1 x2 ty,
           term_ok sig tm
           ∧ type_ok (tysof sig) ty
           → term_ok sig (VSUBST [(Var x1 ty,
                                   Var x2 ty)] tm) := by
  rintro tm x y t ⟨h,k⟩
  apply term_ok_vsubst_alt
  exact ⟨by simpa [Aux.PartA.everyMem,term_ok] using k,h,
    (vsubst_tys_ok_cons ..).mpr ⟨vsubst_tys_ok_nil,y,t,_,rfl,.var⟩⟩

/- HOL4: ∀n sig ty. type_ok (tysof sig) ty ⇒ term_ok sig (Var n ty) -/
theorem term_var_ok :
    ∀ n sig ty, type_ok (tysof sig) ty → term_ok sig (Var n ty) := by
  intros; simpa [term_ok] using ‹type_ok _ _›

/- HOL4: ∀tm ilist.
    term_ok sig tm
    ∧ (∀v1 v2. MEM (v1, v2) ilist ⇒
               ∃n1 t1 n2 t2. v1 = Var n1 t1 ∧ v2 = Var n2 t2 ∧ v1 ≠ v)
    ∧ VFREE_IN v (VSUBST ilist tm) ⇒ VFREE_IN v tm -/
theorem VFREE_IN_VSUBST_OTHER_VAR (sig : SIG) (v : term) :
    ∀ tm ilist,
        term_ok sig tm
        ∧ (∀ v1 v2, MEM (v1, v2) ilist →
                   ∃ n1 t1 n2 t2, v1 = Var n1 t1 ∧ v2 = Var n2 t2 ∧ v1 ≠ v)
        ∧ VFREE_IN v (VSUBST ilist tm) → VFREE_IN v tm := by
  intro t
  induction t with
  | Var x u =>
    rintro l ⟨_,g,p⟩
    rw [VSUBST] at p
    rcases REV_ASSOCD_MEM l (Var x u) (Var x u) with m|e
    · obtain ⟨a,b,_,_,k,_,ne⟩ := g _ _ m
      rw [k,VFREE_IN] at p
      exact False.elim (ne (k.trans p))
    · rwa [e] at p
  | Const _ _ => exact fun _ h => h.2.2
  | Comb a b ia ib =>
    intro l
    rw [term_ok,VSUBST,VFREE_IN,VFREE_IN]
    rintro ⟨⟨p,q,_⟩,g,h⟩
    exact h.imp (fun m => ia l ⟨p,g,m⟩) (fun m => ib l ⟨q,g,m⟩)
  | Abs a b _ ih =>
    intro l
    rw [term_ok,VSUBST,VFREE_IN]
    rintro ⟨⟨x,u,rfl,_,p⟩,g,h⟩
    let r := FILTER (fun z : term × term => ¬ z.2 = Var x u) l
    have f := fun s t (m : MEM (s,t) r) => g s t ((Aux.PartA.filterMem _ _ _).mp m).1
    dsimp only [dest_var] at h
    split at h
    · rename_i e
      rw [VFREE_IN] at h
      obtain ⟨⟨s,t⟩,m,q,_⟩ := Aux.PartA.existsMem.mp e
      obtain ⟨y,w,_,_,rfl,_,ne⟩ := f _ _ m
      exact ⟨(show Var y w = Var x u from q) ▸ ne,ih _ ⟨p,by
        intro a b k
        cases k with
        | head => exact ⟨_,_,_,_,rfl,rfl,h.1⟩
        | tail _ k => exact f _ _ k,h.2⟩⟩
    · rw [VFREE_IN] at h
      exact ⟨h.1,ih r ⟨p,f,h.2⟩⟩

/- HOL4: ∀tm n ty. VFREE_IN (Var n ty) tm ⇒ MEM n (tm_names tm) -/
theorem VFREE_IN_tm_names :
    ∀ tm n ty, VFREE_IN (Var n ty) tm → MEM n (tm_names tm) := by
  intro t n u
  induction t <;> simp [VFREE_IN, tm_names, MEM] at * <;> grind

/- HOL4: ∀nms n. ¬MEM (nvar_aux nms n) nms -/
theorem nvar_aux_never_mem :
    ∀ nms n, ¬ MEM (nvar_aux nms n) nms := by
  intro ns n
  induction n using nvar_aux.induct ns <;> rw [nvar_aux] <;> split <;> grind

/- HOL4: ∀ty t n avds. ¬VFREE_IN (Var (NVARIANT n avds t) ty) t -/
theorem NVARIANT_THM :
    ∀ ty t n avds, ¬ VFREE_IN (Var (NVARIANT n avds t) ty) t := by
  intro ty t n av h
  exact nvar_aux_never_mem _ n (List.mem_append_left av (VFREE_IN_tm_names _ _ _ h))

/- HOL4: ∀tm n avds. ¬MEM (NVARIANT n avds tm) (tm_names tm ++ avds) -/
theorem NVARIANT_MEM :
    ∀ tm n avds, ¬ MEM (NVARIANT n avds tm) (tm_names tm ++ avds) := by
  exact fun _ _ _ => nvar_aux_never_mem _ _

/- HOL4: ∀tm n avds. ¬MEM (NVARIANT n avds tm) (tm_names tm) -/
theorem NVARIANT_NAMES_THM :
    ∀ tm n avds, ¬ MEM (NVARIANT n avds tm) (tm_names tm) := by
  intro t n a h
  exact NVARIANT_MEM t n a (List.mem_append_left _ h)

/- HOL4: ∀tm n avds. ¬MEM (NVARIANT n avds tm) avds -/
theorem NVARIANT_AVDS_THM :
    ∀ tm n avds, ¬ MEM (NVARIANT n avds tm) avds := by
  intro t n a h
  exact NVARIANT_MEM t n a (List.mem_append_right _ h)

/- HOL4: ∀tm n ty.
    term_ok sig tm ⇒
    (VFREE_IN (Var n ty) tm ⇔ (n, ty) ∈ FVs tm) -/
theorem FVs_VFREE_in (sig : SIG) :
    ∀ tm n ty,
        term_ok sig tm →
        (VFREE_IN (Var n ty) tm ↔ (n, ty) ∈ FVs tm) := by
  intro t n u
  induction t with
  | Abs v b _ ih =>
    intro h
    obtain ⟨x,ty,rfl,_,hb⟩ := (show ∃ x ty, v = Var x ty ∧ type_ok (tysof sig) ty ∧ term_ok sig b by simpa [term_ok] using h)
    rw [VFREE_IN, ih hb, FVs, FVs]
    change _ ↔ _ ∧ ¬ ((n,u) = (x,ty) ∨ False)
    simp [eq_comm,and_comm,Membership.mem]
  | Comb a b ia ib =>
    simp only [term_ok,VFREE_IN,FVs]
    intro h
    exact or_congr (ia h.1) (ib h.2.1)
  | Var x ty =>
    intro _
    rw [FVs,VFREE_IN]
    change _ ↔ (n,u) = (x,ty) ∨ False
    simp [eq_comm]
  | Const _ _ => simp [VFREE_IN,FVs,Membership.mem,EMPTY]

/- HOL4: ∀tm n ty.
    (n, ty) ∈ FVs tm ⇒ VFREE_IN (Var n ty) tm -/
theorem FVs_VFREER_in :
    ∀ tm n ty,
        (n, ty) ∈ FVs tm → VFREE_IN (Var n ty) tm := by
  intro t n u
  induction t with
  | Var x ty =>
    rw [FVs,VFREE_IN]
    change (n,u) = (x,ty) ∨ False → _
    simp [eq_comm]
  | Const _ _ => simp [FVs,Membership.mem,EMPTY]
  | Comb a b ia ib =>
    rw [FVs,VFREE_IN]
    exact Or.imp ia ib
  | Abs a b _ ib =>
    rw [FVs,VFREE_IN]
    intro h
    exact ⟨fun e => h.2 (by rw [e,FVs]; exact Or.inl rfl), ib h.1⟩

/- HOL4: ∀xs. (∀x. MEM x xs ⇒ MEM x ys) ⇒ (∀x. MEM x (MAP f xs) ⇒ MEM x (MAP f ys)) -/
theorem sublist_map {α β : Type} (ys : List α) (f : α → β) :
    ∀ xs, (∀ x, MEM x xs → MEM x ys) → (∀ x, MEM x (MAP f xs) → MEM x (MAP f ys)) := by
  intro xs h x m
  obtain ⟨a,p,rfl⟩ := List.mem_map.mp m
  exact List.mem_map.mpr ⟨a,h _ p,rfl⟩

/- HOL4: ∀ilist x ty tm'.
    EXISTS (λ(s', s). VFREE_IN (Var x ty) s' ∧ VFREE_IN s tm') ilist
    ∧ (∀p. MEM p ilist ⇒ ∃n1 t1 n2 t2. p = (Var n1 t1, Var n2 t2))
    ⇒ (x, ty) ∈ BIGUNION (set (MAP (λp. FVs (FST p)) ilist)) -/
theorem exists_free_in_ilist :
    ∀ ilist x ty tm',
        EXISTS (fun (s', s) => VFREE_IN (Var x ty) s' ∧ VFREE_IN s tm') ilist
        ∧ (∀ p, MEM p ilist → ∃ n1 t1 n2 t2, p = (Var n1 t1, Var n2 t2))
        → (x, ty) ∈ BIGUNION (LIST_TO_SET (MAP (fun p => FVs (Prod.fst p)) ilist)) := by
  rintro l x t b ⟨h,g⟩
  obtain ⟨p,m,hp⟩ := Aux.PartA.existsMem.mp h
  obtain ⟨y,u,z,v,rfl⟩ := g p m
  simp [VFREE_IN] at hp
  obtain ⟨⟨rfl,rfl⟩,_⟩ := hp
  exact ⟨FVs (Var y u),List.mem_map.mpr ⟨_,m,rfl⟩,by rw [FVs]; exact Or.inl rfl⟩

/- HOL4: ∀tm x ty.
    ¬VFREE_IN (Var x ty) tm
    ⇔ VARIANT tm (explode x) ty = x -/
theorem variant_name_self :
    ∀ tm x ty,
        ¬ VFREE_IN (Var x ty) tm
        ↔ VARIANT tm (explode x) ty = x := by
  intro t x u
  constructor
  · intro h
    let P := fun n => ¬ VFREE_IN (Var (implode (STRCAT (explode x) (GENLIST (K (chr '\'')) n))) u) t
    have z : P 0 := by simpa [P,GENLIST,STRCAT,implode_explode] using h
    have k : LEAST P = 0 := by
      have e : ∃ n, P n := ⟨_,z⟩
      rw [LEAST,if_pos e]
      have m := Classical.epsilon_spec (holSyntax.LEAST_EXISTS P e)
      exact Nat.eq_zero_of_not_pos fun p => m.2 0 p z
    unfold VARIANT
    change implode (APPEND (explode x) (GENLIST _ (LEAST P))) = x
    rw [k]; simp [GENLIST,APPEND,implode_explode]
  · intro e
    have h := VARIANT_THM t (explode x) u
    rwa [e] at h

/- HOL4: ∀x l d. REV_ASSOCD x l d = d ⇒ MEM (d, x) l ∨ ¬∃y. MEM (y, x) l -/
theorem rev_assocd_default_cases {α β : Type} :
    ∀ x (l : List (α × β)) d, REV_ASSOCD x l d = d → MEM (d, x) l ∨ ¬ ∃ y, MEM (y, x) l := by
  intro x l d
  induction l with
  | nil => simp [MEM]
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    by_cases h : k = x <;> simp [REV_ASSOCD,MEM,h] at ih ⊢ <;> grind

/- HOL4: ∀tm subst_tm n ty avds.
    (∀n. MEM n (tm_names tm) ⇒ MEM n (tm_names subst_tm))
    ∧ term_ok sig tm
    ⇒ ¬VFREE_IN (Var (NVARIANT n avds subst_tm) ty) tm -/
theorem NVARIANT_esubst_ty0 (sig : SIG) :
    ∀ tm subst_tm n ty avds,
        (∀ n, MEM n (tm_names tm) → MEM n (tm_names subst_tm))
        ∧ term_ok sig tm
        → ¬ VFREE_IN (Var (NVARIANT n avds subst_tm) ty) tm := by
  rintro t b n ty a ⟨h,_⟩ m
  exact NVARIANT_NAMES_THM b n a (h _ (VFREE_IN_tm_names _ _ _ m))

/- HOL4: ∀tm subst_tm n ty avds.
    (∀n. MEM n (tm_names tm) ⇒ MEM n (tm_names subst_tm))
    ∧ term_ok sig tm
    ⇒ (NVARIANT n avds subst_tm, ty) ∉ FVs tm -/
theorem NVARIANT_esubst_ty0_alt (sig : SIG) :
    ∀ tm subst_tm n ty avds,
        (∀ n, MEM n (tm_names tm) → MEM n (tm_names subst_tm))
        ∧ term_ok sig tm
        → (NVARIANT n avds subst_tm, ty) ∉ FVs tm := by
  intro t b n ty a h m
  exact NVARIANT_esubst_ty0 sig t b n ty a h (FVs_VFREER_in _ _ _ m)

/- HOL4: ∀l k d1 d2.
    REV_ASSOCD k l d1 = d1
    ∧ REV_ASSOCD k l d2 = d2
    ∧ d1 ≠ d2
    ⇒ ∀v. ¬MEM (v, k) l -/
theorem rev_assocd_different_default {α β : Type} :
    ∀ (l : List (α × β)) k d1 d2,
        REV_ASSOCD k l d1 = d1
        ∧ REV_ASSOCD k l d2 = d2
        ∧ d1 ≠ d2
        → ∀ v, ¬ MEM (v, k) l := by
  intro l k d e
  induction l with
  | nil => simp [MEM]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : b = k <;> simp [MEM,REV_ASSOCD,h] at ih ⊢ <;> grind

/- HOL4: (∀t1. ¬MEM (t1,t2) σ ∨ t1 = d) ⇒ REV_ASSOCD t2 σ d = d -/
theorem REV_ASSOCD_EQ_DEFAULT_i {α β : Type} (t2 : β) (σ : List (α × β)) (d : α) :
    (∀ t1, ¬ MEM (t1, t2) σ ∨ t1 = d) → REV_ASSOCD t2 σ d = d := by
  intro h
  apply Classical.byContradiction
  intro he
  obtain ⟨v,m,k⟩ := REV_ASSOCD_NEQ_DEFAULT _ _ _ he
  exact k ((h v).resolve_left (not_not.mpr m))

/- HOL4: ∀tm ilist.
    term_ok sig tm ∧
    (∀v k. MEM (v, k) ilist ⇒ ∃n ty. k = Var n ty ∧ (n, ty) ∉ FVs tm) ⇒
    VSUBST ilist tm = tm -/
theorem VSUBST_NOT_FREE (sig : SIG) :
    ∀ tm ilist,
        term_ok sig tm ∧
        (∀ v k, MEM (v, k) ilist → ∃ n ty, k = Var n ty ∧ (n, ty) ∉ FVs tm) →
        VSUBST ilist tm = tm := by
  intro t
  induction t with
  | Var x u =>
    rintro l ⟨p,h⟩
    rw [VSUBST]
    apply REV_ASSOCD_EQ_DEFAULT_i
    intro v
    left; intro m
    obtain ⟨_,_,e,f⟩ := h _ _ m
    cases e; exact f (Or.inl rfl)
  | Const _ _ => intro l _; rfl
  | Comb a b ia ib =>
    intro l
    rw [term_ok,VSUBST]
    rintro ⟨⟨p,q,_⟩,g⟩
    congr 1
    · apply ia; refine ⟨p,?_⟩
      intro v k m
      obtain ⟨x,u,e,f⟩ := g _ _ m
      exact ⟨x,u,e,fun n => f (.inl n)⟩
    · apply ib; refine ⟨q,?_⟩
      intro v k m
      obtain ⟨x,u,e,f⟩ := g _ _ m
      exact ⟨x,u,e,fun n => f (.inr n)⟩
  | Abs v b _ ih =>
    intro l
    rw [term_ok]
    rintro ⟨⟨x,t,rfl,_,p⟩,g⟩
    let r := FILTER (fun z : term × term => ¬ z.2 = Var x t) l
    have f : ∀ a k, MEM (a,k) r → ∃ n u, k = Var n u ∧ (n,u) ∉ FVs b := by
      intro a k m
      obtain ⟨s,ne⟩ := (Aux.PartA.filterMem _ _ _).mp m
      obtain ⟨n,u,rfl,d⟩ := g _ _ s
      refine ⟨n,u,rfl,fun h => d ⟨h,?_⟩⟩
      change ¬ ((n,u) = (x,t) ∨ False)
      simp at ne ⊢
      exact ne
    rw [VSUBST]
    dsimp only
    rw [if_neg,ih r ⟨p,f⟩]
    intro h
    obtain ⟨⟨a,k⟩,m,_,w⟩ := Aux.PartA.existsMem.mp h
    obtain ⟨n,u,rfl,d⟩ := f a k m
    exact d ((FVs_VFREE_in sig b n u p).mp w)

/- HOL4: ∀t1 t2. free_names (Comb t1 t2) = free_names t1 ∪ free_names t2 -/
theorem free_names_comb :
    ∀ t1 t2, free_names (Comb t1 t2) = UNION (free_names t1) (free_names t2) := by
  intro a b
  funext x
  rw [free_names,FVs]
  change (∃ u, (x,u) ∈ FVs a ∨ (x,u) ∈ FVs b) = _
  exact propext exists_or

/- HOL4: ∀ilist k.
    alist_to_fm (FILTER (λ(s',s). s ≠ k) ilist) = alist_to_fm ilist \\ k -/
theorem alist_to_fm_FILTER {α β : Type} :
    ∀ (ilist : List (α × β)) k,
        alist_to_fm (FILTER (fun (s', s) => s ≠ k) ilist) = fdomsub (alist_to_fm ilist) k := by
  intro l k
  have ext : ∀ f g : fmap β α, (∀ x, f.look x = g.look x) → f = g := by
    rintro ⟨f,h⟩ ⟨g,p⟩ e
    cases funext e; rfl
  apply ext
  intro x
  induction l with
  | nil => simp [alist_to_fm,FILTER,FEMPTY,fdomsub,DRESTRICT]
  | cons p l ih =>
    rcases p with ⟨v,a⟩
    by_cases h : a = k <;> by_cases e : x = k <;> by_cases q : x = a <;>
      simp [alist_to_fm,FILTER,FUPDATE,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,h,e,q] at ih ⊢ <;> grind

/- HOL4: ∀ilist k. FLOOKUP (alist_to_fm ilist) k = NONE ⇒ REV_ASSOCD k ilist d = d -/
theorem FLOOKUP_alist_to_fm_NONE {α β : Type} (d : α) :
    ∀ (ilist : List (α × β)) k, FLOOKUP (alist_to_fm ilist) k = none → REV_ASSOCD k ilist d = d := by
  intro l k
  induction l with
  | nil => simp [REV_ASSOCD]
  | cons p l ih =>
    rcases p with ⟨v,a⟩
    by_cases h : k = a <;> simp [alist_to_fm,FLOOKUP,FUPDATE,h,REV_ASSOCD,Ne.symm] at * <;> grind

/- HOL4: ∀ilist v k.
    ALL_DISTINCT (MAP SND ilist) ∧
    MEM (v, k) ilist ⇒
    FLOOKUP (alist_to_fm ilist) k = SOME v -/
theorem ALL_DISTINCT_MAP_SND {α β : Type} :
    ∀ (ilist : List (α × β)) v k,
        ALL_DISTINCT (MAP Prod.snd ilist) ∧
        MEM (v, k) ilist →
        FLOOKUP (alist_to_fm ilist) k = some v := by
  intro l v k
  induction l with
  | nil => simp [MEM]
  | cons p l ih =>
    rcases p with ⟨w,a⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT,MEM,List.mem_cons,alist_to_fm]
    rintro ⟨⟨hn,hd⟩,e|m⟩
    · cases e; simp [FLOOKUP,FUPDATE]
    · have ne : k ≠ a := by rintro rfl; exact hn (List.mem_map.mpr ⟨_,m,rfl⟩)
      simpa [FLOOKUP,FUPDATE,ne] using ih ⟨hd,m⟩

/- HOL4: ∀ilist v k.
    FLOOKUP (alist_to_fm ilist) k = SOME v ⇒
    MEM (v, k) ilist -/
theorem FLOOKUP_alist_to_fm_MEM {α β : Type} :
    ∀ (ilist : List (α × β)) v k,
        FLOOKUP (alist_to_fm ilist) k = some v →
        MEM (v, k) ilist := by
  intro l v k
  induction l with
  | nil => simp [alist_to_fm,FLOOKUP,FEMPTY]
  | cons p l ih =>
    rcases p with ⟨w,a⟩
    by_cases h : k = a <;> simp [MEM,FLOOKUP,FUPDATE,h,alist_to_fm] at * <;> grind

/- HOL4: ∀tm ilist.
    ALL_DISTINCT (MAP SND ilist) ∧
    term_ok sig tm ⇒
    VSUBST ilist tm = VSUBSTfm (alist_to_fm ilist) tm -/
theorem VSUBST_VSUBSTfm (sig : SIG) :
    ∀ tm ilist,
        ALL_DISTINCT (MAP Prod.snd ilist) ∧
        term_ok sig tm →
        VSUBST ilist tm = VSUBSTfm (alist_to_fm ilist) tm := by
  intro t
  induction t with
  | Var x u =>
    intro l h
    clear h
    rw [VSUBST,VSUBSTfm]
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨v,k⟩ := a
      by_cases e : k = Var x u
      · simp [REV_ASSOCD,alist_to_fm,FLOOKUP,FUPDATE,e]
      · simpa [REV_ASSOCD,alist_to_fm,FLOOKUP,FUPDATE,e,Ne.symm e] using ih
  | Const => intros; rfl
  | Comb a b ia ib =>
    rintro l ⟨d,p⟩
    rw [term_ok] at p
    rw [VSUBST,VSUBSTfm,ia l ⟨d,p.1⟩,ib l ⟨d,p.2.1⟩]
  | Abs v b _ ih =>
    rintro l ⟨d,p⟩
    rw [term_ok] at p
    obtain ⟨x,u,rfl,_,q⟩ := p
    let k := Var x u
    let r := FILTER (fun a : term × term => a.2 ≠ k) l
    have sub : ∀ l : List (term × term), ALL_DISTINCT (MAP Prod.snd l) →
        ALL_DISTINCT (MAP Prod.snd (FILTER (fun a => a.2 ≠ k) l)) := by
      intro a
      induction a with
      | nil => exact id
      | cons w a i =>
        rintro ⟨n,h⟩
        rw [FILTER]
        split
        · refine ⟨?_,i h⟩
          intro m
          obtain ⟨z,m,e⟩ := List.mem_map.mp m
          exact n (List.mem_map.mpr ⟨_,(Aux.PartA.filterMem _ _ _).mp m |>.1,e⟩)
        · exact i h
    have dr := sub l d
    have nn : k ∉ MAP Prod.snd r := by
      intro m
      obtain ⟨z,m,e⟩ := List.mem_map.mp m
      exact ((Aux.PartA.filterMem _ _ _).mp m).2 e
    have g : alist_to_fm r = fdomsub (alist_to_fm l) k := alist_to_fm_FILTER l k
    have c : EXISTS (fun a : term × term => VFREE_IN k a.1 ∧ VFREE_IN a.2 b) r ↔
        ∃ a w, FLOOKUP (alist_to_fm r) a = some w ∧ VFREE_IN k w ∧ VFREE_IN a b := by
      rw [Aux.PartA.existsMem]
      constructor
      · rintro ⟨⟨w,a⟩,m,h⟩
        exact ⟨_,_,ALL_DISTINCT_MAP_SND _ _ _ ⟨dr,m⟩,h⟩
      · rintro ⟨a,w,m,h⟩
        exact ⟨_,FLOOKUP_alist_to_fm_MEM _ _ _ m,h⟩
    rw [VSUBST,VSUBSTfm]
    dsimp only [dest_var]
    rw [← g, c, ih r ⟨dr,q⟩]
    split
    · congr 1
      exact ih (_ :: r) ⟨⟨nn,dr⟩,q⟩
    · rfl

/- HOL4: ∀tm fm x ty.
    term_ok sig tm ∧
    (∃k v. FLOOKUP fm k = SOME v ∧ VFREE_IN (Var x ty) v ∧ VFREE_IN k tm) ∧
    (∀v. v ∈ FRANGE fm ⇒ ∃n ty. v = Var n ty) ∧
    (∀v. v ∈ FDOM fm ⇒ ∃n ty. v = Var n ty) ⇒
    (x, ty) ∈ BIGUNION { FVs t | ∃n ty'. (n, ty') ∈ FVs tm ∧ FLOOKUP fm (Var n ty') = SOME t } -/
theorem exists_free_in_fm_map (sig : SIG) :
    ∀ tm fm x ty,
        term_ok sig tm ∧
        (∃ k v, FLOOKUP fm k = some v ∧ VFREE_IN (Var x ty) v ∧ VFREE_IN k tm) ∧
        (∀ v, v ∈ FRANGE fm → ∃ n ty, v = Var n ty) ∧
        (∀ v, v ∈ FDOM fm → ∃ n ty, v = Var n ty) →
        (x, ty) ∈ BIGUNION (fun vs => ∃ t, FVs t = vs ∧
            ∃ n u, (n, u) ∈ FVs tm ∧ FLOOKUP fm (Var n u) = some t) := by
  rintro t f x u ⟨p,⟨k,v,e,w,q⟩,r,d⟩
  change (f.look k) = some v at e
  have m : k ∈ FDOM f := by change (f.look k).isSome = true; rw [e]; rfl
  have n : v ∈ FRANGE f := ⟨k,m,by simp [FAPPLY,e]⟩
  obtain ⟨y,a,rfl⟩ := d _ m
  obtain ⟨z,b,rfl⟩ := r _ n
  rw [VFREE_IN] at w
  cases w
  exact ⟨FVs (Var x u),⟨_,rfl,y,a,(FVs_VFREE_in sig _ _ _ p).mp q,e⟩,.inl rfl⟩

/- HOL4: FLOOKUP (fm |+ (k, v)) k1 =
  if k1 = k then SOME v
  else FLOOKUP fm k1 -/
theorem FLOOKUP_FUPDATE {α β : Type} (fm : fmap α β) (k : α) (v : β) (k1 : α) :
    FLOOKUP (FUPDATE fm (k, v)) k1 =
      if k1 = k then some v else FLOOKUP fm k1 := by
  rfl

/- HOL4: ∀l1 l2 x. MEM x (ZIP (l1, l2)) ⇒ MEM (FST x) l1 -/
theorem MEM_ZIP_FST {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) x, MEM x (ZIP (l1, l2)) → MEM (Prod.fst x) l1 := by
  intro xs ys x
  induction xs generalizing ys <;> cases ys <;> simp [ZIP,MEM] <;> grind

/- HOL4: ∀l1 l2 x. MEM x (ZIP (l1, l2)) ⇒ MEM (SND x) l2 -/
theorem MEM_ZIP_SND {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) x, MEM x (ZIP (l1, l2)) → MEM (Prod.snd x) l2 := by
  intro xs ys x
  induction xs generalizing ys <;> cases ys <;> simp [ZIP,MEM] <;> grind

/- HOL4: ∀tm fm.
    term_ok sig tm ∧
    (∀v. v ∈ FRANGE fm ⇒ ∃n ty. v = Var n ty) ∧
    (∀v. v ∈ FDOM fm ⇒ ∃n ty. v = Var n ty) ⇒
    FVs (VSUBSTfm fm tm) =
    (FVs tm DIFF { (n, ty) | Var n ty ∈ FDOM fm })
    ∪ BIGUNION { FVs t | ∃n ty. (n, ty) ∈ FVs tm ∧ FLOOKUP fm (Var n ty) = SOME t } -/
theorem VSUBSTfm_FVs (sig : SIG) :
    ∀ tm fm,
        term_ok sig tm ∧
        (∀ v, v ∈ FRANGE fm → ∃ n ty, v = Var n ty) ∧
        (∀ v, v ∈ FDOM fm → ∃ n ty, v = Var n ty) →
        FVs (VSUBSTfm fm tm) =
        UNION (DIFF (FVs tm) (fun p => Var p.1 p.2 ∈ FDOM fm))
          (BIGUNION (fun vs => ∃ t, FVs t = vs ∧
            ∃ n u, (n, u) ∈ FVs tm ∧ FLOOKUP fm (Var n u) = some t)) := by
  rintro t f ⟨p,r,d⟩
  have repr : ∀ (a : List term) (g : fmap term term), (∀ k, k ∈ FDOM g → k ∈ a) →
      ∃ l, ALL_DISTINCT (MAP Prod.snd l) ∧ alist_to_fm l = g := by
    have ext : ∀ a b : fmap term term, (∀ k, a.look k = b.look k) → a = b := by
      rintro ⟨a,h⟩ ⟨b,q⟩ e
      cases funext e; rfl
    intro a
    induction a with
    | nil =>
      intro g h
      refine ⟨[],trivial,ext _ _ fun k => ?_⟩
      change none = g.look k
      cases e : g.look k with
      | none => rfl
      | some v => exact absurd (h k (by change (g.look k).isSome = true; simp [e])) (by simp)
    | cons k a ih =>
      intro g h
      cases e : g.look k with
      | none =>
        apply ih
        intro j m
        rcases List.mem_cons.mp (h j m) with rfl|s
        · change (g.look j).isSome = true at m
          simp [e] at m
        · exact s
      | some v =>
        obtain ⟨l,hd,hl⟩ := ih (fdomsub g k) (by
          intro j m
          change ((fdomsub g k).look j).isSome = true at m
          by_cases z : j = k
          · simp [fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,z] at m
          · simp [fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,z] at m
            exact (List.mem_cons.mp (h j m)).resolve_left z)
        refine ⟨(v,k)::l,⟨?_,hd⟩,ext _ _ ?_⟩
        · intro m
          obtain ⟨⟨w,j⟩,mw,rfl⟩ := List.mem_map.mp m
          have u := ALL_DISTINCT_MAP_SND _ _ _ ⟨hd,mw⟩
          simp [hl,FLOOKUP,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY] at u
        · intro j
          by_cases z : j = k <;> simp [alist_to_fm,hl,FUPDATE,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,z,e]
  obtain ⟨a,ha⟩ := f.finite
  obtain ⟨l,hd,hl⟩ := repr a f ha
  have look : ∀ k, REV_ASSOCD k l k = (FLOOKUP f k).getD k := by
    intro k
    rw [← hl]
    clear hl hd
    induction l with
    | nil => rfl
    | cons z l ih =>
      obtain ⟨v,j⟩ := z
      by_cases b : j = k <;> simp [REV_ASSOCD,alist_to_fm,FLOOKUP,FUPDATE,b,Ne.symm,ih] <;> grind [FLOOKUP]
  have ran : ∀ k v, FLOOKUP f k = some v → ∃ n u, v = Var n u := by
    intro k v m
    change f.look k = some v at m
    exact r v ⟨k,by change (f.look k).isSome = true; simp [m],by simp [FAPPLY,m]⟩
  have fr : ∀ s g x u, term_ok sig s →
      (∀ k v, FLOOKUP g k = some v → ∃ n a, v = Var n a) →
      ((x,u) ∈ FVs (VSUBSTfm g s) ↔ VFREE_IN (Var x u) (VSUBSTfm g s)) := by
    intro s
    induction s with
    | Var y b =>
      intro g x u _ m
      rw [VSUBSTfm]
      cases e : FLOOKUP g (Var y b) with
      | none => simp [FVs,VFREE_IN,Membership.mem,INSERT,EMPTY,eq_comm]
      | some v =>
        obtain ⟨_,_,rfl⟩ := m _ _ e
        simp [FVs,VFREE_IN,Membership.mem,INSERT,EMPTY,eq_comm]
    | Const => intros; simp [VSUBSTfm,FVs,VFREE_IN,Membership.mem,EMPTY]
    | Comb a b ia ib =>
      intro g x u q m
      rw [term_ok] at q
      rw [VSUBSTfm,FVs,VFREE_IN]
      exact or_congr (ia g x u q.1 m) (ib g x u q.2.1 m)
    | Abs v b _ ih =>
      intro g x u q m
      rw [term_ok] at q
      obtain ⟨y,w,rfl,_,q⟩ := q
      have gg : ∀ k v, FLOOKUP (fdomsub g (Var y w)) k = some v → ∃ n a, v = Var n a := by
        intro k v h
        unfold FLOOKUP fdomsub DRESTRICT at h
        dsimp at h
        split at h
        · exact m _ _ h
        · contradiction
      rw [VSUBSTfm]
      dsimp only [dest_var]
      split
      · have gu : ∀ z k v, FLOOKUP (FUPDATE (fdomsub g (Var y w)) (Var y w,Var z w)) k = some v → ∃ n a, v = Var n a := by
          intro z k v h
          rw [FLOOKUP_FUPDATE] at h
          split at h
          · cases h; exact ⟨_,_,rfl⟩
          · exact gg _ _ h
        rw [FVs,VFREE_IN,← ih _ x u q (gu _)]
        simp [FVs,Membership.mem,DIFF,INSERT,EMPTY,and_comm,eq_comm]
      · rw [FVs,VFREE_IN,← ih _ x u q gg]
        simp [FVs,Membership.mem,DIFF,INSERT,EMPTY,and_comm,eq_comm]
  funext ⟨x,u⟩
  apply propext
  change (x,u) ∈ FVs (VSUBSTfm f t) ↔ _
  rw [fr t f x u p ran,← hl,← VSUBST_VSUBSTfm sig t l ⟨hd,p⟩,
    VFREE_IN_VSUBST _ _ _ _ (term_ok_welltyped _ _ p),hl]
  constructor
  · rintro ⟨y,w,m,h⟩
    rw [look] at h
    have b := (FVs_VFREE_in sig _ _ _ p).mp m
    cases e : FLOOKUP f (Var y w) with
    | none =>
      simp [e,VFREE_IN] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .inl ⟨b,by change ¬ (FLOOKUP f (Var y w)).isSome = true; simp [e]⟩
    | some v =>
      obtain ⟨i,j,rfl⟩ := ran _ _ e
      simp [e,VFREE_IN] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .inr ⟨_,⟨_,rfl,y,w,b,e⟩,.inl rfl⟩
  · rintro (⟨m,h⟩|⟨_,⟨v,rfl,y,w,m,e⟩,h⟩)
    · change ¬ (FLOOKUP f (Var x u)).isSome = true at h
      refine ⟨x,u,(FVs_VFREE_in sig _ _ _ p).mpr m,?_⟩
      rw [look]
      cases e : FLOOKUP f (Var x u) <;> simp [e,VFREE_IN] at *
    · obtain ⟨i,j,rfl⟩ := ran _ _ e
      refine ⟨y,w,(FVs_VFREE_in sig _ _ _ p).mpr m,?_⟩
      rw [look,e]
      simpa [FVs,VFREE_IN,Membership.mem,INSERT,EMPTY,eq_comm] using h

/- HOL4: ∀tm x ty1 a b ty.
    term_ok sig tm ⇒
    ((x, ty1) ∈ FVs (VSUBST [(Var a ty, Var b ty)] tm) ⇔
       (x = a ∧ ty1 = ty ∧ (b, ty) ∈ FVs tm) ∨
       ((x, ty1) ∈ FVs tm ∧ (x ≠ b ∨ ty1 ≠ ty))) -/
theorem FVs_VSUBST_CASES (sig : SIG) :
    ∀ tm x ty1 a b ty,
        term_ok sig tm →
        ((x, ty1) ∈ FVs (VSUBST [(Var a ty, Var b ty)] tm) ↔
           (x = a ∧ ty1 = ty ∧ (b, ty) ∈ FVs tm) ∨
           ((x, ty1) ∈ FVs tm ∧ (x ≠ b ∨ ty1 ≠ ty))) := by
  intro t x u a b v h
  have he : ∀ s n ty, welltyped s → (VFREE_IN (Var n ty) s ↔ (n,ty) ∈ FVs s) := by
    intro s n ty hw
    obtain ⟨r,hr⟩ := hw
    induction hr with
    | var => simp [FVs,Membership.mem,INSERT,EMPTY,VFREE_IN,eq_comm]
    | const => simp [FVs,Membership.mem,EMPTY,VFREE_IN]
    | comb _ _ ia ib => rw [VFREE_IN,FVs,ia,ib]; rfl
    | abs _ ih =>
      rw [VFREE_IN,ih,FVs,FVs]
      simp [Membership.mem,DIFF,INSERT,EMPTY,and_comm,eq_comm]
  have wt := term_ok_welltyped _ _ h
  rw [← he _ _ _ (VSUBST_WELLTYPED _ () [(Var a v,Var b v)] ⟨wt,by intro s r m; simp [MEM] at m; obtain ⟨rfl,rfl⟩ := m; exact ⟨_,_,rfl,.var⟩⟩),
    VFREE_IN_VSUBST _ _ _ _ wt, ← he _ _ _ wt, ← he _ _ _ wt]
  constructor
  · rintro ⟨y,w,m,q⟩
    simp only [REV_ASSOCD] at q
    split at q <;> simp [VFREE_IN] at q <;> grind
  · rintro (⟨rfl,rfl,m⟩|⟨m,ne⟩)
    · exact ⟨_,_,m,by simp [REV_ASSOCD,VFREE_IN]⟩
    · exact ⟨_,_,m,by rw [REV_ASSOCD,if_neg (by grind),REV_ASSOCD,VFREE_IN]⟩

/- HOL4: ∀tm n n1 n2 ty ty1.
    term_ok sig tm ∧
    (n, ty) ∈ FVs tm ∧
    ty ≠ ty1 ⇒
    (n, ty) ∈ FVs (VSUBST [(Var n2 ty1, Var n1 ty1)] tm) -/
theorem FVs_VSUBST_PRESERVED_VAR (sig : SIG) :
    ∀ tm n n1 n2 ty ty1,
        term_ok sig tm ∧
        (n, ty) ∈ FVs tm ∧
        ty ≠ ty1 →
        (n, ty) ∈ FVs (VSUBST [(Var n2 ty1, Var n1 ty1)] tm) := by
  rintro t n a b u v ⟨h,m,e⟩
  exact (FVs_VSUBST_CASES sig t n u b a v h).mpr (.inr ⟨m,.inr e⟩)

/- HOL4: ∀tm n oldN ty.
    term_ok sig tm ∧
    (n, ty) ∈ FVs tm ⇒
    (n, ty) ∈ FVs (VSUBST [(Var n ty, Var oldN ty)] tm) -/
theorem FVs_VSUBST_SUBSTITUTED_VAR (sig : SIG) :
    ∀ tm n oldN ty,
        term_ok sig tm ∧
        (n, ty) ∈ FVs tm →
        (n, ty) ∈ FVs (VSUBST [(Var n ty, Var oldN ty)] tm) := by
  rintro t n a u ⟨h,m⟩
  rw [FVs_VSUBST_CASES sig _ _ _ _ _ _ h]
  grind

/- HOL4: ∀tm n ty. (n, ty) ∈ FVs tm ⇒ MEM n (tm_names tm) -/
theorem FVs_in_tm_names :
    ∀ tm n ty, (n, ty) ∈ FVs tm → MEM n (tm_names tm) := by
  intro t n u h
  exact VFREE_IN_tm_names t n u (FVs_VFREER_in t n u h)

/- HOL4: ∀tm n m ty1 ty2.
    term_ok sig tm ∧
    (n, ty1) ∈ FVs tm ∧
    ty1 ≠ ty2 ∧
    MEM n (tm_names tm) ⇒
    MEM n (tm_names (VSUBST [(Var m ty2, Var n ty2)] tm)) -/
theorem tm_names_vsubst (sig : SIG) :
    ∀ tm n m ty1 ty2,
        term_ok sig tm ∧
        (n, ty1) ∈ FVs tm ∧
        ty1 ≠ ty2 ∧
        MEM n (tm_names tm) →
        MEM n (tm_names (VSUBST [(Var m ty2, Var n ty2)] tm)) := by
  rintro t n m u v ⟨h,p,e,_⟩
  exact FVs_in_tm_names _ n u (FVs_VSUBST_PRESERVED_VAR sig _ _ _ _ _ _ ⟨h,p,e⟩)

/- HOL4: ∀k ilist.
    k ∈ FDOM (alist_to_fm ilist) ⇒
    ∃v. MEM (v, k) ilist -/
theorem alist_to_fm_FDOM_MEM {α β : Type} :
    ∀ k (ilist : List (α × β)),
        k ∈ FDOM (alist_to_fm ilist) →
        ∃ v, MEM (v, k) ilist := by
  intro k l h
  change (FLOOKUP (alist_to_fm l) k).isSome = true at h
  cases e : FLOOKUP (alist_to_fm l) k with
  | none => simp [e] at h
  | some v => exact ⟨_,FLOOKUP_alist_to_fm_MEM _ _ _ e⟩

/- HOL4: ∀v ilist.
    v ∈ FRANGE (alist_to_fm ilist) ⇒
    ∃k. MEM (v, k) ilist -/
theorem alist_to_fm_FRANGE_MEM {α β : Type} [Nonempty α] :
    ∀ v (ilist : List (α × β)),
        v ∈ FRANGE (alist_to_fm ilist) →
        ∃ k, MEM (v, k) ilist := by
  rintro v l ⟨k,h,rfl⟩
  apply Exists.intro k
  apply FLOOKUP_alist_to_fm_MEM
  change ((alist_to_fm l).look k).isSome = true at h
  unfold FLOOKUP FAPPLY
  cases e : (alist_to_fm l).look k <;> simp_all

/- HOL4: ∀fm k v k1 v1.
    FLOOKUP (fm \\ k1) k = SOME v ⇒
    FLOOKUP (fm |+ (k1, v1)) k = SOME v -/
theorem FLOOKUP_fm_DOMSUB_FUPDATE {α β : Type} :
    ∀ (fm : fmap α β) k v k1 v1,
        FLOOKUP (fdomsub fm k1) k = some v →
        FLOOKUP (FUPDATE fm (k1, v1)) k = some v := by
  intro fm k v a w
  by_cases h : k = a <;> simp [FLOOKUP,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,FUPDATE,h]

/- HOL4: ∀fm tm' n nV ty k w.
    n ≠ nV ∧
    type_ok (tysof sig) ty ∧
    term_ok sig tm' ∧
    (∀v. v ∈ FDOM fm ⇒ ∃x ty. v = Var x ty ∧ x ≠ n) ∧
    (∀v. v ∈ FRANGE fm ⇒ ∃n ty. v = Var n ty) ∧
    (∀v. v ∈ FRANGE fm ⇒ term_ok sig v) ∧
    FLOOKUP (fm \\ Var n ty) k = SOME w ∧
    VFREE_IN (Var n ty) w ∧
    VFREE_IN k tm' ⇒
    MEM n (tm_names (VSUBSTfm (fm |+ (Var n ty,Var nV ty)) tm')) -/
theorem tm_names_VSUBSTfm_fupdate (sig : SIG) :
    ∀ fm tm' n nV ty k w,
        n ≠ nV ∧
        type_ok (tysof sig) ty ∧
        term_ok sig tm' ∧
        (∀ v, v ∈ FDOM fm → ∃ x ty, v = Var x ty ∧ x ≠ n) ∧
        (∀ v, v ∈ FRANGE fm → ∃ n ty, v = Var n ty) ∧
        (∀ v, v ∈ FRANGE fm → term_ok sig v) ∧
        FLOOKUP (fdomsub fm (Var n ty)) k = some w ∧
        VFREE_IN (Var n ty) w ∧
        VFREE_IN k tm' →
        MEM n (tm_names (VSUBSTfm (FUPDATE fm (Var n ty, Var nV ty)) tm')) := by
  rintro f t n y u k w ⟨_,_,p,d,r,_,e,q,m⟩
  have look : ∀ (f : fmap term term) k v, FLOOKUP f k = some v ↔ k ∈ FDOM f ∧ FAPPLY f k = v := by
    intro a b c
    change a.look b = some c ↔ (a.look b).isSome = true ∧ _
    unfold FAPPLY
    cases a.look b <;> simp
  let g := FUPDATE f (Var n u,Var y u)
  have dom : ∀ v, v ∈ FDOM g → ∃ x a, v = Var x a := by
    intro v h
    by_cases b : v = Var n u
    · exact ⟨_,_,b⟩
    · change (FLOOKUP g v).isSome = true at h
      rw [FLOOKUP_FUPDATE,if_neg b] at h
      obtain ⟨x,a,z,_⟩ := d v h
      exact ⟨_,_,z⟩
  have ran : ∀ v, v ∈ FRANGE g → ∃ x a, v = Var x a := by
    rintro v ⟨l,h⟩
    have z := (look ..).mpr h
    rw [FLOOKUP_FUPDATE] at z
    split at z
    · cases z; exact ⟨_,_,rfl⟩
    · exact r v ⟨_,(look ..).mp z⟩
  apply FVs_in_tm_names _ n u
  rw [VSUBSTfm_FVs sig t g ⟨p,ran,dom⟩]
  exact .inr (exists_free_in_fm_map sig t g n u ⟨p,⟨k,w,FLOOKUP_fm_DOMSUB_FUPDATE _ _ _ _ _ e,q,m⟩,ran,dom⟩)

/- HOL4: ∀tm fm n.
    term_ok sig tm ∧
    (∀v. v ∈ FDOM fm ⇒ ∃x ty. v = Var x ty ∧ x ≠ n) ∧
    (∀v. v ∈ FRANGE fm ⇒ ∃n ty. v = Var n ty) ∧
    (∀v. v ∈ FRANGE fm ⇒ term_ok sig v) ∧
    MEM n (tm_names tm) ⇒
    MEM n (tm_names (VSUBSTfm fm tm)) -/
theorem tm_names_vsubstfm_different_name (sig : SIG) :
    ∀ tm fm n,
        term_ok sig tm ∧
        (∀ v, v ∈ FDOM fm → ∃ x ty, v = Var x ty ∧ x ≠ n) ∧
        (∀ v, v ∈ FRANGE fm → ∃ n ty, v = Var n ty) ∧
        (∀ v, v ∈ FRANGE fm → term_ok sig v) ∧
        MEM n (tm_names tm) →
        MEM n (tm_names (VSUBSTfm fm tm)) := by
  intro t
  induction t with
  | Const => simp [tm_names,MEM]
  | Var x u =>
    rintro f n ⟨p,d,r,q,m⟩
    simp [tm_names,MEM] at m
    subst n
    apply FVs_in_tm_names _ x u
    rw [VSUBSTfm_FVs sig _ _ ⟨p,r,by
      intro v h
      obtain ⟨a,b,e,_⟩ := d v h
      exact ⟨a,b,e⟩⟩]
    refine .inl ⟨.inl rfl,?_⟩
    intro h
    obtain ⟨a,b,e,z⟩ := d (Var x u) h
    cases e; contradiction
  | Comb a b ia ib =>
    rintro f n ⟨p,d,r,q,m⟩
    rw [term_ok] at p
    simp only [VSUBSTfm,tm_names,MEM,List.mem_append] at m ⊢
    exact m.imp (fun h => ia f n ⟨p.1,d,r,q,h⟩) (fun h => ib f n ⟨p.2.1,d,r,q,h⟩)
  | Abs v b _ ih =>
    rintro f n ⟨p,d,r,q,m⟩
    rw [term_ok] at p
    obtain ⟨x,u,rfl,a,p⟩ := p
    simp [tm_names,MEM] at m
    let g := fdomsub f (Var x u)
    have sub : ∀ k, k ∈ FDOM g → k ∈ FDOM f ∧ FAPPLY g k = FAPPLY f k := by
      intro k h
      change (g.look k).isSome = true at h
      unfold FAPPLY
      simp only [g,fdomsub,DRESTRICT] at h ⊢
      split at h
      · rename_i e
        exact ⟨h,by simp [e]⟩
      · contradiction
    have rg : ∀ v, v ∈ FRANGE g → v ∈ FRANGE f := by
      rintro v ⟨k,h,e⟩
      exact ⟨k,(sub k h).1,(sub k h).2.symm.trans e⟩
    rw [VSUBSTfm]
    dsimp only [dest_var]
    split
    · rename_i h
      obtain ⟨k,w,h,c,j⟩ := h
      let y := VARIANT (VSUBSTfm g b) (explode x) u
      simp only [tm_names,MEM,List.mem_append]
      by_cases z : n = y
      · exact .inl (by simp [z,y,g])
      right
      by_cases e : n = x
      · subst n
        have eq : g = f := by
          have hn : f.look (Var x u) = none := by
            cases l : f.look (Var x u) with
            | none => rfl
            | some v =>
              obtain ⟨_,_,e,ne⟩ := d (Var x u) (by change (f.look (Var x u)).isSome = true; simp [l])
              cases e; contradiction
          have ext : ∀ a b : fmap term term, (∀ k, a.look k = b.look k) → a = b := by
            rintro ⟨a,h⟩ ⟨b,q⟩ e
            cases funext e; rfl
          apply ext; intro t
          by_cases s : t = Var x u <;> simp [g,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,s,hn]
        change MEM x (tm_names (VSUBSTfm (FUPDATE g (Var x u,Var y u)) b))
        rw [eq]
        exact tm_names_VSUBSTfm_fupdate sig f b x y u k w ⟨z,a,p,d,r,q,h,c,j⟩
      · apply ih
        refine ⟨p,?_,?_,?_,m.resolve_left e⟩
        · intro v hv
          change (FLOOKUP (FUPDATE g (Var x u,Var y u)) v).isSome = true at hv
          rw [FLOOKUP_FUPDATE] at hv
          split at hv
          · exact ⟨_,_,by assumption,Ne.symm e⟩
          · exact d v (sub v hv).1
        · rintro v ⟨i,hi,hv⟩
          by_cases s : i = Var x u
          · simp [FAPPLY,FUPDATE,s] at hv; exact ⟨_,_,hv.symm⟩
          · apply r; apply rg
            exact ⟨i,by simpa [Membership.mem,FDOM,FUPDATE,s] using hi,by simpa [FAPPLY,FUPDATE,s] using hv⟩
        · rintro v ⟨i,hi,hv⟩
          by_cases s : i = Var x u
          · simp [FAPPLY,FUPDATE,s] at hv; rw [← hv,term_ok]; exact a
          · apply q; apply rg
            exact ⟨i,by simpa [Membership.mem,FDOM,FUPDATE,s] using hi,by simpa [FAPPLY,FUPDATE,s] using hv⟩
    · simp only [tm_names,MEM,List.mem_append]
      rcases m with e|m
      · left; simp [e]
      · exact .inr (ih g n ⟨p,fun v h => d v (sub v h).1,fun v h => r v (rg v h),fun v h => q v (rg v h),m⟩)

/- HOL4: ∀tm ilist n.
    term_ok sig tm ∧
    (∀v. MEM v ilist ⇒ ∃x1 x2 ty. v = (Var x1 ty, Var x2 ty) ∧
                                  n ≠ x2 ∧ term_ok sig (Var x1 ty)) ∧
    ALL_DISTINCT (MAP SND ilist) ∧
    MEM n (tm_names tm) ⇒
    MEM n (tm_names (VSUBST ilist tm)) -/
theorem tm_names_vsubst_different_name (sig : SIG) :
    ∀ tm ilist n,
        term_ok sig tm ∧
        (∀ v, MEM v ilist → ∃ x1 x2 ty, v = (Var x1 ty, Var x2 ty) ∧
                                      n ≠ x2 ∧ term_ok sig (Var x1 ty)) ∧
        ALL_DISTINCT (MAP Prod.snd ilist) ∧
        MEM n (tm_names tm) →
        MEM n (tm_names (VSUBST ilist tm)) := by
  rintro t l n ⟨p,h,d,m⟩
  rw [VSUBST_VSUBSTfm sig _ _ ⟨d,p⟩]
  apply tm_names_vsubstfm_different_name sig
  refine ⟨p,?_,?_,?_,m⟩
  · intro v k
    obtain ⟨b,r⟩ := alist_to_fm_FDOM_MEM _ _ k
    obtain ⟨x,y,u,e,g,_⟩ := h _ r
    cases e; exact ⟨_,_,rfl,g.symm⟩
  · intro v k
    obtain ⟨b,r⟩ := alist_to_fm_FRANGE_MEM _ _ k
    obtain ⟨x,y,u,e,_⟩ := h _ r
    cases e; exact ⟨_,_,rfl⟩
  · intro v k
    obtain ⟨b,r⟩ := alist_to_fm_FRANGE_MEM _ _ k
    obtain ⟨x,y,u,e,_,a⟩ := h _ r
    cases e; exact a

/- HOL4: Comb t1 t2 has_type ty ⇔
    ∃dty. t1 has_type Fun dty ty ∧
          t2 has_type dty -/
theorem has_type_comb (t1 t2 : term) (ty : type) :
    has_type (Comb t1 t2) ty ↔ ∃ dty, has_type t1 (Fun dty ty) ∧ has_type t2 dty := by
  constructor
  · intro h; cases h; exact ⟨_,by assumption,by assumption⟩
  · rintro ⟨_,a,b⟩; exact .comb a b

/- HOL4: ∀a b.
    a has_type b ⇒ typeof a = b -/
theorem has_type_typeof :
    ∀ a b,
        has_type a b → typeof a = b := by
  exact WELLTYPED_LEMMA

/- HOL4: esubsts_ok sig σ ⇒
  ty_esubst σ (Fun ty1 ty2) = Fun (ty_esubst σ ty1) (ty_esubst σ ty2) -/
theorem ty_esubst_fun (sig : SIG) (σ : ESub) (ty1 ty2 : type) :
    esubsts_ok sig σ →
      ty_esubst σ (Fun ty1 ty2) = Fun (ty_esubst σ ty1) (ty_esubst σ ty2) := by
  intro h
  have m := h.2.2.1
  change ¬ (FLOOKUP σ.1 (mlit "fun")).isSome = true at m
  simp only [Fun,ty_esubst]
  cases e : FLOOKUP σ.1 (mlit "fun") <;> simp_all

/- HOL4: ∀tm.
    esubsts_ok sig σ ∧
    tm has_type Fun dty ty ⇒
    codomain (ty_esubst σ (typeof tm)) = ty_esubst σ (codomain (typeof tm)) -/
theorem codomain_ty_esubst (sig : SIG) (σ : ESub) (dty ty : type) :
    ∀ tm,
        esubsts_ok sig σ ∧
        has_type tm (Fun dty ty) →
        codomain (ty_esubst σ (typeof tm)) = ty_esubst σ (codomain (typeof tm)) := by
  rintro t ⟨h,p⟩
  rw [has_type_typeof _ _ p,ty_esubst_fun sig _ _ _ h,codomain_def,codomain_def]

/- HOL4: ∀tm ilist.
    term_ok sig tm ∧
    (∀v1 v2. MEM (v1, v2) ilist ⇒ ∃n1 n2 ty. v1 = Var n1 ty ∧ v2 = Var n2 ty) ⇒
    typeof (VSUBST ilist tm) = typeof tm -/
theorem typeof_vsubst (sig : SIG) :
    ∀ tm ilist,
        term_ok sig tm ∧
        (∀ v1 v2, MEM (v1, v2) ilist → ∃ n1 n2 ty, v1 = Var n1 ty ∧ v2 = Var n2 ty) →
        typeof (VSUBST ilist tm) = typeof tm := by
  rintro t l ⟨h,g⟩
  apply has_type_typeof
  apply vsubst_has_type
  refine ⟨(WELLTYPED t).mp (term_ok_welltyped _ _ h),fun s r m => ?_⟩
  obtain ⟨x,y,u,rfl,rfl⟩ := g _ _ m
  exact ⟨_,_,rfl,.var⟩

/- HOL4: ∀tm ilist.
    term_ok sig tm ∧
    (∀v1 v2. MEM (v1, v2) ilist ⇒ ∃n1 n2 ty. v1 has_type ty ∧ v2 = Var n2 ty) ⇒
    typeof (VSUBST ilist tm) = typeof tm -/
theorem typeof_vsubst1 {α : Type} [Nonempty α] (sig : SIG) :
    ∀ tm ilist,
        term_ok sig tm ∧
        (∀ v1 v2, MEM (v1, v2) ilist → ∃ n1 : α, ∃ n2 ty, has_type v1 ty ∧ v2 = Var n2 ty) →
        typeof (VSUBST ilist tm) = typeof tm := by
  rintro t l ⟨h,g⟩
  apply has_type_typeof
  apply vsubst_has_type
  refine ⟨(WELLTYPED t).mp (term_ok_welltyped _ _ h),fun s r m => ?_⟩
  obtain ⟨_,y,u,p,e⟩ := g _ _ m
  exact ⟨_,_,e,p⟩

/- HOL4: ∀tm ilist.
    term_ok sig tm ∧
    (∀v1 v2. MEM (v1, v2) ilist ⇒ ∃n1 n2 ty. v1 = Var n1 ty ∧ v2 = Var n2 ty) ∧
    (∃vin. MEM (vin, Var n ty) ilist) ∧
    (∀vout vin. MEM (vin, vout) ilist ⇒ vin ≠ Var n ty) ⇒
    ¬VFREE_IN (Var n ty) (VSUBST ilist tm) -/
theorem VFREE_IN_VSUBST_OUT (sig : SIG) (n : mlstring) (ty : type) :
    ∀ tm ilist,
        term_ok sig tm ∧
        (∀ v1 v2, MEM (v1, v2) ilist → ∃ n1 n2 ty, v1 = Var n1 ty ∧ v2 = Var n2 ty) ∧
        (∃ vin, MEM (vin, Var n ty) ilist) ∧
        (∀ vout vin, MEM (vin, vout) ilist → vin ≠ Var n ty) →
        ¬ VFREE_IN (Var n ty) (VSUBST ilist tm) := by
  rintro t l ⟨h,g,⟨a,m⟩,ne⟩ p
  obtain ⟨x,u,_,q⟩ := (VFREE_IN_VSUBST _ _ _ _ (term_ok_welltyped _ _ h)).mp p
  let k := Var x u
  have bad : ¬ MEM (REV_ASSOCD k l k,k) l := by
    intro hm
    obtain ⟨y,z,w,e,_⟩ := g _ _ hm
    change VFREE_IN _ (REV_ASSOCD k l k) at q
    rw [e,VFREE_IN] at q
    exact ne _ _ hm (e.trans q)
  have eq := (REV_ASSOCD_MEM l k k).resolve_left bad
  change VFREE_IN _ (REV_ASSOCD k l k) at q
  rw [eq] at q
  change k = Var n ty at q
  exact ((rev_assocd_default_cases k l k eq).resolve_left (by rwa [eq] at bad)) ⟨a,by rw [q]; exact m⟩

/- HOL4: ∀tm ilist.
    term_ok sig tm ∧
    (∀v1 v2. MEM (v1, v2) ilist ⇒ v1 = v2 ∧ ∃n ty. v1 = Var n ty) ⇒
    VSUBST ilist tm = tm -/
theorem VSUBST_ID (sig : SIG) :
    ∀ tm ilist,
        term_ok sig tm ∧
        (∀ v1 v2, MEM (v1, v2) ilist → v1 = v2 ∧ ∃ n ty, v1 = Var n ty) →
        VSUBST ilist tm = tm := by
  intro t
  induction t with
  | Var x u =>
    rintro l ⟨p,h⟩
    rw [VSUBST]
    apply REV_ASSOCD_EQ_DEFAULT_i
    intro v
    exact or_iff_not_imp_left.mpr fun m => (h _ _ (not_not.mp m)).1
  | Const _ _ => intro l _; rfl
  | Comb a b ia ib =>
    intro l
    rw [term_ok,VSUBST]
    rintro ⟨⟨p,q,_⟩,g⟩
    rw [ia l ⟨p,g⟩,ib l ⟨q,g⟩]
  | Abs v b _ ih =>
    intro l
    rw [term_ok]
    rintro ⟨⟨x,t,rfl,_,p⟩,g⟩
    rw [VSUBST]
    dsimp only
    rw [if_neg]
    · congr 1
      exact ih _ ⟨p,fun a k m => g _ _ ((Aux.PartA.filterMem _ _ _).mp m).1⟩
    · intro h
      obtain ⟨⟨a,k⟩,m,w,_⟩ := Aux.PartA.existsMem.mp h
      obtain ⟨s,ne⟩ := (Aux.PartA.filterMem _ _ _).mp m
      obtain ⟨rfl,n,u,rfl⟩ := g _ _ s
      exact ne w

/- HOL4: ∀env σ avds tm.
    esubsts_ok sig σ ∧
    (∀k v. MEM (v, k) env ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    term_ok sig tm ⇒
    (∀e. esubst_ty0 env σ avds tm = error e ⇒
       ∃n typ1 typ2.
         (n, typ1) ∈ FVs tm ∧
         ty_esubst σ typ1 = ty_esubst σ typ2 ∧
         typ1 ≠ typ2 ∧
         REV_ASSOCD (Var n (ty_esubst σ typ1)) env (Var n typ1) = Var n typ2 ∧
         e = Var n (ty_esubst σ typ1)) ∧
    (∀n typ1 typ2.
       (n, typ1) ∈ FVs tm ∧
       ty_esubst σ typ1 = ty_esubst σ typ2 ∧
       typ1 ≠ typ2 ∧
       REV_ASSOCD (Var n (ty_esubst σ typ1)) env (Var n typ1) = Var n typ2
       ⇒ ∃e. esubst_ty0 env σ avds tm = error e) ∧
    (∀subst_tm. esubst_ty0 env σ avds tm = return subst_tm ⇒
                typeof subst_tm = ty_esubst σ (typeof tm) ∧
                (∀n. MEM n (tm_names tm) ⇒ MEM n (tm_names subst_tm))) -/
theorem esubst_ty0_impossible1 (sig : SIG) :
    ∀ env σ avds tm,
        esubsts_ok sig σ ∧
        (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        term_ok sig tm →
        (∀ e, esubst_ty0 env σ avds tm = errorMonad.error.error e →
           ∃ n typ1 typ2,
             (n, typ1) ∈ FVs tm ∧
             ty_esubst σ typ1 = ty_esubst σ typ2 ∧
             typ1 ≠ typ2 ∧
             REV_ASSOCD (Var n (ty_esubst σ typ1)) env (Var n typ1) = Var n typ2 ∧
             e = Var n (ty_esubst σ typ1)) ∧
        (∀ n typ1 typ2,
           (n, typ1) ∈ FVs tm ∧
           ty_esubst σ typ1 = ty_esubst σ typ2 ∧
           typ1 ≠ typ2 ∧
           REV_ASSOCD (Var n (ty_esubst σ typ1)) env (Var n typ1) = Var n typ2
           → ∃ e, esubst_ty0 env σ avds tm = errorMonad.error.error e) ∧
        (∀ subst_tm, esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
                    typeof subst_tm = ty_esubst σ (typeof tm) ∧
                    (∀ n, MEM n (tm_names tm) → MEM n (tm_names subst_tm))) := by
  rintro l σ a t ⟨g,f,p⟩
  let K := fun x u => Var x (ty_esubst σ u)
  let bad := fun (l : List (term × term)) x u => REV_ASSOCD (K x u) l (Var x u) ≠ Var x u
  let good := fun (l : List (term × term)) t =>
    ∀ x u, (x,u) ∈ FVs t → ¬ bad l x u
  let spec := fun l t (r : errorMonad.error term term) =>
    match r with
    | .error e => ∃ x u, (x,u) ∈ FVs t ∧ bad l x u ∧ e = K x u
    | .return s => good l t ∧ typeof s = ty_esubst σ (typeof t) ∧
        ∀ n, MEM n (tm_names t) → MEM n (tm_names s)
  have main : ∀ t l, term_ok sig t → spec l t (esubst_ty0 l σ a t) := by
    intro b
    induction b using (_root_.measure holSyntax.sizeof).wf.induction with
    | h b ih =>
      intro i q
      rw [esubst_ty0.eq_def]
      cases b with
      | Var x u =>
        dsimp only
        split
        · rename_i e
          exact ⟨by simp [good,bad,K,FVs,Membership.mem,INSERT,EMPTY,e],rfl,fun _ m => m⟩
        · exact ⟨x,u,.inl rfl,by assumption,rfl⟩
      | Const x u => exact ⟨fun _ _ h => False.elim h,rfl,fun _ m => m⟩
      | Comb b c =>
        rw [term_ok] at q
        have hb := ih b (by change holSyntax.sizeof b < holSyntax.sizeof (Comb b c); simp [holSyntax.sizeof]; omega) i q.1
        have hc := ih c (by change holSyntax.sizeof c < holSyntax.sizeof (Comb b c); simp [holSyntax.sizeof]; omega) i q.2.1
        dsimp only
        cases eb : esubst_ty0 i σ a b <;> rw [eb] at hb
        case error =>
          obtain ⟨x,u,m,h,e⟩ := hb
          exact ⟨x,u,.inl m,h,e⟩
        case «return» =>
          cases ec : esubst_ty0 i σ a c <;> rw [ec] at hc
          case error =>
            obtain ⟨x,u,m,h,e⟩ := hc
            exact ⟨x,u,.inr m,h,e⟩
          case «return» =>
            obtain ⟨gb,tb,nb⟩ := hb
            obtain ⟨gc,_,nc⟩ := hc
            refine ⟨fun x u h => Or.elim h (gb x u) (gc x u),?_,fun n h =>
              List.mem_append.mpr ((List.mem_append.mp h).imp (nb n) (nc n))⟩
            obtain ⟨_,ht⟩ := q.2.2
            cases ht with
            | comb h _ =>
              simp only [errorMonad.bind,typeof,tb]
              exact codomain_ty_esubst sig σ _ _ b ⟨g,h⟩
      | Abs v b =>
        rw [term_ok] at q
        obtain ⟨x,u,rfl,k,q⟩ := q
        let ext := fun y => (Var y u,K y u)::i
        have recB : ∀ s j, holSyntax.sizeof s = holSyntax.sizeof b → term_ok sig s →
            spec j s (esubst_ty0 j σ a s) := by
          intro s j e
          exact ih s (by change holSyntax.sizeof s < holSyntax.sizeof (Abs (Var x u) b); simp [holSyntax.sizeof,e]) j
        have mem : ∀ z w, (z,w) ∈ FVs (Abs (Var x u) b) ↔ (z,w) ∈ FVs b ∧ (z ≠ x ∨ w ≠ u) := by
          intro z w
          simp [FVs,Membership.mem,DIFF,INSERT,EMPTY]; grind
        have liftG : ∀ y s, good (ext y) s →
            (∀ z w, (z,w) ∈ FVs (Abs (Var x u) b) → (z,w) ∈ FVs s ∧ (z ≠ y ∨ w ≠ u)) →
            good i (Abs (Var x u) b) := by
          intro y s h d z w m
          obtain ⟨ms,ne⟩ := d z w m
          have e := h z w ms
          simp only [ext,bad,REV_ASSOCD,not_not] at e ⊢
          split at e <;> grind
        have liftE : ∀ y z w, bad (ext y) z w → K z w ≠ K y u → bad i z w := by
          intro y z w h e
          simpa [ext,bad,REV_ASSOCD,Ne.symm e,e] using h
        dsimp only [dest_var]
        have hb := recB b (ext x) rfl q
        change spec _ _ (littleTheoriesSyntax.try (errorMonad.bind (esubst_ty0 (ext x) σ a b) _) _)
        cases eb : esubst_ty0 (ext x) σ a b <;> rw [eb] at hb
        case «return» s =>
          obtain ⟨h,d,j⟩ := hb
          refine ⟨liftG x b h (fun _ _ m => (mem ..).mp m),?_,?_⟩
          · simp [errorMonad.bind,littleTheoriesSyntax.try,typeof,K,d,ty_esubst_fun sig _ _ _ g]
          · intro n m
            exact List.mem_append.mpr ((List.mem_append.mp m).imp id (j n))
        case error err =>
          obtain ⟨z,w,m,h,rfl⟩ := hb
          simp only [littleTheoriesSyntax.try,errorMonad.bind]
          split
          · rename_i ne
            exact ⟨z,w,(mem ..).mpr ⟨m,by unfold K at ne; grind⟩,liftE x z w h ne,rfl⟩
          rename_i eq
          have zw : z = x ∧ ty_esubst σ w = ty_esubst σ u := by simpa [K] using eq
          have zx := zw.1
          subst z
          have wu : w ≠ u := by rintro rfl; simp [bad,ext,REV_ASSOCD] at h
          have hb0 := recB b [] rfl q
          cases e0 : esubst_ty0 [] σ a b <;> rw [e0] at hb0
          case error =>
            obtain ⟨_,_,_,j,_⟩ := hb0
            exact False.elim (j rfl)
          case «return» s =>
            obtain ⟨_,_,ns⟩ := hb0
            let y := NVARIANT x a s
            let r := VSUBST [(Var y u,Var x u)] b
            have fresh : ∀ d, (y,d) ∉ FVs b := fun d => NVARIANT_esubst_ty0_alt sig b s x d a ⟨ns,q⟩
            have hr := recB r (ext y) (Aux.sizeof_VSUBST _ _ (by simp [MEM])) (term_ok_vsubst_variant sig _ _ _ _ ⟨q,k⟩)
            change spec _ _ (errorMonad.bind (esubst_ty0 (ext y) σ a r) _)
            cases er : esubst_ty0 (ext y) σ a r <;> rw [er] at hr
            case error =>
              obtain ⟨n,d,mr,br,rfl⟩ := hr
              rcases (FVs_VSUBST_CASES sig b n d y x u q).mp mr with ⟨rfl,rfl,_⟩|⟨mb,ne⟩
              · simp [bad,ext,REV_ASSOCD] at br
              · exact ⟨n,d,(mem ..).mpr ⟨mb,ne⟩,liftE y n d br (by simp [K]; grind),rfl⟩
            case «return» v =>
              obtain ⟨gr,tr,nr⟩ := hr
              refine ⟨liftG y r gr ?_,?_,?_⟩
              · intro n d ma
                obtain ⟨mb,ne⟩ := (mem ..).mp ma
                exact ⟨(FVs_VSUBST_CASES sig b n d y x u q).mpr (.inr ⟨mb,ne⟩),.inl (by grind)⟩
              · have rt : typeof r = typeof b := typeof_vsubst sig _ _ ⟨q,by simp [MEM]⟩
                change Fun (ty_esubst σ u) (typeof v) = ty_esubst σ (Fun u (typeof b))
                rw [tr,rt,ty_esubst_fun sig _ _ _ g]
              · intro n mn
                apply List.mem_append.mpr
                right
                apply nr
                by_cases e : n = x
                · subst n; exact FVs_in_tm_names _ _ w (FVs_VSUBST_PRESERVED_VAR sig b x x y w u ⟨q,m,wu⟩)
                · simp [tm_names,MEM,e] at mn
                  apply tm_names_vsubst_different_name sig
                  refine ⟨q,?_,by simp [ALL_DISTINCT,MAP],mn⟩
                  intro v mv
                  simp [MEM] at mv
                  exact ⟨_,_,_,mv,e,k⟩
  have h := main t l p
  cases e : esubst_ty0 l σ a t <;> rw [e] at h
  case error =>
    obtain ⟨x,u,m,b,rfl⟩ := h
    obtain ⟨n,w,eq,d⟩ := f _ _ ((REV_ASSOCD_MEM _ _ _).resolve_right b)
    simp only [K,term.Var.injEq] at eq
    obtain ⟨rfl,eq⟩ := eq
    refine ⟨?_,fun _ _ _ _ => ⟨_,rfl⟩,by simp⟩
    intro v ev
    cases ev
    exact ⟨x,u,w,m,eq,by rintro rfl; exact b d,d,rfl⟩
  case «return» =>
    obtain ⟨j,q,n⟩ := h
    refine ⟨by simp,?_,by rintro _ h; cases h; exact ⟨q,n⟩⟩
    rintro x u w ⟨m,_,ne,eq⟩
    exact False.elim (j x u m (by unfold bad K; grind))

/- HOL4: ∀σ tm.
    esubsts_ok sig σ ∧
    term_ok sig tm ⇒
    ∃v. esubst_ty0 [] σ avds tm = return v -/
theorem esubst_ty0_always_returns (sig : SIG) (avds : List mlstring) :
    ∀ σ tm,
        esubsts_ok sig σ ∧
        term_ok sig tm →
        ∃ v, esubst_ty0 [] σ avds tm = errorMonad.error.return v := by
  rintro σ t ⟨h,p⟩
  apply (neq_error _).mp
  intro e he
  obtain ⟨_,_,_,_,_,n,k,_⟩ := (esubst_ty0_impossible1 sig [] σ avds t ⟨h,by simp [MEM],p⟩).1 e he
  simp [REV_ASSOCD,n] at k

/- HOL4: ∀t1 t2.
    esubsts_ok sig σ ∧
    term_ok sig t1 ∧ term_ok sig t2 ⇒
    esubst σ avds (Comb t1 t2) = Comb (esubst σ avds t1) (esubst σ avds t2) -/
theorem esubst_comb (sig : SIG) (σ : ESub) (avds : List mlstring) :
    ∀ t1 t2,
        esubsts_ok sig σ ∧
        term_ok sig t1 ∧ term_ok sig t2 →
        esubst σ avds (Comb t1 t2) = Comb (esubst σ avds t1) (esubst σ avds t2) := by
  rintro a b ⟨h,p,q⟩
  obtain ⟨u,e⟩ := esubst_ty0_always_returns sig avds σ a ⟨h,p⟩
  obtain ⟨v,f⟩ := esubst_ty0_always_returns sig avds σ b ⟨h,q⟩
  unfold esubst esubst_ty
  rw [esubst_ty0,e,f]
  simp [errorMonad.bind,esubst_tm]

/- HOL4: ∀t1 t2.
    esubsts_ok sig σ ∧
    term_ok sig t1 ∧ term_ok sig t2 ⇒
    esubst_ty σ avds (Comb t1 t2) = Comb (esubst_ty σ avds t1) (esubst_ty σ avds t2) -/
theorem esubst_ty_comb (sig : SIG) (σ : ESub) (avds : List mlstring) :
    ∀ t1 t2,
        esubsts_ok sig σ ∧
        term_ok sig t1 ∧ term_ok sig t2 →
        esubst_ty σ avds (Comb t1 t2) = Comb (esubst_ty σ avds t1) (esubst_ty σ avds t2) := by
  rintro a b ⟨h,p,q⟩
  obtain ⟨u,e⟩ := esubst_ty0_always_returns sig avds σ a ⟨h,p⟩
  obtain ⟨v,f⟩ := esubst_ty0_always_returns sig avds σ b ⟨h,q⟩
  unfold esubst_ty
  rw [esubst_ty0,e,f]
  rfl

/- HOL4: ∀tm tm1.
    esubsts_ok sig (σ,θ) ∧
    term_ok sig tm ∧
    (∀k v. MEM (v,k) env ⇒ ∃n ty. k = Var n (ty_esubst (σ, θ) ty) ∧ v = Var n ty) ∧
    esubst_ty0 env (σ,θ) avds tm = return tm1 ⇒
    typeof tm1 = ty_esubst (σ,θ) (typeof tm) -/
theorem typeof_esubst_ty (sig : SIG) (σ : fmap mlstring (List mlstring × type))
    (θ : fmap mlstring (term × type)) (env : List (term × term)) (avds : List mlstring) :
    ∀ tm tm1,
        esubsts_ok sig (σ, θ) ∧
        term_ok sig tm ∧
        (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst (σ, θ) ty) ∧ v = Var n ty) ∧
        esubst_ty0 env (σ, θ) avds tm = errorMonad.error.return tm1 →
        typeof tm1 = ty_esubst (σ, θ) (typeof tm) := by
  rintro t u ⟨h,p,g,e⟩
  exact ((esubst_ty0_impossible1 sig env _ avds t ⟨h,g,p⟩).2.2 u e).1

/- HOL4: LIST_INSERT h xs ≠ [] -/
theorem LIST_INSERT_EQ_NIL {α : Type} (h : α) (xs : List α) :
    LIST_INSERT h xs ≠ [] := by
  cases xs <;> simp [LIST_INSERT,MEM] <;> split <;> simp

/- HOL4: ∀xs ys. LIST_UNION xs ys = [] ⇔ xs = [] ∧ ys = [] -/
theorem LIST_UNION_EQ_NIL {α : Type} :
    ∀ (xs ys : List α), LIST_UNION xs ys = [] ↔ xs = [] ∧ ys = [] := by
  intro xs ys
  cases xs with
  | nil => simp [LIST_UNION,FOLDR]
  | cons x xs => simp [LIST_UNION,FOLDR,LIST_INSERT_EQ_NIL]

/- HOL4: ∀ty i. is_monomorphic ty ⇒ TYPE_SUBST i ty = ty -/
theorem monomorphic_type_subst :
    ∀ ty i, is_monomorphic ty → TYPE_SUBST i ty = ty := by
  intro t i h
  
  have e : TYPE_SUBST i t = TYPE_SUBST [] t :=
    (TYPE_SUBST_tyvars ..).mpr (by simp [MEM,show tyvars t = [] from h])
  simpa only [TYPE_SUBST_NIL] using e

/- HOL4: ∀tm. welltyped tm ⇒ (tm has_type typ ⇔ typeof tm = typ) -/
theorem typeof_has_type (typ : type) :
    ∀ tm, welltyped tm → (has_type tm typ ↔ typeof tm = typ) := by
  intro t h
  refine ⟨has_type_typeof _ _,fun e => ?_⟩
  rw [← e]
  exact (WELLTYPED t).mp h

/- HOL4: FLOOKUP f1 k = SOME v ⇒ FLOOKUP f2 v = FLOOKUP f2 f1⟨k⟩ -/
theorem FLOOKUP_COMP {α β γ : Type} [Nonempty β] (f1 : fmap α β) (k : α) (v : β) (f2 : fmap β γ) :
    FLOOKUP f1 k = some v → FLOOKUP f2 v = FLOOKUP f2 (FAPPLY f1 k) := by
  unfold FLOOKUP FAPPLY
  cases f1.look k <;> simp <;> grind

/- HOL4: FLOOKUP fm k = SOME v ⇔ k ∈ FDOM fm ∧ fm⟨k⟩ = v -/
theorem FLOOKUP_FAPPLY {α β : Type} [Nonempty β] (fm : fmap α β) (k : α) (v : β) :
    FLOOKUP fm k = some v ↔ k ∈ FDOM fm ∧ FAPPLY fm k = v := by
  change fm.look k = some v ↔ (fm.look k).isSome = true ∧ _
  unfold FAPPLY
  cases fm.look k <;> simp

/- HOL4: ∀ty.
    esubsts_ok sig σ ∧
    type_ok (tysof sig) ty ⇒
    type_ok (tysof sig) (ty_esubst σ ty) -/
theorem esubsts_ok_type_ok (sig : SIG) (σ : ESub) :
    ∀ ty,
        esubsts_ok sig σ ∧
        type_ok (tysof sig) ty →
        type_ok (tysof sig) (ty_esubst σ ty) := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 => simp [ty_esubst,type_ok]
  | case2 n l ih =>
    rw [type_ok,ty_esubst]
    rintro ⟨g,e,h⟩
    have p : ∀ x ∈ l.map (ty_esubst σ), type_ok (tysof sig) x := by
      intro x m
      obtain ⟨a,q,rfl⟩ := List.mem_map.mp m
      exact ih a q ⟨g,Aux.PartA.everyMem.mp h _ q⟩
    cases f : FLOOKUP σ.1 n with
    | none =>
      rw [type_ok]
      exact ⟨by simpa [LENGTH] using e,Aux.PartA.everyMem.mpr p⟩
    | some z =>
      obtain ⟨a,b⟩ := (FLOOKUP_FAPPLY ..).mp f
      obtain ⟨_,ps,body,_,d,_,_,q,_⟩ := g.2.2.2.1 n a
      rw [b] at d
      cases d
      apply type_ok_TYPE_SUBST
      refine ⟨q,Aux.PartA.everyMem.mpr ?_⟩
      intro x m
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
      exact p _ (MEM_ZIP_FST _ _ _ hv)

/- HOL4: ∀l. REV_ASSOCD x (MAP (λ(v, k). (f v, k)) l) d =
      if ∃v0. MEM (v0, x) l then f (REV_ASSOCD x l d) else d -/
theorem REV_ASSOCD_MAP {α β : Type} (x : β) (f : α → α) (d : α) :
    ∀ l, REV_ASSOCD x (MAP (fun (v, k) => (f v, k)) l) d =
          if ∃ v0, MEM (v0, x) l then f (REV_ASSOCD x l d) else d := by
  intro l
  induction l with
  | nil => simp [REV_ASSOCD,MEM]
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    by_cases h : k = x <;> simp [MAP,REV_ASSOCD,MEM,h,eq_comm] at * <;> grind

/- HOL4: TYPE_SUBST [] = I -/
theorem TYPE_SUBST_eta :
    TYPE_SUBST [] = I := by
  exact funext TYPE_SUBST_NIL

/- HOL4: ∀body params vals s.
    set (tyvars body) ⊆ set params ∧
    LENGTH vals = LENGTH params ⇒
    TYPE_SUBST s (TYPE_SUBST (ZIP (vals, MAP Tyvar params)) body) =
    TYPE_SUBST (ZIP (MAP (TYPE_SUBST s) vals, MAP Tyvar params)) body -/
theorem TYPE_SUBST_ZIP_compose :
    ∀ body params vals s,
        SUBSET (LIST_TO_SET (tyvars body)) (LIST_TO_SET params) ∧
        LENGTH vals = LENGTH params →
        TYPE_SUBST s (TYPE_SUBST (ZIP (vals, MAP Tyvar params)) body) =
        TYPE_SUBST (ZIP (MAP (TYPE_SUBST s) vals, MAP Tyvar params)) body := by
  rintro t l v s ⟨p,e⟩
  rw [TYPE_SUBST_compose,TYPE_SUBST_tyvars]
  intro x m
  have n : x ∈ l := p x m
  clear p m
  induction l generalizing v with
  | nil => cases n
  | cons y l ih =>
    cases v with
    | nil => simp [LENGTH] at e
    | cons a v =>
      simp only [LENGTH,List.length_cons,Nat.succ.injEq] at e
      by_cases q : y = x
      · simp [q,MAP,ZIP,PAIR_MAP,REV_ASSOCD,I]
      · have k := ih v e ((List.mem_cons.mp n).resolve_left (Ne.symm q))
        simpa [MAP,ZIP,PAIR_MAP,REV_ASSOCD,I,q] using k

/- HOL4: ∀ty i.
    esubsts_ok (tys, tms) σ ∧
    type_ok tys (TYPE_SUBST i ty) ⇒
    ty_esubst σ (TYPE_SUBST i ty) =
    TYPE_SUBST (MAP (λ(v,k). (ty_esubst σ v,k)) i) (ty_esubst σ ty) -/
theorem ty_esubst_TYPE_SUBST_comm (tys : tysig) (tms : tmsig) (σ : ESub) :
    ∀ ty i,
        esubsts_ok (tys, tms) σ ∧
        type_ok tys (TYPE_SUBST i ty) →
        ty_esubst σ (TYPE_SUBST i ty) =
        TYPE_SUBST (MAP (fun (v, k) => (ty_esubst σ v, k)) i) (ty_esubst σ ty) := by
  intro t i
  induction t using TYPE_SUBST.induct with
  | case1 x =>
    rintro ⟨h,p⟩
    rw [TYPE_SUBST,ty_esubst,TYPE_SUBST,REV_ASSOCD_MAP]
    split
    · rfl
    · rename_i n
      rw [REV_ASSOCD_EQ_DEFAULT_i _ _ _ (fun a => .inl fun m => n ⟨a,m⟩),ty_esubst]
  | case2 x l ih =>
    rw [TYPE_SUBST,type_ok]
    rintro ⟨h,e,p⟩
    let j := MAP (fun (v,k) => (ty_esubst σ v,k)) i
    have z : (MAP (TYPE_SUBST i) l).map (ty_esubst σ) =
        MAP (TYPE_SUBST j) (l.map (ty_esubst σ)) := by
      simp only [MAP,List.map_map]
      exact List.map_congr_left fun a m => ih a m ⟨h,Aux.PartA.everyMem.mp p _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩
    rw [ty_esubst,ty_esubst,z]
    cases f : FLOOKUP σ.1 x with
    | none => simp [TYPE_SUBST,j]
    | some v =>
      obtain ⟨a,b⟩ := (FLOOKUP_FAPPLY ..).mp f
      obtain ⟨u,ps,body,q,d,r,g,_⟩ := h.2.2.2.1 x a
      rw [b] at d
      cases d
      exact (TYPE_SUBST_ZIP_compose body ps (l.map (ty_esubst σ)) j ⟨g,by simp [LENGTH,MAP] at e ⊢; grind⟩).symm

/- HOL4: ∀ty i. esubsts_ok (tys, tms) σ ∧
         type_ok tys (TYPE_SUBST i ty) ⇒
         is_instance (ty_esubst σ ty) (ty_esubst σ (TYPE_SUBST i ty)) -/
theorem ty_esubst_TYPE_SUBST (tys : tysig) (tms : tmsig) (σ : ESub) :
    ∀ ty i, esubsts_ok (tys, tms) σ ∧
             type_ok tys (TYPE_SUBST i ty) →
             is_instance (ty_esubst σ ty) (ty_esubst σ (TYPE_SUBST i ty)) := by
  rintro t i h
  exact ⟨_,ty_esubst_TYPE_SUBST_comm tys tms σ t i h⟩

/- HOL4: term_ok sig (Var x ty) ⇔ type_ok (tysof sig) ty -/
theorem term_ok_var (sig : SIG) (x : mlstring) (ty : type) :
    term_ok sig (Var x ty) ↔ type_ok (tysof sig) ty := by
  rw [term_ok]

/- HOL4: term_ok sig (Comb tm1 tm2) ⇔
    term_ok sig tm1 ∧ term_ok sig tm2 ∧ welltyped (Comb tm1 tm2) -/
theorem term_ok_comb (sig : SIG) (tm1 tm2 : term) :
    term_ok sig (Comb tm1 tm2) ↔
        term_ok sig tm1 ∧ term_ok sig tm2 ∧ welltyped (Comb tm1 tm2) := by
  rw [term_ok]

/- HOL4: term_ok sig (Abs v tm) ⇔
    ∃x ty. v = Var x ty ∧ type_ok (tysof sig) ty ∧ term_ok sig tm -/
theorem term_ok_abs (sig : SIG) (v tm : term) :
    term_ok sig (Abs v tm) ↔
        ∃ x ty, v = Var x ty ∧ type_ok (tysof sig) ty ∧ term_ok sig tm := by
  rw [term_ok]

/- HOL4: «bool» ∉ FDOM (FST σ) ⇒
  ty_esubst σ Bool = Bool -/
theorem ty_esubst_bool {α : Type} (σ : fmap mlstring (List mlstring × type) × α) :
    mlit "bool" ∉ FDOM (Prod.fst σ) →
      ty_esubst σ holSyntax.Bool = holSyntax.Bool := by
  intro m
  change ¬ (FLOOKUP σ.1 (mlit "bool")).isSome = true at m
  simp only [holSyntax.Bool,ty_esubst]
  cases e : FLOOKUP σ.1 (mlit "bool") <;> simp_all

/- HOL4: ∀env σ avds tm subst_tm.
    esubst_ty0 env σ avds tm = return subst_tm ∧
    term_ok sig tm ∧
    esubsts_ok sig σ ∧
    (∀v1 v2. MEM (v1, v2) env ⇒ ∃n ty. v1 = Var n ty ∧ v2 = Var n (ty_esubst σ ty)) ⇒
    term_ok (esubst_sig σ sig) subst_tm -/
theorem esubst_ty0_term_ok (sig : SIG) :
    ∀ env σ avds tm subst_tm,
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm ∧
        term_ok sig tm ∧
        esubsts_ok sig σ ∧
        (∀ v1 v2, MEM (v1, v2) env → ∃ n ty, v1 = Var n ty ∧ v2 = Var n (ty_esubst σ ty)) →
        term_ok (esubst_sig σ sig) subst_tm := by
  intro l σ a t v
  induction t using (_root_.measure holSyntax.sizeof).wf.induction generalizing l v with
  | h t ih =>
    rintro ⟨e,p,g,f⟩
    rw [esubst_ty0.eq_def] at e
    cases t with
    | Var x u =>
      simp only at e
      split at e
      · cases e
        exact esubsts_ok_type_ok sig σ u ⟨g,p⟩
      · contradiction
    | Const x u =>
      cases e
      rw [term_ok] at p ⊢
      obtain ⟨d,h,k,i,rfl⟩ := p
      refine ⟨ty_esubst σ d,?_,esubsts_ok_type_ok sig σ _ ⟨g,k⟩,ty_esubst_TYPE_SUBST sig.1 sig.2 σ d i ⟨g,k⟩⟩
      change (sig.2.look x).map (ty_esubst σ) = _
      change sig.2.look x = _ at h
      rw [h]; rfl
    | Comb x y =>
      rw [term_ok] at p
      dsimp only at e
      cases hx : esubst_ty0 l σ a x <;> cases hy : esubst_ty0 l σ a y <;>
        simp [hx,hy,errorMonad.bind] at e
      subst v
      have r := ih x (by change holSyntax.sizeof x < holSyntax.sizeof (Comb x y); simp [holSyntax.sizeof]; omega) l _ ⟨hx,p.1,g,f⟩
      have s := ih y (by change holSyntax.sizeof y < holSyntax.sizeof (Comb x y); simp [holSyntax.sizeof]; omega) l _ ⟨hy,p.2.1,g,f⟩
      obtain ⟨_,_,u,k⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp p.2.2
      have ff : ∀ m n, MEM (n,m) l → ∃ x t, m = Var x (ty_esubst σ t) ∧ n = Var x t := by
        intro m n z
        obtain ⟨_,_,b,c⟩ := f _ _ z
        exact ⟨_,_,c,b⟩
      rw [term_ok]
      refine ⟨r,s,(WELLTYPED_CLAUSES.2.2.1 ..).mpr ⟨term_ok_welltyped _ _ r,term_ok_welltyped _ _ s,ty_esubst σ u,?_⟩⟩
      rw [typeof_esubst_ty sig σ.1 σ.2 l a x _ ⟨g,p.1,ff,hx⟩,typeof_esubst_ty sig σ.1 σ.2 l a y _ ⟨g,p.2.1,ff,hy⟩,k,ty_esubst_fun sig _ _ _ g]
    | Abs w b =>
      rw [term_ok] at p
      obtain ⟨x,u,rfl,k,q⟩ := p
      have aux : ∀ y t s, holSyntax.sizeof t = holSyntax.sizeof b → term_ok sig t →
          esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a t = errorMonad.error.return s →
          term_ok (esubst_sig σ sig) (Abs (Var y (ty_esubst σ u)) s) := by
        intro y t s d r m
        rw [term_ok]
        refine ⟨_,_,rfl,esubsts_ok_type_ok sig σ _ ⟨g,k⟩,ih t (by change holSyntax.sizeof t < holSyntax.sizeof (Abs (Var x u) b); simp [holSyntax.sizeof,d]) _ _ ⟨m,r,g,?_⟩⟩
        intro w z h
        cases h with
        | head => exact ⟨_,_,rfl,rfl⟩
        | tail _ h => exact f _ _ h
      simp only [dest_var] at e
      cases h : esubst_ty0 ((Var x u,Var x (ty_esubst σ u))::l) σ a b with
      | «return» s =>
        simp [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        subst v
        exact aux x b s rfl q h
      | error bad =>
        simp only [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        split at e
        · contradiction
        cases j : esubst_ty0 [] σ a b with
        | error _ => simp [j,errorMonad.bind] at e
        | «return» t =>
          let y := NVARIANT x a t
          let r := VSUBST [(Var y u,Var x u)] b
          simp only [j,errorMonad.bind] at e
          change errorMonad.bind (esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r) _ = _ at e
          cases m : esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r <;> simp [m,errorMonad.bind] at e
          subst v
          exact aux y r _ (Aux.sizeof_VSUBST _ _ (by simp [MEM])) (term_ok_vsubst_variant sig _ _ _ _ ⟨q,k⟩) m

/- HOL4: ∀σ avds tm subst_tm.
    term_ok sig tm ∧
    esubsts_ok sig σ ⇒
    term_ok (esubst_sig σ sig) (esubst_ty σ avds tm) -/
theorem esubst_ty_term_ok {α : Type} [Nonempty α] (sig : SIG) :
    ∀ σ avds tm (subst_tm : α),
        term_ok sig tm ∧
        esubsts_ok sig σ →
        term_ok (esubst_sig σ sig) (esubst_ty σ avds tm) := by
  rintro σ a t _ ⟨p,h⟩
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig a σ t ⟨h,p⟩
  unfold esubst_ty
  rw [e]
  exact esubst_ty0_term_ok sig [] σ a t v ⟨e,p,h,by simp [MEM]⟩

/- HOL4: ∀tm.
    term_ok sig tm ∧
    esubsts_ok sig σ ∧
    tm has_type Bool ⇒
    esubst_ty σ avds tm has_type Bool -/
theorem esubst_ty_bool (sig : SIG) (σ : ESub) (avds : List mlstring) :
    ∀ tm,
        term_ok sig tm ∧
        esubsts_ok sig σ ∧
        has_type tm holSyntax.Bool →
        has_type (esubst_ty σ avds tm) holSyntax.Bool := by
  rintro t ⟨p,h,k⟩
  apply (typeof_has_type _ _ (term_ok_welltyped _ _ (esubst_ty_term_ok sig σ avds t () ⟨p,h⟩))).mpr
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig avds σ t ⟨h,p⟩
  simp only [esubst_ty,e]
  rw [typeof_esubst_ty sig σ.1 σ.2 [] avds t v ⟨h,p,by simp [MEM],e⟩, has_type_typeof _ _ k]
  exact ty_esubst_bool _ h.2.1

/- HOL4: Const n ty has_type typ ⇒ ty = typ -/
theorem const_has_type_eq (n : mlstring) (ty typ : type) :
    has_type (Const n ty) typ → ty = typ := by
  exact fun h => by cases h; rfl

/- HOL4: ∀tm env.
    esubst_ty0 env σ avds tm = return subst_tm ∧
    esubsts_ok sig σ ∧
    (∀k v. MEM (v,k) env ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    term_ok sig tm ⇒
    typeof subst_tm = ty_esubst σ (typeof tm) -/
theorem esubst_ty0_ty_esubst (σ : ESub) (avds : List mlstring) (subst_tm : term) (sig : SIG) :
    ∀ tm env,
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm ∧
        esubsts_ok sig σ ∧
        (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        term_ok sig tm →
        typeof subst_tm = ty_esubst σ (typeof tm) := by
  rintro t env ⟨e,h,g,p⟩
  exact typeof_esubst_ty sig σ.1 σ.2 env avds t subst_tm ⟨h,p,g,e⟩

/- HOL4: ∀tm ty tm1 tm2 env1 env2.
    term_ok sig tm ∧
    esubsts_ok sig σ ∧
    (∀k v. MEM (v,k) env1 ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    (∀k v. MEM (v,k) env2 ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    esubst_ty0 env1 σ avds tm = return tm1 ∧
    esubst_ty0 env2 σ avds tm = return tm2 ⇒
    typeof tm1 = typeof tm2 -/
theorem esubst_ty0_env_type_invariant {α : Type} [Nonempty α] (sig : SIG) (σ : ESub)
    (avds : List mlstring) :
    ∀ tm (ty : α) tm1 tm2 env1 env2,
        term_ok sig tm ∧
        esubsts_ok sig σ ∧
        (∀ k v, MEM (v, k) env1 → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        (∀ k v, MEM (v, k) env2 → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        esubst_ty0 env1 σ avds tm = errorMonad.error.return tm1 ∧
        esubst_ty0 env2 σ avds tm = errorMonad.error.return tm2 →
        typeof tm1 = typeof tm2 := by
  rintro t _ a b l r ⟨p,h,g,k,e,f⟩
  exact (esubst_ty0_ty_esubst σ avds a sig t l ⟨e,h,g,p⟩).trans (esubst_ty0_ty_esubst σ avds b sig t r ⟨f,h,k,p⟩).symm

/- HOL4: ∀env σ avds tm subst_tm sig.
    term_ok sig tm ∧
    (∀k v. MEM (v,k) env ⇒ ∃n1 ty1 n2 ty2. k = Var n1 ty1 ∧ v = Var n2 ty2) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    sizeof tm = sizeof subst_tm -/
theorem sizeof_esubst_ty0 :
    ∀ env σ avds tm subst_tm sig,
        term_ok sig tm ∧
        (∀ k v, MEM (v, k) env → ∃ n1 ty1 n2 ty2, k = Var n1 ty1 ∧ v = Var n2 ty2) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        sizeof tm = sizeof subst_tm := by
  intro l σ a t v
  induction t using (_root_.measure holSyntax.sizeof).wf.induction generalizing l v with
  | h t ih =>
    rintro sig ⟨p,f,e⟩
    rw [esubst_ty0.eq_def] at e
    cases t with
    | Var x u =>
      simp only at e
      split at e
      · cases e
        rfl
      · contradiction
    | Const x u =>
      cases e; rfl
    | Comb x y =>
      rw [term_ok] at p
      dsimp only at e
      cases hx : esubst_ty0 l σ a x <;> cases hy : esubst_ty0 l σ a y <;>
        simp [hx,hy,errorMonad.bind] at e
      subst v
      have r := ih x (by change holSyntax.sizeof x < holSyntax.sizeof (Comb x y); simp [holSyntax.sizeof]; omega) l _ sig ⟨p.1,f,hx⟩
      have s := ih y (by change holSyntax.sizeof y < holSyntax.sizeof (Comb x y); simp [holSyntax.sizeof]; omega) l _ sig ⟨p.2.1,f,hy⟩
      simp [holSyntax.sizeof,r,s]
    | Abs w b =>
      rw [term_ok] at p
      obtain ⟨x,u,rfl,k,q⟩ := p
      have aux : ∀ y t s, holSyntax.sizeof t = holSyntax.sizeof b → term_ok sig t →
          esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a t = errorMonad.error.return s →
          holSyntax.sizeof (Abs (Var x u) b) = holSyntax.sizeof (Abs (Var y (ty_esubst σ u)) s) := by
        intro y t s d r m
        simp only [holSyntax.sizeof,Nat.add_left_cancel_iff]
        rw [← d]
        refine ih t (by change holSyntax.sizeof t < holSyntax.sizeof (Abs (Var x u) b); simp [holSyntax.sizeof,d]) _ _ sig ⟨r,?_,m⟩
        intro w z h
        cases h with
        | head => exact ⟨_,_,_,_,rfl,rfl⟩
        | tail _ h => exact f _ _ h
      simp only [dest_var] at e
      cases h : esubst_ty0 ((Var x u,Var x (ty_esubst σ u))::l) σ a b with
      | «return» s =>
        simp [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        subst v
        exact aux x b s rfl q h
      | error bad =>
        simp only [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        split at e
        · contradiction
        cases j : esubst_ty0 [] σ a b with
        | error _ => simp [j,errorMonad.bind] at e
        | «return» t =>
          let y := NVARIANT x a t
          let r := VSUBST [(Var y u,Var x u)] b
          simp only [j,errorMonad.bind] at e
          change errorMonad.bind (esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r) _ = _ at e
          cases m : esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r <;> simp [m,errorMonad.bind] at e
          subst v
          exact aux y r _ (Aux.sizeof_VSUBST _ _ (by simp [MEM])) (term_ok_vsubst_variant sig _ _ _ _ ⟨q,k⟩) m

/- HOL4: tysof (esubst_sig σ sig) = tysof sig -/
theorem tysof_esubst_sig {α : Type} (σ : fmap mlstring (List mlstring × type) × α) (sig : SIG) :
    tysof (esubst_sig σ sig) = tysof sig := by
  rfl

/- HOL4: tmsof (esubst_sig σ sig) = ty_esubst σ o_f tmsof sig -/
theorem tmsof_esubst_sig {α : Type} (σ : fmap mlstring (List mlstring × type) × α) (sig : SIG) :
    tmsof (esubst_sig σ sig) = o_f (ty_esubst σ) (tmsof sig) := by
  rfl

/- HOL4: ∀ps obs sids.
    (∃i. obs = MAP (TYPE_SUBST i) ps ∧
         (∀name. REV_ASSOCD (Tyvar name) (FST sids) (Tyvar name) ≠ Tyvar name ⇒
                 REV_ASSOCD (Tyvar name) (FST sids) (Tyvar name) = TYPE_SUBST i (Tyvar name)) ∧
         (∀name. MEM name (SND sids) ⇒ TYPE_SUBST i (Tyvar name) = Tyvar name)) ⇒
    ∃z. tymatch ps obs sids = SOME z -/
theorem tymatch_complete :
    ∀ ps obs sids,
        (∃ i, obs = MAP (TYPE_SUBST i) ps ∧
             (∀ name, REV_ASSOCD (Tyvar name) (Prod.fst sids) (Tyvar name) ≠ Tyvar name →
                     REV_ASSOCD (Tyvar name) (Prod.fst sids) (Tyvar name) = TYPE_SUBST i (Tyvar name)) ∧
             (∀ name, MEM name (Prod.snd sids) → TYPE_SUBST i (Tyvar name) = Tyvar name)) →
        ∃ z, tymatch ps obs sids = some z := by
  intro ps obs si
  induction ps,obs,si using tymatch.induct with
  | case1 => intro; exact ⟨_,by rw [tymatch]⟩
  | case2 l p hn => rintro ⟨i,rfl,_⟩; exact False.elim (hn rfl)
  | case3 l p hn => cases l <;> simp_all [MAP]
  | case4 name ps obs si s ids v hc ih =>
    have he : v = Tyvar name := by by_cases h : v = Tyvar name <;> simp_all
    rintro ⟨i,a,b,c⟩
    obtain ⟨e,f⟩ := List.cons.inj a
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    simp only [hc,if_true,v,s]
    apply ih
    refine ⟨i,f,b,?_⟩
    intro x m
    cases m with
    | head => exact e.symm.trans he
    | tail _ m => exact c _ m
  | case5 name ps ty obs si s ids v hc hne ih =>
    have he : v = Tyvar name := by by_cases h : v = Tyvar name <;> simp_all
    rintro ⟨i,a,b,c⟩
    obtain ⟨e,f⟩ := List.cons.inj a
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    dsimp only [v,s] at hne
    simp only [hc,if_neg hne]
    apply ih
    refine ⟨i,f,?_,c⟩
    intro x
    by_cases h : name = x
    · subst x; simp [REV_ASSOCD,he,e]
    · simpa [REV_ASSOCD,he,h,s] using b x
  | case6 name ps obs si s ids v u hc ih =>
    rintro ⟨i,a,b,c⟩
    obtain ⟨e,f⟩ := List.cons.inj a
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    simp only [hc,if_true,v,s]
    exact ih ⟨i,f,b,c⟩
  | case7 name ps ty obs si s ids v u hc hn =>
    rintro ⟨i,a,b,c⟩
    obtain ⟨e,f⟩ := List.cons.inj a
    exfalso
    apply hn
    rw [e]
    by_cases h : v = Tyvar name
    · by_cases m : MEM name ids
      · simp [h,m] at hc
        exact hc.symm.trans (c name m).symm
      · simp [h,m] at hc
    · simp [h] at hc
      exact hc.symm.trans (b name h)
  | case8 a ps c b obs si ih =>
    rintro ⟨i,m,h,g⟩
    simp [MAP,TYPE_SUBST] at m
    rw [tymatch,if_pos rfl]
    exact ih ⟨i,by simp [MAP,m],h,g⟩
  | case9 c a ps d b obs si hn => simp [MAP,TYPE_SUBST,Ne.symm hn]
  | case10 xs ys si _ hx hy hv ha =>
    rintro ⟨i,rfl,_⟩
    cases xs with
    | nil => contradiction
    | cons a l => cases a <;> simp [MAP,TYPE_SUBST] at * <;> grind

/- HOL4: ∀ty1 ty2.
    (∃i. TYPE_SUBST i ty1 = ty2) ⇒
    ∃s. match_type ty1 ty2 = SOME s -/
theorem match_type_complete :
    ∀ ty1 ty2,
        (∃ i, TYPE_SUBST i ty1 = ty2) →
        ∃ s, match_type ty1 ty2 = some s := by
  rintro a b ⟨i,rfl⟩
  obtain ⟨z,h⟩ := tymatch_complete [a] [TYPE_SUBST i a] ([],[]) ⟨i,rfl,by simp [REV_ASSOCD],by simp [MEM]⟩
  exact ⟨z.1,by rw [match_type,h]; rfl⟩

/- HOL4: ∀tm ty subst_tm env sig.
    term_ok sig tm ∧
    esubsts_ok sig σ ∧
    is_std_sig sig ∧
    (∀k v. MEM (v,k) env ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    typeof (esubst_tm σ subst_tm) = typeof subst_tm -/
theorem typeof_esubst_tm_esubst_ty0 {α : Type} [Nonempty α] (σ : ESub) (avds : List mlstring) :
    ∀ tm (ty : α) subst_tm env sig,
        term_ok sig tm ∧
        esubsts_ok sig σ ∧
        is_std_sig sig ∧
        (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        typeof (esubst_tm σ subst_tm) = typeof subst_tm := by
  rintro t _ v l sig ⟨p,g,std,f,e⟩
  have a := esubst_ty0_term_ok sig l σ avds t v ⟨e,p,g,by
    intro s u m
    obtain ⟨x,y,b,c⟩ := f u s m
    exact ⟨_,_,c,b⟩⟩
  clear e f p
  revert a
  induction v with
  | Var _ _ => intro; rfl
  | Abs v b _ ih =>
    rw [term_ok]
    rintro ⟨_,_,_,_,p⟩
    rw [esubst_tm,typeof,typeof,ih p]
  | Comb a b ia ib =>
    rw [term_ok]
    rintro ⟨p,_,_⟩
    rw [esubst_tm,typeof,typeof,ia p]
  | Const x t =>
    rw [term_ok]
    rintro ⟨d,p,z,i,rfl⟩
    rw [esubst_tm]
    split
    · rfl
    · rename_i r u e
      have m := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨v,s,w,a,b,c,_,_,k,f⟩ := g.2.2.2.2 x m.1
      rw [m.2] at b
      cases b; subst v
      change (sig.2.look x).map (ty_esubst σ) = some d at p
      unfold FLOOKUP at a
      rw [a] at p
      cases p
      obtain ⟨j,b⟩ := match_type_complete (ty_esubst σ u) _ ⟨i,rfl⟩
      rw [b]
      have wt := term_ok_welltyped _ _ k
      have ok := term_ok_type_ok _ _ ⟨esubst_sig_is_std_sig sig σ ⟨g,std⟩,k⟩
      rw [f] at ok
      have h := match_type_SOME _ _ _ (type_ok_arities_match _ _ _ ⟨ok,z⟩) b
      exact has_type_typeof _ _ (INST_HAS_TYPE _ _ _ _ ⟨(WELLTYPED _).mp wt,by rw [f,h,typeof]⟩)

/- HOL4: (∀x. MEM x l ⇒ f x = g x) ⇒
  FOLDR (λx acc. LIST_UNION (f x) acc) b l =
  FOLDR (λx acc. LIST_UNION (g x) acc) b l -/
theorem FOLDR_LIST_UNION_CONG {α β : Type} (l : List α) (f g : α → List β) (b : List β) :
    (∀ x, MEM x l → f x = g x) →
      FOLDR (fun x acc => LIST_UNION (f x) acc) b l =
      FOLDR (fun x acc => LIST_UNION (g x) acc) b l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    simp only [FOLDR,List.foldr_cons]
    unfold FOLDR at ih
    rw [h a (.head _),ih (fun x m => h _ (.tail _ m))]

/- HOL4: ∀l k d. MEM k (MAP SND l) ⇒ MEM (REV_ASSOCD k l d, k) l -/
theorem REV_ASSOCD_MEM_IMP {α β : Type} :
    ∀ (l : List (α × β)) k d, MEM k (MAP Prod.snd l) → MEM (REV_ASSOCD k l d, k) l := by
  intro l k d m
  obtain ⟨⟨v,x⟩,p,rfl⟩ := List.mem_map.mp m
  rcases REV_ASSOCD_MEM l x d with h|h
  · exact h
  · rw [h]
    exact (rev_assocd_default_cases _ _ _ h).resolve_right (fun n => n ⟨_,p⟩)

/- HOL4: ∀tm.
    esubsts_ok sig (σ, θ) ∧
    theory_ok (sig, axs) ∧
    term_ok (esubst_sig (σ,θ) sig) tm ⇒
    typeof (esubst_tm (σ,θ) tm) = typeof tm -/
theorem typeof_esubst_tm (sig : SIG) (σ : fmap mlstring (List mlstring × type))
    (θ : fmap mlstring (term × type)) (axs : set term) :
    ∀ tm,
        esubsts_ok sig (σ, θ) ∧
        theory_ok (sig, axs) ∧
        term_ok (esubst_sig (σ, θ) sig) tm →
        typeof (esubst_tm (σ, θ) tm) = typeof tm := by
  rintro t ⟨g,h,p⟩
  have std : is_std_sig sig := h.2.2
  clear h
  revert p
  induction t with
  | Var _ _ => intro; rfl
  | Abs v b _ ih =>
    rw [term_ok]
    rintro ⟨_,_,_,_,p⟩
    rw [esubst_tm,typeof,typeof,ih p]
  | Comb a b ia ib =>
    rw [term_ok]
    rintro ⟨p,_,_⟩
    rw [esubst_tm,typeof,typeof,ia p]
  | Const x t =>
    rw [term_ok]
    rintro ⟨d,p,z,i,rfl⟩
    rw [esubst_tm]
    split
    · rfl
    · rename_i r u e
      have m := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨v,s,w,a,b,c,_,_,k,f⟩ := g.2.2.2.2 x m.1
      rw [m.2] at b
      cases b; subst v
      change (sig.2.look x).map (ty_esubst (σ,θ)) = some d at p
      unfold FLOOKUP at a
      rw [a] at p
      cases p
      obtain ⟨j,b⟩ := match_type_complete (ty_esubst (σ,θ) u) _ ⟨i,rfl⟩
      rw [b]
      have wt := term_ok_welltyped _ _ k
      have ok := term_ok_type_ok _ _ ⟨esubst_sig_is_std_sig sig (σ,θ) ⟨g,std⟩,k⟩
      rw [f] at ok
      have h := match_type_SOME _ _ _ (type_ok_arities_match _ _ _ ⟨ok,z⟩) b
      exact has_type_typeof _ _ (INST_HAS_TYPE _ _ _ _ ⟨(WELLTYPED _).mp wt,by rw [f,h,typeof]⟩)

/- HOL4: ∀ps obs sids z tys.
    tymatch ps obs sids = SOME z ∧
    EVERY (type_ok tys) obs ∧
    EVERY (type_ok tys) (MAP FST (FST sids)) ⇒
    EVERY (type_ok tys) (MAP FST (FST z)) -/
theorem tymatch_type_ok :
    ∀ ps obs sids z tys,
        tymatch ps obs sids = some z ∧
        EVERY (type_ok tys) obs ∧
        EVERY (type_ok tys) (MAP Prod.fst (Prod.fst sids)) →
        EVERY (type_ok tys) (MAP Prod.fst (Prod.fst z)) := by
  intro ps obs si
  induction ps,obs,si using tymatch.induct with
  | case1 => intro z tys; simp [tymatch]; grind
  | case2 l p hn => cases l <;> simp_all [tymatch]
  | case3 l p hn => cases l <;> simp_all [tymatch]
  | case4 name ps obs si s ids v hc ih =>
    intro z tys
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    simp only [hc,if_true,v,s]
    rintro ⟨e,h,p⟩
    exact ih _ _ ⟨e,Aux.PartA.everyMem.mpr (fun x m => Aux.PartA.everyMem.mp h x (.tail _ m)),p⟩
  | case5 name ps ty obs si s ids v hc hne ih =>
    intro z tys
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    dsimp only [v,s] at hne
    simp only [hc,if_neg hne]
    rintro ⟨e,h,p⟩
    apply ih _ _ 
    simp [Aux.PartA.everyMem,MAP] at h p ⊢
    exact ⟨e,h.2,h.1,p⟩
  | case6 name ps obs si s ids v u hc ih =>
    intro z tys
    rw [tymatch]
    simp only [dite_eq_ite,v,s,ids] at hc
    simp only [hc,if_true,v,s]
    rintro ⟨e,h,p⟩
    exact ih _ _ ⟨e,Aux.PartA.everyMem.mpr (fun x m => Aux.PartA.everyMem.mp h x (.tail _ m)),p⟩
  | case7 name ps ty obs si s ids v u hc hn =>
    intro z tys; rw [tymatch]; simp only [dite_eq_ite,v,s,ids] at hc; simp [hc,hn]
  | case8 a ps c b obs si ih =>
    intro z tys
    rw [tymatch,if_pos rfl]
    rintro ⟨e,h,p⟩
    simp [Aux.PartA.everyMem,type_ok] at h
    exact ih _ _ ⟨e,by simp [Aux.PartA.everyMem]; grind,p⟩
  | case9 c a ps d b obs si hn => intro z tys; rw [tymatch]; simp [hn]
  | case10 xs ys si _ hx hy hv ha =>
    cases xs <;> cases ys <;> try contradiction
    rename_i a _ b _
    cases a <;> cases b <;> simp_all [tymatch]

/- HOL4: ∀ty1 ty2 s tys.
    match_type ty1 ty2 = SOME s ∧ type_ok tys ty2 ⇒
    EVERY (type_ok tys) (MAP FST s) -/
theorem match_type_type_ok :
    ∀ ty1 ty2 s tys,
        match_type ty1 ty2 = some s ∧ type_ok tys ty2 →
        EVERY (type_ok tys) (MAP Prod.fst s) := by
  rintro a b s tys ⟨h,p⟩
  unfold match_type at h
  cases e : tymatch [a] [b] ([],[]) with
  | none => rw [e] at h; contradiction
  | some z =>
    rw [e] at h
    change some z.1 = some s at h
    cases h
    exact tymatch_type_ok _ _ _ _ tys ⟨e,by simpa [Aux.PartA.everyMem] using p,by simp [Aux.PartA.everyMem]⟩

/- HOL4: ∀tm. theory_ok (sig, axs) ∧
       esubsts_ok sig σ ∧
       term_ok (esubst_sig σ sig) tm ⇒
       term_ok (esubst_sig σ sig) (esubst_tm σ tm) -/
theorem esubst_tm_preserves_term_ok (sig : SIG) (axs : set term) (σ : ESub) :
    ∀ tm, theory_ok (sig, axs) ∧
           esubsts_ok sig σ ∧
           term_ok (esubst_sig σ sig) tm →
           term_ok (esubst_sig σ sig) (esubst_tm σ tm) := by
  intro t
  induction t with
  | Var _ _ => exact fun h => h.2.2
  | Abs v b _ ih =>
    rw [term_ok,esubst_tm,term_ok]
    rintro ⟨h,g,x,u,rfl,p,q⟩
    exact ⟨_,_,rfl,p,ih ⟨h,g,q⟩⟩
  | Comb a b ia ib =>
    rw [term_ok,esubst_tm,term_ok]
    rintro ⟨h,g,p,q,w⟩
    have u := ia ⟨h,g,p⟩
    have v := ib ⟨h,g,q⟩
    obtain ⟨_,_,k⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp w
    refine ⟨u,v,(WELLTYPED_CLAUSES.2.2.1 ..).mpr ⟨term_ok_welltyped _ _ u,term_ok_welltyped _ _ v,?_⟩⟩
    simpa only [typeof_esubst_tm sig σ.1 σ.2 axs a ⟨g,h,p⟩,typeof_esubst_tm sig σ.1 σ.2 axs b ⟨g,h,q⟩] using k
  | Const x t =>
    rintro ⟨h,g,p⟩
    rw [esubst_tm]
    split
    · exact p
    · rename_i r u e
      rw [term_ok] at p
      obtain ⟨d,p,z,i,rfl⟩ := p
      have m := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨v,s,w,a,b,c,_,_,k,f⟩ := g.2.2.2.2 x m.1
      rw [m.2] at b
      cases b; subst v
      change (sig.2.look x).map (ty_esubst σ) = some d at p
      unfold FLOOKUP at a
      rw [a] at p
      cases p
      obtain ⟨j,b⟩ := match_type_complete (ty_esubst σ u) _ ⟨i,rfl⟩
      rw [b]
      exact term_ok_INST _ _ _ ⟨k,match_type_type_ok _ _ _ _ ⟨b,z⟩⟩

/- HOL4: theory_ok (sig, axs) ∧
  term_ok sig tm ∧
  esubsts_ok sig σ ⇒
  term_ok (esubst_sig σ sig) (esubst σ avds tm) -/
theorem esubst_term_ok (sig : SIG) (axs : set term) (tm : term) (σ : ESub) (avds : List mlstring) :
    theory_ok (sig, axs) ∧
      term_ok sig tm ∧
      esubsts_ok sig σ →
      term_ok (esubst_sig σ sig) (esubst σ avds tm) := by
  rintro ⟨h,p,g⟩
  exact esubst_tm_preserves_term_ok sig axs σ _ ⟨h,g,esubst_ty_term_ok sig σ avds tm () ⟨p,g⟩⟩

/- HOL4: ∀tm.
    theory_ok (sig, axs) ∧
    esubst_ty σ avds tm has_type ty ∧
    term_ok sig tm ∧
    esubsts_ok sig σ ⇒
    esubst σ avds tm has_type ty -/
theorem esubst_has_type (sig : SIG) (axs : set term) (σ : ESub) (avds : List mlstring) (ty : type) :
    ∀ tm,
        theory_ok (sig, axs) ∧
        has_type (esubst_ty σ avds tm) ty ∧
        term_ok sig tm ∧
        esubsts_ok sig σ →
        has_type (esubst σ avds tm) ty := by
  rintro t ⟨h,k,p,g⟩
  apply (typeof_has_type _ _ (term_ok_welltyped _ _ (esubst_term_ok sig axs t σ avds ⟨h,p,g⟩))).mpr
  exact (typeof_esubst_tm sig σ.1 σ.2 axs _ ⟨g,h,esubst_ty_term_ok sig σ avds t () ⟨p,g⟩⟩).trans (has_type_typeof _ _ k)

/- HOL4: ∀tm.
    tm has_type Bool ∧
    esubsts_ok sig σ ∧
    theory_ok (sig, axs) ∧
    term_ok sig tm ⇒
    esubst σ avds tm has_type Bool -/
theorem esubst_has_type_bool (sig : SIG) (σ : ESub) (axs : set term) (avds : List mlstring) :
    ∀ tm,
        has_type tm holSyntax.Bool ∧
        esubsts_ok sig σ ∧
        theory_ok (sig, axs) ∧
        term_ok sig tm →
        has_type (esubst σ avds tm) holSyntax.Bool := by
  rintro t ⟨k,g,h,p⟩
  exact esubst_has_type sig axs σ avds _ t ⟨h,esubst_ty_bool sig σ avds t ⟨p,g,k⟩,p,g⟩

/- HOL4: is_std_sig (tys, tms) ⇒ is_std_sig (tys ⊌ tys1, tms ⊌ tms1) -/
theorem is_std_sig_funion (tys : tysig) (tms : tmsig) (tys1 : tysig) (tms1 : tmsig) :
    is_std_sig (tys, tms) → is_std_sig (FUNION tys tys1, FUNION tms tms1) := by
  rintro ⟨a,b,c⟩
  simp [tysof,tmsof,FLOOKUP] at a b c
  simp [is_std_sig,tysof,tmsof,FLOOKUP,FUNION,a,b,c]

/- HOL4: ∀ty. type_ok ts1 ty ⇒ type_ok (ts1 ⊌ ts2) ty -/
theorem type_ok_weakening (ts1 ts2 : tysig) :
    ∀ ty, type_ok ts1 ty → type_ok (FUNION ts1 ts2) ty := by
  intro t
  induction t using TYPE_SUBST.induct with
  | case1 => simp [type_ok]
  | case2 n l ih =>
    rw [type_ok,type_ok]
    rintro ⟨e,p⟩
    unfold FLOOKUP at e
    exact ⟨by simp [FLOOKUP,FUNION,e],Aux.PartA.everyMem.mpr (fun x m => ih x m (Aux.PartA.everyMem.mp p x m))⟩

/- HOL4: ∀tm. term_ok (tys, tms) tm ⇒ term_ok (tys ⊌ tys1, tms ⊌ tms1) tm -/
theorem term_ok_weakening (tys : tysig) (tms : tmsig) (tys1 : tysig) (tms1 : tmsig) :
    ∀ tm, term_ok (tys, tms) tm → term_ok (FUNION tys tys1, FUNION tms tms1) tm := by
  intro t
  induction t with
  | Var x u => exact type_ok_weakening tys tys1 u
  | Const x u =>
    rw [term_ok,term_ok]
    rintro ⟨d,e,p,q⟩
    simp only [FLOOKUP,tmsof] at e
    exact ⟨d,by simp [FLOOKUP,tmsof,FUNION,e],type_ok_weakening _ _ _ p,q⟩
  | Comb a b ia ib =>
    rw [term_ok,term_ok]
    exact fun h => ⟨ia h.1,ib h.2.1,h.2.2⟩
  | Abs v b _ ih =>
    rw [term_ok,term_ok]
    rintro ⟨x,u,rfl,p,q⟩
    exact ⟨_,_,rfl,type_ok_weakening _ _ _ p,ih q⟩

/- HOL4: welltyped l1 ∧
  welltyped l2 ∧
  typeof l1 = Fun (typeof l2) rty ⇒
  welltyped (Comb l1 l2) -/
theorem welltyped_comb (l1 l2 : term) (rty : type) :
    welltyped l1 ∧
      welltyped l2 ∧
      typeof l1 = Fun (typeof l2) rty →
      welltyped (Comb l1 l2) := by
  rintro ⟨h,p,g⟩
  exact (WELLTYPED_CLAUSES.2.2.1 _ _).mpr ⟨h,p,_,g⟩

/- HOL4: ∀thy h c. (thy, h) |- c ⇒ theory_ok thy -/
theorem proves_theory_ok :
    ∀ thy h c, proves (thy, h) c → theory_ok thy := by
  exact fun thy h c => holSyntaxExtra.proves_theory_ok (thy,h) c

/- HOL4: theory_ok thy1 ∧ (thy2, h) |- c ∧ sigof thy1 = sigof thy2
  ⇒ theory_ok (sigof thy1, axsof thy1 DIFF {c1} ∪ axsof thy2) -/
theorem proves_theory_ok_ext (thy1 thy2 : thy) (h : List term) (c c1 : term) :
    theory_ok thy1 ∧ proves (thy2, h) c ∧ sigof thy1 = sigof thy2 →
      theory_ok (sigof thy1, UNION (DIFF (axsof thy1) (INSERT c1 EMPTY)) (axsof thy2)) := by
  rintro ⟨a,p,e⟩
  refine ⟨a.1,?_,a.2.2⟩
  rintro t (h|h)
  · exact a.2.1 _ h.1
  · change term_ok (sigof thy1) t ∧ _
    rw [e]
    exact (proves_theory_ok _ _ _ p).2.1 t h

/- HOL4: ∀thy h. (thy, h) |- c ⇒ theory_ok thy -/
theorem proves_imp_theory_ok (c : term) :
    ∀ thy h, proves (thy, h) c → theory_ok thy := by
  exact fun thy h => proves_theory_ok thy h c

/- HOL4: ∀A B h. ((sig, A), h) |- c
          ∧ (∀p. p ∈ B ⇒ term_ok sig p ∧ p has_type Bool)
          ∧ A ⊆ B
          ⇒ ((sig, B), h) |- c -/
theorem axiom_weakening (sig : SIG) (c : term) :
    ∀ (A B : set term) h, proves ((sig, A), h) c ∧
        (∀ p, p ∈ B → term_ok sig p ∧ has_type p holSyntax.Bool) ∧ SUBSET A B →
        proves ((sig, B), h) c := by
  have move : ∀ (th : thy) (l : List term) (t : term), proves (th,l) t →
      ∀ s : set term, theory_ok (sigof th,s) →
      (∀ a, a ∈ axsof th → proves ((sigof th,s),[]) a) → proves ((sigof th,s),l) t := by
    have gen : ∀ (z : thy × List term) (t : term), proves z t →
        ∀ s : set term, theory_ok (sigof z.1,s) →
        (∀ a, a ∈ axsof z.1 → proves ((sigof z.1,s),[]) a) → proves ((sigof z.1,s),z.2) t := by
      intro z t h
      induction h with
      | ABS a b _ ih => exact fun s p g => .ABS a b (ih s p g)
      | ASSUME _ a b => exact fun _ p _ => .ASSUME p a b
      | BETA _ a b => exact fun _ p _ => .BETA p a b
      | DEDUCT_ANTISYM _ _ ia ib => exact fun s p g => .DEDUCT_ANTISYM (ia s p g) (ib s p g)
      | EQ_MP _ _ e ia ib => exact fun s p g => .EQ_MP (ia s p g) (ib s p g) e
      | INST a _ ih => exact fun s p g => .INST a (ih s p g)
      | INST_TYPE a _ ih => exact fun s p g => .INST_TYPE a (ih s p g)
      | MK_COMB _ _ w ia ib => exact fun s p g => .MK_COMB (ia s p g) (ib s p g) w
      | REFL _ a => exact fun _ p _ => .REFL p a
      | axioms _ a => exact fun _ _ g => g _ a
    exact fun th l t => gen (th,l) t
  rintro A B l ⟨p,h,g⟩
  have k := proves_theory_ok _ _ _ p
  have q : theory_ok (sig,B) := ⟨k.1,h,k.2.2⟩
  exact move _ _ _ p B q fun a m => .axioms q (g a m)

/- HOL4: ∀thy1 thy2 h2 c1 c2.
    (thy2, h2) |- c2 ∧ (thy1, []) |- c1
    ∧ sigof thy1 = sigof thy2
    ⇒ ((sigof thy1, (axsof thy2 DIFF {c1}) UNION axsof thy1), h2) |- c2 -/
theorem axioms_eliminable :
    ∀ thy1 thy2 h2 c1 c2,
        proves (thy2, h2) c2 ∧ proves (thy1, []) c1 ∧ sigof thy1 = sigof thy2 →
        proves ((sigof thy1, UNION (DIFF (axsof thy2) (INSERT c1 EMPTY)) (axsof thy1)), h2) c2 := by
  rintro a b l c d ⟨p,q,e⟩
  have h := proves_theory_ok _ _ _ p
  have u := proves_theory_ok _ _ _ q
  have r := proves_theory_ok_ext b a [] c c ⟨h,q,e.symm⟩
  rw [e]
  have move : ∀ (th : thy) (l : List term) (t : term), proves (th,l) t →
      ∀ s : set term, theory_ok (sigof th,s) →
      (∀ a, a ∈ axsof th → proves ((sigof th,s),[]) a) → proves ((sigof th,s),l) t := by
    have gen : ∀ (z : thy × List term) (t : term), proves z t →
        ∀ s : set term, theory_ok (sigof z.1,s) →
        (∀ a, a ∈ axsof z.1 → proves ((sigof z.1,s),[]) a) → proves ((sigof z.1,s),z.2) t := by
      intro z t h
      induction h with
      | ABS a b _ ih => exact fun s p g => .ABS a b (ih s p g)
      | ASSUME _ a b => exact fun _ p _ => .ASSUME p a b
      | BETA _ a b => exact fun _ p _ => .BETA p a b
      | DEDUCT_ANTISYM _ _ ia ib => exact fun s p g => .DEDUCT_ANTISYM (ia s p g) (ib s p g)
      | EQ_MP _ _ e ia ib => exact fun s p g => .EQ_MP (ia s p g) (ib s p g) e
      | INST a _ ih => exact fun s p g => .INST a (ih s p g)
      | INST_TYPE a _ ih => exact fun s p g => .INST_TYPE a (ih s p g)
      | MK_COMB _ _ w ia ib => exact fun s p g => .MK_COMB (ia s p g) (ib s p g) w
      | REFL _ a => exact fun _ p _ => .REFL p a
      | axioms _ a => exact fun _ _ g => g _ a
    exact fun th l t => gen (th,l) t
  apply move _ _ _ p _ r
  intro t m
  by_cases z : t = c
  · subst t
    rcases a with ⟨s,x⟩
    change s = _ at e
    subst s
    exact axiom_weakening _ _ _ _ _ ⟨q,r.2.1,fun y n => .inr n⟩
  · exact .axioms r (.inl ⟨m,fun n => z (n.resolve_right id)⟩)

/- HOL4: ∀m. x ∈ FDOM m ⇒ m ' x ∈ FRANGE m -/
theorem FAPPLY_IN_FRANGE {α β : Type} [Nonempty β] (x : α) :
    ∀ (m : fmap α β), x ∈ FDOM m → FAPPLY m x ∈ FRANGE m := by
  exact fun _ h => ⟨x,h,rfl⟩

/- HOL4: ∀ty.
    type_ok (tysof sig) ty ∧
    esubsts_ok sig σ ⇒
    type_ok (tysof sig) (ty_esubst σ ty) -/
theorem ty_esubst_type_ok_alt (sig : SIG) (σ : ESub) :
    ∀ ty,
        type_ok (tysof sig) ty ∧
        esubsts_ok sig σ →
        type_ok (tysof sig) (ty_esubst σ ty) := by
  exact fun ty h => esubsts_ok_type_ok sig σ ty h.symm

/- HOL4: c ∉ a ⇒
  a ∪ (b DIFF {c} ∪ d) = ((a ∪ b) DIFF {c}) ∪ (a ∪ d) -/
theorem thy_axs_diff {α : Type} (c : α) (a b d : set α) :
    c ∉ a →
      UNION a (UNION (DIFF b (INSERT c EMPTY)) d) =
      UNION (DIFF (UNION a b) (INSERT c EMPTY)) (UNION a d) := by
  intro _
  funext x
  simp [UNION,DIFF,INSERT,EMPTY]
  grind

/- HOL4: c ∈ a ⇒
  a ∪ (b DIFF {c} ∪ d) = a ∪ b ∪ d -/
theorem thy_axs_diff_alt {α : Type} (c : α) (a b d : set α) :
    c ∈ a →
      UNION a (UNION (DIFF b (INSERT c EMPTY)) d) = UNION (UNION a b) d := by
  intro h
  funext x
  simp [UNION,DIFF,INSERT,EMPTY]
  change a c at h
  grind

/- HOL4: ∀f. FLOOKUP f k = SOME v ⇒ f ' k = v -/
theorem FAPPLY_FLOOKUP {α β : Type} [Nonempty β] (k : α) (v : β) :
    ∀ f, FLOOKUP f k = some v → FAPPLY f k = v := by
  exact fun f h => ((FLOOKUP_FAPPLY f k v).mp h).2

/- HOL4: ∀lst. term_image (λp. p) lst = lst -/
theorem term_image_id :
    ∀ lst, term_image (fun p => p) lst = lst := by
  intro l
  induction l <;> simp [term_image, *]

/- HOL4: ∀l r.
    theory_ok (sig, axs) ∧
    esubsts_ok sig σ ∧
    term_ok sig (l === r) ⇒
    esubst σ avds (l === r) has_type Bool -/
theorem esubst_equation_has_type (sig : SIG) (axs : set term) (σ : ESub) (avds : List mlstring) :
    ∀ l r,
        theory_ok (sig, axs) ∧
        esubsts_ok sig σ ∧
        term_ok sig (equation l r) →
        has_type (esubst σ avds (equation l r)) holSyntax.Bool := by
  rintro l r ⟨h,g,p⟩
  obtain ⟨a,b,e⟩ := (term_ok_equation sig l r h.2.2).mp p
  exact esubst_has_type_bool sig σ axs avds _ ⟨(EQUATION_HAS_TYPE_BOOL l r).mpr ⟨term_ok_welltyped _ _ a,term_ok_welltyped _ _ b,e.symm⟩,g,h,p⟩

/- HOL4: ∀h. term_union [] h = h -/
theorem term_union_left_nil :
    ∀ h, term_union [] h = h := by
  intro h; rw [term_union]

/- HOL4: welltyped a ∧ welltyped c ⇒
  (ACONV a (c === c) ⇔
     ∃b d. a = b === d ∧ ACONV c b ∧ ACONV c d
           ∧ welltyped b ∧ welltyped d) -/
theorem ACONV_equation_r (a c : term) :
    welltyped a ∧ welltyped c →
      (ACONV a (equation c c) ↔
         ∃ b d, a = equation b d ∧ ACONV c b ∧ ACONV c d
               ∧ welltyped b ∧ welltyped d) := by
  rintro ⟨p,q⟩
  constructor
  · intro e
    cases e with
    | comb h k =>
      cases h with
      | comb f g =>
        cases f
        obtain ⟨a,b,_⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp p
        have w := ((WELLTYPED_CLAUSES.2.2.1 ..).mp a).2.1
        refine ⟨_,_,?_,ACONV_SYM _ _ g,ACONV_SYM _ _ k,w,b⟩
        unfold equation
        rw [ACONV_TYPE _ _ g ⟨w,q⟩]
  · rintro ⟨b,d,rfl,h,k,w,z⟩
    unfold equation
    rw [ACONV_TYPE _ _ h ⟨q,w⟩]
    exact .comb (.comb .const (ACONV_SYM _ _ h)) (ACONV_SYM _ _ k)

/- HOL4: ∀n pfx lst. n < LENGTH pfx ⇒ EL n (pfx ++ lst) = EL n pfx -/
theorem EL_APPEND_LE {α : Type} [Nonempty α] :
    ∀ n (pfx lst : List α), n < LENGTH pfx → EL n (pfx ++ lst) = EL n pfx := by
  intro n
  induction n <;> intro l xs h <;> cases l <;> simp [EL,HD,TL,LENGTH] at * <;> grind

/- HOL4: ∀k. PRE (k + 1) = k -/
theorem PRE_plus_one :
    ∀ k, PRE (k + 1) = k := by
  intro k; rfl

/- HOL4: ∀x ty body avds.
    esubsts_ok sig σ ∧
    term_ok sig (Abs (Var x ty) body) ⇒
    ∃x1 body1.
      esubst_ty σ avds (Abs (Var x ty) body) = Abs (Var x1 (ty_esubst σ ty)) body1 ∧
      (x1 = x ∨ ¬MEM x1 avds) ∧
      term_ok (esubst_sig σ sig) (Abs (Var x1 (ty_esubst σ ty)) body1) -/
theorem esubst_ty_abs_avoids (sig : SIG) (σ : ESub) :
    ∀ x ty body avds,
        esubsts_ok sig σ ∧
        term_ok sig (Abs (Var x ty) body) →
        ∃ x1 body1,
          esubst_ty σ avds (Abs (Var x ty) body) = Abs (Var x1 (ty_esubst σ ty)) body1 ∧
          (x1 = x ∨ ¬ MEM x1 avds) ∧
          term_ok (esubst_sig σ sig) (Abs (Var x1 (ty_esubst σ ty)) body1) := by
  rintro x t b a ⟨g,p⟩
  have h := esubst_ty_term_ok sig σ a _ () ⟨p,g⟩
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig a σ _ ⟨g,p⟩
  simp only [esubst_ty,e] at h ⊢
  rw [term_ok_abs] at p
  obtain ⟨_,_,e',_,q⟩ := p
  cases e'
  obtain ⟨w,f⟩ := esubst_ty0_always_returns sig a σ b ⟨g,q⟩
  rw [esubst_ty0] at e
  simp only [dest_var,try_eq_return,f,errorMonad.bind] at e
  have hn := NVARIANT_AVDS_THM b x a
  have hm := NVARIANT_AVDS_THM w x a
  split at e <;> simp_all [errorMonad.bind]
  all_goals repeat first | contradiction | split at e | simp_all [errorMonad.bind]
  all_goals grind

/- HOL4: ∀x ty body subst_body body1.
    esubst_ty0 [] σ avds (Abs (Var x ty) body) = return (Abs (Var x1 (ty_esubst σ ty)) body1) ∧
    esubst_ty0 [] σ avds body = return subst_body ⇒
    (x1 = x ∨ ¬MEM x1 (tm_names subst_body)) -/
theorem esubst_ty0_abs_nvariant (σ : ESub) (avds : List mlstring) (x1 : mlstring) :
    ∀ x ty body subst_body body1,
        esubst_ty0 [] σ avds (Abs (Var x ty) body) = errorMonad.error.return (Abs (Var x1 (ty_esubst σ ty)) body1) ∧
        esubst_ty0 [] σ avds body = errorMonad.error.return subst_body →
        (x1 = x ∨ ¬ MEM x1 (tm_names subst_body)) := by
  rintro x t b s v ⟨e,f⟩
  rw [esubst_ty0] at e
  simp only [dest_var,try_eq_return,f,errorMonad.bind] at e
  have hn := NVARIANT_NAMES_THM s x avds
  split at e <;> simp_all [errorMonad.bind] <;> split at e <;> simp_all [errorMonad.bind] <;> grind

/- HOL4: ∀x ty body subst_body body1.
    esubsts_ok sig σ ∧
    term_ok sig (Abs (Var x ty) body) ∧
    esubst_ty σ avds (Abs (Var x ty) body) = Abs (Var x1 (ty_esubst σ ty)) body1 ∧
    esubst_ty0 [] σ avds body = return subst_body ⇒
    (x1 = x ∨ ¬MEM x1 (tm_names subst_body)) -/
theorem esubst_ty_abs_nvariant (sig : SIG) (σ : ESub) (avds : List mlstring) (x1 : mlstring) :
    ∀ x ty body subst_body body1,
        esubsts_ok sig σ ∧
        term_ok sig (Abs (Var x ty) body) ∧
        esubst_ty σ avds (Abs (Var x ty) body) = Abs (Var x1 (ty_esubst σ ty)) body1 ∧
        esubst_ty0 [] σ avds body = errorMonad.error.return subst_body →
        (x1 = x ∨ ¬ MEM x1 (tm_names subst_body)) := by
  rintro x ty b s v ⟨h,p,e,f⟩
  obtain ⟨w,g⟩ := esubst_ty0_always_returns sig avds σ _ ⟨h,p⟩
  simp [esubst_ty,g] at e
  exact esubst_ty0_abs_nvariant σ avds x1 x ty b s v ⟨g.trans (congrArg _ e),f⟩

/- HOL4: l1 === r1 = l2 === r2 ⇒ l1 = l2 ∧ r1 = r2 -/
theorem equation_equality (l1 r1 l2 r2 : term) :
    equation l1 r1 = equation l2 r2 → l1 = l2 ∧ r1 = r2 := by
  simp [equation]; grind

/- HOL4: welltyped l ∧ welltyped l1 ∧
  welltyped r ∧ welltyped r1 ∧
  ACONV l l1 ∧ ACONV r r1 ⇒
  ACONV (l === r) (l1 === r1) -/
theorem ACONV_equation (l l1 r r1 : term) :
    welltyped l ∧ welltyped l1 ∧
      welltyped r ∧ welltyped r1 ∧
      ACONV l l1 ∧ ACONV r r1 →
      ACONV (equation l r) (equation l1 r1) := by
  rintro ⟨a,b,_,_,h,g⟩
  unfold equation
  rw [ACONV_TYPE _ _ h ⟨a,b⟩]
  exact holSyntax.RACONV.comb (.comb .const h) g

/- HOL4: ∀tm v n σ.
    (∀ty.
       dbVFREE_IN (dbVar (FST v) ty) tm ∧
       ty_esubst σ ty = ty_esubst σ (SND v) ⇒
       ty = SND v) ⇒
    db_esubst_ty σ (bind v n tm) =
    bind (FST v, ty_esubst σ (SND v)) n (db_esubst_ty σ tm) -/
theorem db_esubst_ty_bind {α : Type} :
    ∀ tm v n (σ : fmap mlstring (List mlstring × type) × α),
        (∀ ty,
           dbVFREE_IN (dbVar (Prod.fst v) ty) tm ∧
           ty_esubst σ ty = ty_esubst σ (Prod.snd v) →
           ty = Prod.snd v) →
        db_esubst_ty σ (holSyntaxExtra.bind v n tm) =
        holSyntaxExtra.bind (Prod.fst v, ty_esubst σ (Prod.snd v)) n (db_esubst_ty σ tm) := by
  intro t v
  induction t <;> simp [dbVFREE_IN,db_esubst_ty,holSyntaxExtra.bind] <;> intros <;> try split
  all_goals (try simp_all [db_esubst_ty]) <;> grind

end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

theorem lookupFree (sig : SIG) (σ : ESub) (a : List mlstring) (t s : term) (l : List (term × term))
    (g : esubsts_ok sig σ) (p : term_ok sig t)
    (f : ∀ k v, MEM (v,k) l → ∃ x u, k = Var x (ty_esubst σ u) ∧ v = Var x u)
    (e : esubst_ty0 l σ a t = .return s) (x : mlstring) (u : type)
    (m : VFREE_IN (Var x u) t) :
    REV_ASSOCD (Var x (ty_esubst σ u)) l (Var x u) = Var x u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,w,h,d⟩ := f _ _ ((REV_ASSOCD_MEM _ _ _).resolve_right ne)
  obtain ⟨rfl,z⟩ := term.Var.inj h
  obtain ⟨_,b⟩ := (esubst_ty0_impossible1 sig l σ a t ⟨g,f,p⟩).2.1 _ _ _
    ⟨(FVs_VFREE_in sig _ _ _ p).mp m,z,by rintro rfl; contradiction,d⟩
  rw [e] at b; contradiction

theorem dbTy (sig : SIG) (σ : ESub) (g : esubsts_ok sig σ) (a : List mlstring) :
    ∀ t l s, term_ok sig t →
    (∀ k v, MEM (v,k) l → ∃ x u, k = Var x (ty_esubst σ u) ∧ v = Var x u) →
    esubst_ty0 l σ a t = .return s → db s = db_esubst_ty σ (db t) := by
  intro t
  induction t using (_root_.measure holSyntax.sizeof).wf.induction with
  | h t ih =>
    intro l v p f e
    rw [esubst_ty0.eq_def] at e
    cases t with
    | Var x u =>
      dsimp only at e
      split at e <;> cases e
      rfl
    | Const => cases e; rfl
    | Comb b c =>
      rw [term_ok] at p
      dsimp only at e
      cases eb : esubst_ty0 l σ a b <;> cases ec : esubst_ty0 l σ a c <;>
        simp [eb,ec,errorMonad.bind] at e
      subst v
      rw [db,db,db_esubst_ty,ih b (by change holSyntax.sizeof b < holSyntax.sizeof (Comb b c); simp [holSyntax.sizeof]; omega) l _ p.1 f eb,
        ih c (by change holSyntax.sizeof c < holSyntax.sizeof (Comb b c); simp [holSyntax.sizeof]; omega) l _ p.2.1 f ec]
    | Abs z b =>
      rw [term_ok] at p
      obtain ⟨x,u,rfl,k,q⟩ := p
      have aux : ∀ y t s, holSyntax.sizeof t = holSyntax.sizeof b → term_ok sig t →
          esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a t = .return s →
          db (Abs (Var y (ty_esubst σ u)) s) = db_esubst_ty σ (db (Abs (Var y u) t)) := by
        intro y t s d r m
        have ff : ∀ j v, MEM (v,j) ((Var y u,Var y (ty_esubst σ u))::l) →
            ∃ x w, j = Var x (ty_esubst σ w) ∧ v = Var x w := by
          intro j v h
          cases h with
          | head => exact ⟨_,_,rfl,rfl⟩
          | tail _ h => exact f _ _ h
        rw [db,db,db_esubst_ty,ih t (by change holSyntax.sizeof t < holSyntax.sizeof (Abs (Var x u) b); simp [holSyntax.sizeof,d]) _ _ r ff m,db_esubst_ty_bind]
        · rfl
        · rintro w ⟨h,he⟩
          have j := lookupFree sig σ a t s _ g r ff m y w ((dbVFREE_IN_VFREE_IN _ _ (term_ok_welltyped _ _ r)).mp h)
          change ty_esubst σ w = ty_esubst σ u at he
          simpa [REV_ASSOCD,he,dest_var] using j.symm
      simp only [dest_var] at e
      cases h : esubst_ty0 ((Var x u,Var x (ty_esubst σ u))::l) σ a b with
      | «return» s =>
        simp [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        subst v
        exact aux x b s rfl q h
      | error bad =>
        simp only [h,errorMonad.bind,littleTheoriesSyntax.try] at e
        split at e
        · contradiction
        obtain ⟨t,j⟩ := esubst_ty0_always_returns sig a σ b ⟨g,q⟩
        let y := NVARIANT x a t
        let r := VSUBST [(Var y u,Var x u)] b
        simp only [j,errorMonad.bind] at e
        change errorMonad.bind (esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r) _ = _ at e
        cases m : esubst_ty0 ((Var y u,Var y (ty_esubst σ u))::l) σ a r <;> simp [m,errorMonad.bind] at e
        subst v
        rw [aux y r _ (Aux.sizeof_VSUBST _ _ (by simp [MEM])) (term_ok_vsubst_variant sig _ _ _ _ ⟨q,k⟩) m]
        have w := term_ok_welltyped _ _ q
        have fresh : ¬ VFREE_IN (Var y u) b := NVARIANT_esubst_ty0 sig b t x u a
          ⟨((esubst_ty0_impossible1 sig [] σ a b ⟨g,by simp [MEM],q⟩).2.2 t j).2,q⟩
        have z := bind_dbVSUBST_cons (db b) (y,u) (x,u) 0 [] (by
          rw [dbVSUBST_nil,dbVFREE_IN_bind _ _ _ _ ()]
          exact fun m => fresh ((dbVFREE_IN_VFREE_IN _ _ w).mp m.2))
        rw [dbVSUBST_nil] at z
        congr 1
        unfold r
        rw [db,db,VSUBST_dbVSUBST _ _ ⟨w,by intro a v m; simp [MEM] at m; obtain ⟨rfl,rfl⟩ := m; exact ⟨⟨_,.var⟩,_,_,rfl⟩⟩]
        exact congrArg (dbAbs u) z

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

/- HOL4: ∀n tm env.
    welltyped tm ∧ (sizeof tm = n) ∧ term_ok sig tm ∧
    esubsts_ok sig σ ∧
    (∀s s'. MEM (s,s') env ⇒
            ∃x ty. (s = Var x ty) ∧
                   (s' = Var x (ty_esubst σ ty)))
    ⇒ (∃x ty. (esubst_ty0 env σ avds tm = error (Var x (ty_esubst σ ty))) ∧
              VFREE_IN (Var x ty) tm ∧
              REV_ASSOCD (Var x (ty_esubst σ ty))
                         env (Var x ty) ≠ Var x ty)
      ∨ (∀x ty. VFREE_IN (Var x ty) tm
                ⇒ REV_ASSOCD (Var x (ty_esubst σ ty))
                             env (Var x ty) = Var x ty) ∧
        (∃tm'. esubst_ty0 env σ avds tm = return tm' ∧
               tm' has_type (ty_esubst σ (typeof tm)) ∧
               (∀u uty. VFREE_IN (Var u uty) tm' ⇔
                          ∃oty. VFREE_IN (Var u oty) tm ∧
                                uty = ty_esubst σ oty)) -/
theorem esubst_ty0_var_type_thm (sig : SIG) (σ : ESub) (avds : List mlstring) :
    ∀ n tm env,
        welltyped tm ∧ (sizeof tm = n) ∧ term_ok sig tm ∧
        esubsts_ok sig σ ∧
        (∀ s s', MEM (s, s') env →
                ∃ x ty, (s = Var x ty) ∧
                       (s' = Var x (ty_esubst σ ty)))
        → (∃ x ty, (esubst_ty0 env σ avds tm = errorMonad.error.error (Var x (ty_esubst σ ty))) ∧
                  VFREE_IN (Var x ty) tm ∧
                  REV_ASSOCD (Var x (ty_esubst σ ty))
                             env (Var x ty) ≠ Var x ty)
          ∨ (∀ x ty, VFREE_IN (Var x ty) tm
                    → REV_ASSOCD (Var x (ty_esubst σ ty))
                                 env (Var x ty) = Var x ty) ∧
            (∃ tm', esubst_ty0 env σ avds tm = errorMonad.error.return tm' ∧
                   has_type tm' (ty_esubst σ (typeof tm)) ∧
                   (∀ u uty, VFREE_IN (Var u uty) tm' ↔
                              ∃ oty, VFREE_IN (Var u oty) tm ∧
                                    uty = ty_esubst σ oty)) := by
  rintro _ t l ⟨w,_,p,g,f⟩
  have ff : ∀ k v, MEM (v,k) l → ∃ x u, k = Var x (ty_esubst σ u) ∧ v = Var x u := by
    intro k v m
    obtain ⟨_,_,j,h⟩ := f _ _ m
    exact ⟨_,_,h,j⟩
  cases e : esubst_ty0 l σ avds t with
  | error b =>
    obtain ⟨x,u,v,m,_,ne,d,rfl⟩ := (esubst_ty0_impossible1 sig _ _ _ _ ⟨g,ff,p⟩).1 _ e
    exact .inl ⟨_,_,rfl,(FVs_VFREE_in sig _ _ _ p).mpr m,by rw [d]; grind⟩
  | «return» s =>
    have z := term_ok_welltyped _ _ (esubst_ty0_term_ok sig _ _ _ _ _ ⟨e,p,g,f⟩)
    refine .inr ⟨Aux.M24PartA.lookupFree sig σ avds t s l g p ff e,s,rfl,?_,?_⟩
    · rw [← esubst_ty0_ty_esubst σ avds s sig t l ⟨e,g,ff,p⟩]
      exact (WELLTYPED _).mp z
    · intro x u
      rw [← dbVFREE_IN_VFREE_IN _ _ z,Aux.M24PartA.dbTy sig σ g avds t l s p ff e,db]
      simp only [← dbVFREE_IN_VFREE_IN _ _ w,db]
      generalize db t = b
      induction b <;> simp [db_esubst_ty,dbVFREE_IN, *, eq_comm] <;> grind

/- HOL4: ∀env σ avds tm subst_tm.
    term_ok sig tm ∧ esubsts_ok sig σ ∧
    (∀s s'.
       MEM (s,s') env ⇒
       ∃x ty. s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    (∀x ty.
       VFREE_IN (Var x ty) tm ⇒
       REV_ASSOCD (Var x (ty_esubst σ ty)) env (Var x ty) = Var x ty) -/
theorem esubst_ty0_has_type_thm (sig : SIG) :
    ∀ env σ avds tm subst_tm,
        term_ok sig tm ∧ esubsts_ok sig σ ∧
        (∀ s s',
           MEM (s, s') env →
           ∃ x ty, s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        (∀ x ty,
           VFREE_IN (Var x ty) tm →
           REV_ASSOCD (Var x (ty_esubst σ ty)) env (Var x ty) = Var x ty) := by
  rintro env σ a t s ⟨p,h,g,e⟩
  rcases esubst_ty0_var_type_thm sig σ a _ t env ⟨term_ok_welltyped _ _ p,rfl,p,h,g⟩ with ⟨_,_,f,_⟩|q
  · rw [e] at f; contradiction
  · exact q.1

/- HOL4: ∀env σ avds tm subst_tm.
    term_ok sig tm ∧ esubsts_ok sig σ ∧
    (∀s s'.
       MEM (s,s') env ⇒
       ∃x ty. s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    (∀u uty.
       VFREE_IN (Var u uty) subst_tm ⇔
         ∃oty. VFREE_IN (Var u oty) tm ∧ uty = ty_esubst σ oty) -/
theorem esubst_ty0_all_free (sig : SIG) :
    ∀ env σ avds tm subst_tm,
        term_ok sig tm ∧ esubsts_ok sig σ ∧
        (∀ s s',
           MEM (s, s') env →
           ∃ x ty, s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        (∀ u uty,
           VFREE_IN (Var u uty) subst_tm ↔
             ∃ oty, VFREE_IN (Var u oty) tm ∧ uty = ty_esubst σ oty) := by
  rintro env σ a t s ⟨p,h,g,e⟩
  rcases esubst_ty0_var_type_thm sig σ a _ t env ⟨term_ok_welltyped _ _ p,rfl,p,h,g⟩ with ⟨_,_,f,_⟩|⟨_,u,f,_,q⟩
  · rw [e] at f; contradiction
  · rw [e] at f; cases f; exact q

/- HOL4: ∀tm env subst_tm avds.
    esubsts_ok sig σ ∧
    term_ok sig tm ∧
    welltyped tm ∧
    (∀k v. MEM (v,k) env ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    db subst_tm = db_esubst_ty σ (db tm) -/
theorem db_esubst_ty_thm (sig : SIG) (σ : ESub) :
    ∀ tm env subst_tm avds,
        esubsts_ok sig σ ∧
        term_ok sig tm ∧
        welltyped tm ∧
        (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        db subst_tm = db_esubst_ty σ (db tm) := by
  rintro t l s a ⟨g,p,_,f,e⟩
  exact Aux.M24PartA.dbTy sig σ g a t l s p f e

/- HOL4: ∀tm avds. term_ok sig tm ∧ esubsts_ok sig σ ⇒ welltyped (esubst_ty σ avds tm) -/
theorem esubst_ty_welltyped (sig : SIG) (σ : ESub) :
    ∀ tm avds, term_ok sig tm ∧ esubsts_ok sig σ → welltyped (esubst_ty σ avds tm) := by
  exact fun t a h => term_ok_welltyped _ _ (esubst_ty_term_ok sig σ a t () h)

/- HOL4: ∀tm. term_ok sig tm ∧
       welltyped tm ∧
       esubsts_ok sig σ ⇒
       ACONV (esubst_ty σ avds1 tm) (esubst_ty σ avds2 tm) -/
theorem esubst_ty_avds_aconv (sig : SIG) (σ : ESub) (avds1 avds2 : List mlstring) :
    ∀ tm, term_ok sig tm ∧
           welltyped tm ∧
           esubsts_ok sig σ →
           ACONV (esubst_ty σ avds1 tm) (esubst_ty σ avds2 tm) := by
  rintro t ⟨p,w,h⟩
  apply (ACONV_db _ _ ⟨esubst_ty_welltyped sig σ t avds1 ⟨p,h⟩,esubst_ty_welltyped sig σ t avds2 ⟨p,h⟩⟩).mpr
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig avds1 σ t ⟨h,p⟩
  obtain ⟨u,f⟩ := esubst_ty0_always_returns sig avds2 σ t ⟨h,p⟩
  simp only [esubst_ty,e,f]
  rw [db_esubst_ty_thm sig σ t [] v avds1 ⟨h,p,w,by simp [MEM],e⟩,db_esubst_ty_thm sig σ t [] u avds2 ⟨h,p,w,by simp [MEM],f⟩]

/- HOL4: RACONV [] (x, x) -/
theorem RACONV_REFL_simple (x : term) :
    RACONV [] (x, x) := by
  exact ACONV_REFL x

/- HOL4: ∀dbtm tyin v n.
    (∀x ty. ¬dbVFREE_IN (dbVar x ty) dbtm) ⇒
    bind v n (dbINST tyin dbtm) = dbINST tyin dbtm -/
theorem bind_dbINST_no_dbVar :
    ∀ dbtm tyin v n,
        (∀ x ty, ¬ dbVFREE_IN (dbVar x ty) dbtm) →
        holSyntaxExtra.bind v n (dbINST tyin dbtm) = dbINST tyin dbtm := by
  intro t i v n h
  induction t generalizing n <;> simp [dbINST,holSyntaxExtra.bind,dbVFREE_IN] at * <;> grind

/- HOL4: ∀tm v n σ.
    (∀m repl decl_ty. FLOOKUP (SND σ) m = SOME (repl, decl_ty) ⇒ CLOSED repl ∧ welltyped repl) ⇒
    bind v n (db_esubst_tm σ tm) = db_esubst_tm σ (bind v n tm) -/
theorem db_esubst_tm_bind :
    ∀ tm v n σ,
        (∀ m repl decl_ty, FLOOKUP (Prod.snd σ) m = some (repl, decl_ty) → CLOSED repl ∧ welltyped repl) →
        holSyntaxExtra.bind v n (db_esubst_tm σ tm) = db_esubst_tm σ (holSyntaxExtra.bind v n tm) := by
  intro t v n σ h
  induction t generalizing n with
  | dbConst x u =>
    rw [holSyntaxExtra.bind,db_esubst_tm]
    split
    · rfl
    · rename_i r d e
      split
      · rfl
      · apply bind_dbINST_no_dbVar
        intro y w p
        obtain ⟨a,b⟩ := h _ _ _ e
        exact a y w ((dbVFREE_IN_VFREE_IN _ _ b).mp p)
  | _ => simp [db_esubst_tm,holSyntaxExtra.bind, *] <;> split <;> rfl

/- HOL4: ∀tm.
    esubsts_ok sig σ ∧ term_ok (esubst_sig σ sig) tm ⇒
    db (esubst_tm σ tm) = db_esubst_tm σ (db tm) -/
theorem db_esubst_tm_thm (sig : SIG) (σ : ESub) :
    ∀ tm,
        esubsts_ok sig σ ∧ term_ok (esubst_sig σ sig) tm →
        db (esubst_tm σ tm) = db_esubst_tm σ (db tm) := by
  intro t
  induction t with
  | Var _ _ => intro; rfl
  | Comb a b ia ib =>
    rw [term_ok]
    rintro ⟨h,p,q,_⟩
    simp [esubst_tm,db,db_esubst_tm,ia ⟨h,p⟩,ib ⟨h,q⟩]
  | Abs v b _ ih =>
    rw [term_ok]
    rintro ⟨h,x,u,rfl,_,q⟩
    rw [esubst_tm,db,db,db_esubst_tm,ih ⟨h,q⟩,db_esubst_tm_bind]
    intro m r d e
    obtain ⟨a,b⟩ := (FLOOKUP_FAPPLY ..).mp e
    obtain ⟨_,_,_,_,c,_,k,_,w,_⟩ := h.2.2.2.2 m a
    rw [b] at c; cases c
    exact ⟨k,term_ok_welltyped _ _ w⟩
  | Const x t =>
    rw [term_ok]
    rintro ⟨h,d,p,_,i,rfl⟩
    rw [esubst_tm,db,db_esubst_tm]
    split
    · rename_i e; rw [e]; rfl
    · rename_i r u e
      have m := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨v,s,w,a,b,c,_,_,k,_⟩ := h.2.2.2.2 x m.1
      rw [m.2] at b
      cases b; subst v
      change (sig.2.look x).map (ty_esubst σ) = some d at p
      unfold FLOOKUP at a
      rw [a] at p
      cases p
      obtain ⟨j,f⟩ := match_type_complete (ty_esubst σ u) _ ⟨i,rfl⟩
      simp only [e,f]
      exact INST_dbINST r j (term_ok_welltyped _ _ k)

/- HOL4: ∀tm avds.
    esubsts_ok sig σ ∧ term_ok sig tm ⇒
    db (esubst σ avds tm) = db_esubst σ (db tm) -/
theorem db_esubst_thm (sig : SIG) (σ : ESub) :
    ∀ tm avds,
        esubsts_ok sig σ ∧ term_ok sig tm →
        db (esubst σ avds tm) = db_esubst σ (db tm) := by
  rintro t a ⟨h,p⟩
  rw [esubst,db_esubst_tm_thm sig σ _ ⟨h,esubst_ty_term_ok sig σ a t () ⟨p,h⟩⟩]
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig a σ t ⟨h,p⟩
  simp only [esubst_ty,e,db_esubst,db_esubst_ty_thm sig σ t [] v a ⟨h,p,term_ok_welltyped _ _ p,by simp [MEM],e⟩]

/- HOL4: ∀tm tysubst. CLOSED tm ∧ welltyped tm ⇒ CLOSED (INST tysubst tm) -/
theorem CLOSED_INST :
    ∀ tm tysubst, CLOSED tm ∧ welltyped tm → CLOSED (INST tysubst tm) := by
  rintro t i ⟨p,w⟩ x u m
  rcases INST_CORE_HAS_TYPE _ t [] i ⟨w,rfl,by simp [MEM]⟩ with ⟨_,_,_,_,e⟩|⟨_,v,e,_,q⟩
  · simp [REV_ASSOCD] at e
  · rw [INST,e] at m
    obtain ⟨a,n,_⟩ := (q x u).mp m
    exact p x a n

/- HOL4: ∀tm env. (∀x ty. VFREE_IN (Var x ty) tm ⇒ ALPHAVARS env (Var x ty, Var x ty)) ⇒ RACONV env (tm, tm) -/
theorem RACONV_REFL2 :
    ∀ tm env, (∀ x ty, VFREE_IN (Var x ty) tm → ALPHAVARS env (Var x ty, Var x ty)) → RACONV env (tm, tm) := by
  intro t
  induction t with
  | Var x u => exact fun _ h => .var (h _ _ rfl)
  | Const _ _ => exact fun _ _ => .const
  | Comb a b ia ib =>
    exact fun l h => .comb (ia l (fun x u m => h _ _ (.inl m))) (ib l (fun x u m => h _ _ (.inr m)))
  | Abs v b _ ih =>
    intro l h
    apply holSyntax.RACONV.abs rfl
    apply ih
    intro x u m
    by_cases e : v = Var x u
    · subst v; exact .inl rfl
    · exact .inr ⟨e,e,h _ _ ⟨e,m⟩⟩

/- HOL4: ∀tm env. CLOSED tm ⇒ RACONV env (tm, tm) -/
theorem CLOSED_RACONV_REFL :
    ∀ tm env, CLOSED tm → RACONV env (tm, tm) := by
  exact fun t l h => RACONV_REFL2 t l fun x u m => False.elim (h x u m)

/- HOL4: ∀tm1 tm2 env.
    esubsts_ok sig σ ∧
    term_ok (esubst_sig σ sig) tm1 ∧
    term_ok (esubst_sig σ sig) tm2 ∧
    RACONV env (tm1, tm2) ⇒
    RACONV env (esubst_tm σ tm1, esubst_tm σ tm2) -/
theorem esubst_tm_RACONV (sig : SIG) (σ : ESub) :
    ∀ tm1 tm2 env,
        esubsts_ok sig σ ∧
        term_ok (esubst_sig σ sig) tm1 ∧
        term_ok (esubst_sig σ sig) tm2 ∧
        RACONV env (tm1, tm2) →
        RACONV env (esubst_tm σ tm1, esubst_tm σ tm2) := by
  intro a b env
  induction a generalizing b env with
  | Var x u =>
    rintro ⟨_,_,_,e⟩
    cases e
    exact .var (by assumption)
  | Const n t =>
    rintro ⟨g,p,_,e⟩
    cases e
    rw [term_ok] at p
    obtain ⟨d,p,_,i,rfl⟩ := p
    rw [esubst_tm]
    split
    · exact .const
    · rename_i r u e
      obtain ⟨m,f⟩ := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨decl,_,_,a,b,c,k,_,q,_⟩ := g.2.2.2.2 n m
      rw [f] at b; cases b; subst decl
      have w := term_ok_welltyped _ _ q
      change (sig.2.look n).map (ty_esubst σ) = some d at p
      change sig.2.look n = some u at a
      rw [a] at p
      cases p
      obtain ⟨j,f⟩ := match_type_complete _ _ ⟨i,rfl⟩
      rw [f]
      exact CLOSED_RACONV_REFL _ _ (CLOSED_INST r j ⟨k,w⟩)
  | Comb a t ia it =>
    rintro ⟨g,p,q,e⟩
    cases e
    rw [term_ok] at p q
    rw [esubst_tm,esubst_tm]
    exact .comb (ia _ _ ⟨g,p.1,q.1,by assumption⟩) (it _ _ ⟨g,p.2.1,q.2.1,by assumption⟩)
  | Abs v t _ ih =>
    rintro ⟨g,p,q,e⟩
    cases e
    rw [term_ok] at p q
    obtain ⟨_,_,_,_,p⟩ := p
    obtain ⟨_,_,_,_,q⟩ := q
    rw [esubst_tm,esubst_tm]
    exact .abs (by assumption) (ih _ _ ⟨g,p,q,by assumption⟩)

/- HOL4: ∀tm1 tm2 env.
    esubsts_ok sig σ ∧
    term_ok (esubst_sig σ sig) tm1 ∧
    term_ok (esubst_sig σ sig) tm2 ∧
    ACONV tm1 tm2 ⇒
    ACONV (esubst_tm σ tm1) (esubst_tm σ tm2) -/
theorem esubst_tm_ACONV {α : Type} [Nonempty α] (sig : SIG) (σ : ESub) :
    ∀ tm1 tm2 (env : α),
        esubsts_ok sig σ ∧
        term_ok (esubst_sig σ sig) tm1 ∧
        term_ok (esubst_sig σ sig) tm2 ∧
        ACONV tm1 tm2 →
        ACONV (esubst_tm σ tm1) (esubst_tm σ tm2) := by
  exact fun a b _ h => esubst_tm_RACONV sig σ a b [] h

/- HOL4: ∀env σ avds tm.
    esubsts_ok sig σ ∧ (∀k v. MEM (v,k) env ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧ term_ok sig tm ⇒
    ∀subst_tm. esubst_ty0 env σ avds tm = return subst_tm ⇒ typeof subst_tm = ty_esubst σ (typeof tm) -/
theorem esubst_ty0_type (sig : SIG) :
    ∀ env σ avds tm,
        esubsts_ok sig σ ∧ (∀ k v, MEM (v, k) env → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧ term_ok sig tm →
        ∀ subst_tm, esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm → typeof subst_tm = ty_esubst σ (typeof tm) := by
  rintro l σ a t ⟨h,g,p⟩ v e
  exact esubst_ty0_ty_esubst σ a v sig t l ⟨e,h,g,p⟩

/- HOL4: esubsts_ok sig σ ∧ term_ok sig tm1 ∧ term_ok sig tm2 ∧ is_std_sig sig ⇒
  esubst σ avds (tm1 === tm2) = esubst σ avds tm1 === esubst σ avds tm2 -/
theorem esubst_equation (sig : SIG) (σ : ESub) (tm1 tm2 : term) (avds : List mlstring) :
    esubsts_ok sig σ ∧ term_ok sig tm1 ∧ term_ok sig tm2 ∧ is_std_sig sig →
      esubst σ avds (equation tm1 tm2) = equation (esubst σ avds tm1) (esubst σ avds tm2) := by
  rintro ⟨g,p,q,h⟩
  have r : FLOOKUP σ.2 (mlit "=") = none := by
    have a := g.1
    change ¬ (FLOOKUP σ.2 (mlit "=")).isSome = true at a
    cases e : FLOOKUP σ.2 (mlit "=") <;> simp_all
  have e : typeof (esubst σ avds tm1) = ty_esubst σ (typeof tm1) := by
    obtain ⟨v,f⟩ := esubst_ty0_always_returns sig avds σ _ ⟨g,p⟩
    simp only [esubst,esubst_ty,f]
    rw [typeof_esubst_tm_esubst_ty0 σ avds tm1 () v [] sig ⟨p,g,h,by simp [MEM],f⟩]
    exact esubst_ty0_type sig [] _ _ _ ⟨g,by simp [MEM],p⟩ v f
  obtain ⟨v,f⟩ := esubst_ty0_always_returns sig avds σ _ ⟨g,p⟩
  obtain ⟨u,k⟩ := esubst_ty0_always_returns sig avds σ _ ⟨g,q⟩
  unfold equation
  rw [e]
  unfold esubst esubst_ty holSyntax.Equal
  rw [esubst_ty0,esubst_ty0,esubst_ty0,f,k]
  simp [errorMonad.bind,esubst_tm,r,ty_esubst_fun sig σ _ _ g,ty_esubst_bool σ g.2.1]

/- HOL4: ∀v body. esubst_tm σ (Abs v body) = Abs v (esubst_tm σ body) -/
theorem esubst_tm_abs (σ : ESub) :
    ∀ v body, esubst_tm σ (Abs v body) = Abs v (esubst_tm σ body) := by
  intros; rw [esubst_tm]

/- HOL4: x ∈ FRANGE (f o_f fm) ⇒ ∃y. y ∈ FRANGE fm ∧ x = f y -/
theorem in_frange_o_f {α β γ : Type} [Nonempty β] [Nonempty γ] (x : γ) (f : β → γ) (fm : fmap α β) :
    x ∈ FRANGE (o_f f fm) → ∃ y, y ∈ FRANGE fm ∧ x = f y := by
  rintro ⟨k,h,e⟩
  have a := (FLOOKUP_FAPPLY ..).mpr ⟨h,e⟩
  simp only [FLOOKUP,o_f] at a
  cases b : fm.look k with
  | none => simp [b] at a
  | some y =>
    simp [b] at a
    have g := (FLOOKUP_FAPPLY fm k y).mp b
    exact ⟨y,⟨_,g⟩,a.symm⟩

/- HOL4: theory_ok (sig, axs) ∧
  esubsts_ok sig σ ⇒
  theory_ok (esubst_sig σ sig, IMAGE (esubst σ avds) axs) -/
theorem theory_ok_esubst_axs (sig : SIG) (axs : set term) (σ : ESub) (avds : List mlstring) :
    theory_ok (sig, axs) ∧
      esubsts_ok sig σ →
      theory_ok (esubst_sig σ sig, IMAGE (esubst σ avds) axs) := by
  rintro ⟨h,g⟩
  refine ⟨?_,?_,esubst_sig_is_std_sig sig σ ⟨g,h.2.2⟩⟩
  · intro u m
    obtain ⟨v,p,rfl⟩ := in_frange_o_f u (ty_esubst σ) sig.2 m
    exact esubsts_ok_type_ok sig σ v ⟨g,h.1 v p⟩
  · rintro _ ⟨t,rfl,m⟩
    obtain ⟨p,k⟩ := h.2.1 t m
    exact ⟨esubst_term_ok sig axs _ _ _ ⟨h,p,g⟩,esubst_has_type_bool sig σ axs _ t ⟨k,g,h,p⟩⟩

/- HOL4: ∀subst_tm1 subst_tm2 env1 env2.
    esubsts_ok sig σ ∧
    term_ok sig tm1 ∧
    term_ok sig tm2 ∧
    theory_ok (thy, axs) ∧
    (∀s s'. MEM (s,s') env1 ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
    (∀s s'. MEM (s,s') env2 ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
    welltyped subst_tm1 ∧ welltyped subst_tm2 ∧
    ACONV tm1 tm2 ∧
    esubst_ty0 env1 σ avds tm1 = return subst_tm1 ∧
    esubst_ty0 env2 σ avds tm2 = return subst_tm2 ⇒
    ACONV subst_tm1 subst_tm2 -/
theorem esubst_ty0_env_aconv_alt (sig : SIG) (σ : ESub) (tm1 tm2 : term) (thy : SIG)
    (axs : set term) (avds : List mlstring) :
    ∀ subst_tm1 subst_tm2 env1 env2,
        esubsts_ok sig σ ∧
        term_ok sig tm1 ∧
        term_ok sig tm2 ∧
        theory_ok (thy, axs) ∧
        (∀ s s', MEM (s, s') env1 → ∃ x ty, s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
        (∀ s s', MEM (s, s') env2 → ∃ x ty, s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
        welltyped subst_tm1 ∧ welltyped subst_tm2 ∧
        ACONV tm1 tm2 ∧
        esubst_ty0 env1 σ avds tm1 = errorMonad.error.return subst_tm1 ∧
        esubst_ty0 env2 σ avds tm2 = errorMonad.error.return subst_tm2 →
        ACONV subst_tm1 subst_tm2 := by
  rintro a b l r ⟨h,p,q,_,f,g,u,v,e,d,k⟩
  have w := term_ok_welltyped _ _ p
  have z := term_ok_welltyped _ _ q
  apply (ACONV_db _ _ ⟨u,v⟩).mpr
  have flip := fun (l : List (term × term)) (h : ∀ s t, MEM (s,t) l → ∃ x y, s = Var x y ∧ t = Var x (ty_esubst σ y)) =>
    fun (t s : term) (m : MEM (s,t) l) => (h s t m).imp fun _ k => k.imp fun _ a => a.symm
  rw [db_esubst_ty_thm sig σ tm1 l a avds ⟨h,p,w,flip l f,d⟩,
    db_esubst_ty_thm sig σ tm2 r b avds ⟨h,q,z,flip r g,k⟩,(ACONV_db _ _ ⟨w,z⟩).mp e]

/- HOL4: ∀x y. x = y ⇒ ACONV x y -/
theorem ACONV_EQ :
    ∀ x y, x = y → ACONV x y := by
  rintro x _ rfl; exact ACONV_REFL x

/- HOL4: ∀tm subst_tm1 subst_tm2 env1 env2.
    esubsts_ok sig σ ∧
    term_ok sig tm ∧
    theory_ok (thy, axs) ∧
    (∀k v. MEM (v,k) env1 ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    (∀k v. MEM (v,k) env2 ⇒ ∃n ty. k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
    welltyped subst_tm1 ∧ welltyped subst_tm2 ∧
    esubst_ty0 env1 σ avds tm = return subst_tm1 ∧
    esubst_ty0 env2 σ avds tm = return subst_tm2 ⇒
    ACONV subst_tm1 subst_tm2 -/
theorem esubst_ty0_env_aconv (sig : SIG) (σ : ESub) (thy : SIG) (axs : set term)
    (avds : List mlstring) :
    ∀ tm subst_tm1 subst_tm2 env1 env2,
        esubsts_ok sig σ ∧
        term_ok sig tm ∧
        theory_ok (thy, axs) ∧
        (∀ k v, MEM (v, k) env1 → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        (∀ k v, MEM (v, k) env2 → ∃ n ty, k = Var n (ty_esubst σ ty) ∧ v = Var n ty) ∧
        welltyped subst_tm1 ∧ welltyped subst_tm2 ∧
        esubst_ty0 env1 σ avds tm = errorMonad.error.return subst_tm1 ∧
        esubst_ty0 env2 σ avds tm = errorMonad.error.return subst_tm2 →
        ACONV subst_tm1 subst_tm2 := by
  rintro t a b l r ⟨h,p,g,f,k,u,v,e,d⟩
  apply (ACONV_db _ _ ⟨u,v⟩).mpr
  rw [db_esubst_ty_thm sig σ t l a avds ⟨h,p,term_ok_welltyped _ _ p,f,e⟩,
    db_esubst_ty_thm sig σ t r b avds ⟨h,p,term_ok_welltyped _ _ p,k,d⟩]

/- HOL4: ∀x ty t1 t2.
    welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 ⇒
    ACONV (Abs (Var x ty) t1) (Abs (Var x ty) t2) -/
theorem ACONV_ABS :
    ∀ x ty t1 t2,
        welltyped t1 ∧ welltyped t2 ∧ ACONV t1 t2 →
        ACONV (Abs (Var x ty) t1) (Abs (Var x ty) t2) := by
  rintro x u a b ⟨⟨s,p⟩,⟨t,q⟩,e⟩
  apply (ACONV_db _ _ ⟨⟨_,.abs p⟩,⟨_,.abs q⟩⟩).mpr
  rw [db,db,(ACONV_db a b ⟨⟨_,p⟩,⟨_,q⟩⟩).mp e]

/- HOL4: ∀tm avds. theory_ok (sig, axs) ∧
            term_ok sig tm ∧
            esubsts_ok sig σ ⇒
            welltyped (esubst σ avds tm) -/
theorem esubst_welltyped (sig : SIG) (axs : set term) (σ : ESub) :
    ∀ tm avds, theory_ok (sig, axs) ∧
                term_ok sig tm ∧
                esubsts_ok sig σ →
                welltyped (esubst σ avds tm) := by
  exact fun t a h => term_ok_welltyped _ _ (esubst_term_ok sig axs t σ a h)

/- HOL4: ∀body.
    term_ok sig (Abs (Var x ty) body) ∧
    ¬VFREE_IN (Var y ty) body ⇒
    ACONV
    (Abs (Var x ty) body)
    (Abs (Var y ty) (VSUBST [(Var y ty,Var x ty)] body)) -/
theorem replace_binder_ACONV (sig : SIG) (x : mlstring) (ty : type) (y : mlstring) :
    ∀ body,
        term_ok sig (Abs (Var x ty) body) ∧
        ¬ VFREE_IN (Var y ty) body →
        ACONV
        (Abs (Var x ty) body)
        (Abs (Var y ty) (VSUBST [(Var y ty, Var x ty)] body)) := by
  intro b
  rw [term_ok_abs]
  rintro ⟨⟨_,_,e,p,q⟩,h⟩
  cases e
  have w := term_ok_welltyped _ _ q
  have z := term_ok_welltyped _ _ (term_ok_vsubst_variant sig b y x ty ⟨q,p⟩)
  apply (ACONV_db _ _ ⟨⟨_,.abs ((WELLTYPED _).mp w)⟩,⟨_,.abs ((WELLTYPED _).mp z)⟩⟩).mpr
  rw [db,db,VSUBST_dbVSUBST _ _ ⟨w,by intro a v m; simp [MEM] at m; obtain ⟨rfl,rfl⟩ := m; exact ⟨⟨_,.var⟩,_,_,rfl⟩⟩]
  have k := bind_dbVSUBST_cons (db b) (y,ty) (x,ty) 0 [] (by
    rw [dbVSUBST_nil, dbVFREE_IN_bind _ _ _ _ ()]
    exact fun m => h ((dbVFREE_IN_VFREE_IN _ _ w).mp m.2))
  rw [dbVSUBST_nil] at k
  exact congrArg (dbAbs ty) k.symm

/- HOL4: ∀ty σ. DISJOINT (tycons ty) (FDOM (FST σ)) ⇒ ty_esubst σ ty = ty -/
theorem ty_esubst_no_tycons {α : Type} :
    ∀ ty (σ : fmap mlstring (List mlstring × type) × α), DISJOINT (tycons ty) (FDOM (Prod.fst σ)) → ty_esubst σ ty = ty := by
  intro t σ
  induction t using TYPE_SUBST.induct with
  | case1 => simp [ty_esubst]
  | case2 x l ih =>
    intro g
    have d : ∀ n, n ∈ tycons (Tyapp x l) → n ∉ FDOM σ.1 := by
      intro n h k
      exact (show EMPTY n from (congrFun g n) ▸ (show INTER (tycons (Tyapp x l)) (FDOM σ.1) n from ⟨h,k⟩))
    simp only [tycons] at d
    have m := d x (.inl (.inl rfl))
    change ¬ (FLOOKUP σ.1 x).isSome = true at m
    have f : FLOOKUP σ.1 x = none := by cases e : FLOOKUP σ.1 x <;> simp_all
    have a : l.map (ty_esubst σ) = l := by
      suffices h : ∀ t ∈ l, ty_esubst σ t = t from by simpa using List.map_congr_left (g := id) h
      intro t p
      apply ih _ p
      funext n
      apply propext
      exact ⟨fun h => d n (.inr ⟨tycons t,List.mem_map.mpr ⟨_,p,rfl⟩,h.1⟩) h.2,False.elim⟩
    rw [ty_esubst,f,a]

/- HOL4: ∀ty i.
    tycons (TYPE_SUBST i ty) ⊆
           tycons ty ∪ BIGUNION (IMAGE (tycons ∘ FST) (set i)) -/
theorem tycons_TYPE_SUBST :
    ∀ ty i,
        SUBSET (tycons (TYPE_SUBST i ty))
          (UNION (tycons ty) (BIGUNION (IMAGE (tycons ∘ Prod.fst) (LIST_TO_SET i)))) := by
  intro t i
  induction t using TYPE_SUBST.induct with
  | case1 x =>
    rw [TYPE_SUBST]
    rcases REV_ASSOCD_MEM i (Tyvar x) (Tyvar x) with m|e
    · exact fun n p => .inr ⟨_,⟨_,rfl,m⟩,p⟩
    · rw [e]; exact fun n p => .inl p
  | case2 x l ih =>
    rw [TYPE_SUBST,tycons,tycons]
    rintro n (h|⟨s,m,p⟩)
    · exact .inl (.inl h)
    · obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
      obtain ⟨t,q,rfl⟩ := List.mem_map.mp b
      rcases ih t q n p with h|h
      · exact .inl (.inr ⟨_,List.mem_map.mpr ⟨_,q,rfl⟩,h⟩)
      · exact .inr h

/- HOL4: ∀ty. esubsts_ok sig σ ⇒ ty_esubst σ (ty_esubst σ ty) = ty_esubst σ ty -/
theorem ty_esubst_idempotent (sig : SIG) (σ : ESub) :
    ∀ ty, esubsts_ok sig σ → ty_esubst σ (ty_esubst σ ty) = ty_esubst σ ty := by
  intro t g
  induction t using TYPE_SUBST.induct with
  | case1 => simp [ty_esubst]
  | case2 n l ih =>
    rw [ty_esubst]
    cases e : FLOOKUP σ.1 n with
    | none =>
      simp only [ty_esubst,e,List.map_map]
      exact congrArg (Tyapp n) (List.map_congr_left ih)
    | some z =>
      obtain ⟨p,q⟩ := (FLOOKUP_FAPPLY ..).mp e
      obtain ⟨_,ps,b,_,r,_,_,_,d⟩ := g.2.2.2.1 n p
      rw [q] at r
      cases r
      have aux : ∀ u i, DISJOINT (tycons u) (FDOM σ.1) →
          (∀ v k, MEM (v,k) i → ty_esubst σ v = v) →
          ty_esubst σ (TYPE_SUBST i u) = TYPE_SUBST i u := by
        intro u i
        induction u using TYPE_SUBST.induct with
        | case1 x =>
          intro _ h
          rw [TYPE_SUBST]
          rcases REV_ASSOCD_MEM i (Tyvar x) (Tyvar x) with m|m
          · exact h _ _ m
          · rw [m,ty_esubst]
        | case2 x a ia =>
          intro h f
          have ok := ty_esubst_no_tycons _ σ h
          rw [tycons] at h
          have bad : ∀ y, UNION (INSERT x EMPTY) (BIGUNION (LIST_TO_SET (a.map tycons))) y → y ∉ FDOM σ.1 :=
            fun y m k => Eq.mp (congrFun h y) ⟨m,k⟩
          have hn := bad x (.inl (.inl rfl))
          change ¬ (FLOOKUP σ.1 x).isSome = true at hn
          have fe : FLOOKUP σ.1 x = none := by cases z : FLOOKUP σ.1 x <;> simp_all
          rw [TYPE_SUBST,ty_esubst,fe]
          simp only [MAP,List.map_map]
          apply congrArg (Tyapp x)
          apply List.map_congr_left
          intro t m
          apply ia _ m _ f
          funext y
          exact propext ⟨fun k => bad y (.inr ⟨tycons t,List.mem_map.mpr ⟨_,m,rfl⟩,k.1⟩) k.2,False.elim⟩
      apply aux _ _ d
      intro v k m
      obtain ⟨t,p,rfl⟩ := List.mem_map.mp (MEM_ZIP_FST _ _ _ m)
      exact ih t p

/- HOL4: ∀tm1 tm2.
    theory_ok (sig, axs) ∧
    esubsts_ok sig σ ∧
    term_ok sig tm1 ∧
    term_ok sig tm2 ∧
    ACONV tm1 tm2 ⇒
    ACONV (esubst σ avds1 tm1) (esubst σ avds2 tm2) -/
theorem esubst_ACONV (sig : SIG) (axs : set term) (σ : ESub) (avds1 avds2 : List mlstring) :
    ∀ tm1 tm2,
        theory_ok (sig, axs) ∧
        esubsts_ok sig σ ∧
        term_ok sig tm1 ∧
        term_ok sig tm2 ∧
        ACONV tm1 tm2 →
        ACONV (esubst σ avds1 tm1) (esubst σ avds2 tm2) := by
  rintro a b ⟨h,g,p,q,e⟩
  apply (ACONV_db _ _ ⟨esubst_welltyped sig axs σ a avds1 ⟨h,p,g⟩,esubst_welltyped sig axs σ b avds2 ⟨h,q,g⟩⟩).mpr
  rw [db_esubst_thm sig σ a avds1 ⟨g,p⟩,db_esubst_thm sig σ b avds2 ⟨g,q⟩,
    (ACONV_db a b ⟨term_ok_welltyped _ _ p,term_ok_welltyped _ _ q⟩).mp e]

/- HOL4: ∀h1 y hyps.
    MEM h1 hyps ∧
    ¬MEM y (FLAT (MAP tm_names hyps)) ⇒
    ¬VFREE_IN (Var y ty) h1 -/
theorem esubst_binder_fresh_on_hyps (ty : type) :
    ∀ h1 y hyps,
        MEM h1 hyps ∧
        ¬ MEM y (FLAT (MAP tm_names hyps)) →
        ¬ VFREE_IN (Var y ty) h1 := by
  rintro t y l ⟨m,h⟩ p
  apply h
  clear h
  induction l with
  | nil => cases m
  | cons a l ih =>
    simp only [MAP,List.map_cons,FLAT,MEM,List.mem_append]
    cases m with
    | head => exact .inl (VFREE_IN_tm_names _ _ _ p)
    | tail _ m => exact .inr (ih m)

/- HOL4: ∀σ avds sig x y ty l.
    term_ok sig l ∧
    type_ok (tysof sig) ty ∧
    esubsts_ok sig σ ∧
    ¬MEM y (tm_names l) ⇒
    ∃body1. esubst_ty0 [(Var y ty, Var y (ty_esubst σ ty))] σ avds
                       (VSUBST [(Var y ty, Var x ty)] l) = return body1 -/
theorem esubst_ty0_abs_avds_binder :
    ∀ σ avds sig x y ty l,
        term_ok sig l ∧
        type_ok (tysof sig) ty ∧
        esubsts_ok sig σ ∧
        ¬ MEM y (tm_names l) →
        ∃ body1, esubst_ty0 [(Var y ty, Var y (ty_esubst σ ty))] σ avds
                           (VSUBST [(Var y ty, Var x ty)] l) = errorMonad.error.return body1 := by
  rintro σ a s x y u b ⟨p,q,g,n⟩
  have w := term_ok_vsubst_variant s b y x u ⟨p,q⟩
  apply (neq_error _).mp
  intro e he
  have z := esubst_ty0_impossible1 s [(Var y u,Var y (ty_esubst σ u))] σ a _ ⟨g,?_,w⟩
  · obtain ⟨v,r,t,m,_,ne,f,_⟩ := z.1 e he
    rw [REV_ASSOCD] at f
    split at f
    · rename_i d
      simp at d f
      rw [FVs_VSUBST_CASES s _ _ _ _ _ _ p] at m
      have bad : ∀ ty, (y,ty) ∉ FVs b := fun ty k => n (FVs_in_tm_names _ _ _ k)
      grind
    · simp [REV_ASSOCD] at f; contradiction
  · intro k v m
    simp [MEM] at m
    exact ⟨_,_,m.2,m.1⟩

/- HOL4: theory_ok (sig, axs) ∧
  esubsts_ok sig σ ∧
  term_ok sig tm ∧
  tm has_type ty ⇒
  esubst σ avds tm has_type ty_esubst σ ty -/
theorem esubst_has_type1 (sig : SIG) (axs : set term) (σ : ESub) (tm : term) (ty : type)
    (avds : List mlstring) :
    theory_ok (sig, axs) ∧
      esubsts_ok sig σ ∧
      term_ok sig tm ∧
      has_type tm ty →
      has_type (esubst σ avds tm) (ty_esubst σ ty) := by
  rintro ⟨h,g,p,k⟩
  apply esubst_has_type sig axs σ avds
  refine ⟨h,?_,p,g⟩
  apply (typeof_has_type _ _ (esubst_ty_welltyped sig σ tm avds ⟨p,g⟩)).mpr
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig avds σ tm ⟨g,p⟩
  simp only [esubst_ty,e]
  rw [esubst_ty0_type sig [] σ avds tm ⟨g,by simp [MEM],p⟩ v e, has_type_typeof _ _ k]

/- HOL4: FILTER (λp. ¬MEM p lst) lst = [] -/
theorem FILTER_empty {α : Type} (lst : List α) :
    FILTER (fun p => ¬ MEM p lst) lst = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  have h := (Aux.PartA.filterMem _ _ _).mp m
  exact h.2 h.1

/- HOL4: term_ok sig a ∧
  (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty) ⇒
  VSUBST ilist (a === b) = VSUBST ilist a === VSUBST ilist b -/
theorem VSUBST_equation (sig : SIG) (a : term) (ilist : List (term × term)) (b : term) :
    term_ok sig a ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty) →
      VSUBST ilist (equation a b) = equation (VSUBST ilist a) (VSUBST ilist b) := by
  rintro ⟨p,h⟩
  have e := has_type_typeof _ _ (vsubst_has_type a _ ilist ⟨(WELLTYPED a).mp (term_ok_welltyped _ _ p),h⟩)
  simp [equation,holSyntax.Equal,VSUBST,e]

/- HOL4: VSUBST [z, y] (Var x ty) = if Var x ty = y then z else Var x ty -/
theorem VSUBST_sing_var (z y : term) (x : mlstring) (ty : type) :
    VSUBST [(z, y)] (Var x ty) = if Var x ty = y then z else Var x ty := by
  simp [VSUBST,REV_ASSOCD,eq_comm]

/- HOL4: welltyped e1 ∧ welltyped e2 ⇒
  INST tyin (Comb e1 e2) = Comb (INST tyin e1) (INST tyin e2) -/
theorem INST_COMB (e1 e2 : term) (tyin : List (type × type)) :
    welltyped e1 ∧ welltyped e2 →
      INST tyin (Comb e1 e2) = Comb (INST tyin e1) (INST tyin e2) := by
  rintro ⟨a,b⟩
  obtain ⟨x,p⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT tyin e1 a)
  obtain ⟨y,q⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT tyin e2 b)
  unfold INST
  rw [INST_CORE,p,q]
  simp [IS_CLASH,RESULT]

/- HOL4: ACONV (Comb a b) (Comb x y) ⇔ ACONV a x ∧ ACONV b y -/
theorem ACONV_COMB (a b x y : term) :
    ACONV (Comb a b) (Comb x y) ↔ ACONV a x ∧ ACONV b y := by
  constructor
  · intro h; cases h; exact ⟨by assumption,by assumption⟩
  · exact fun h => holSyntax.RACONV.comb h.1 h.2

/- HOL4: ∀ty tys i. type_ok tys (TYPE_SUBST i ty) ⇒ type_ok tys ty -/
theorem type_ok_TYPE_SUBST_inv :
    ∀ ty tys i, type_ok tys (TYPE_SUBST i ty) → type_ok tys ty := by
  intro t tys i
  induction t using TYPE_SUBST.induct with
  | case1 => simp [type_ok]
  | case2 n l ih =>
    rw [TYPE_SUBST,type_ok,type_ok]
    rintro ⟨e,p⟩
    exact ⟨by simpa [LENGTH,MAP] using e,Aux.PartA.everyMem.mpr (fun x m => ih x m (Aux.PartA.everyMem.mp p _ (List.mem_map.mpr ⟨_,m,rfl⟩)))⟩

/- HOL4: esubsts_ok sig σ ∧ FLOOKUP (SND σ) m = SOME (repl, decl_ty) ⇒
  CLOSED repl ∧
  welltyped repl ∧
  typeof repl = ty_esubst σ decl_ty ∧
  set (tvars repl) ⊆ set (tyvars (typeof repl)) ∧
  FLOOKUP (tmsof sig) m = SOME decl_ty -/
theorem esubsts_ok_FLOOKUP_tmsof (sig : SIG) (σ : ESub) (m : mlstring) (repl : term)
    (decl_ty : type) :
    esubsts_ok sig σ ∧ FLOOKUP (Prod.snd σ) m = some (repl, decl_ty) →
      CLOSED repl ∧
      welltyped repl ∧
      typeof repl = ty_esubst σ decl_ty ∧
      SUBSET (LIST_TO_SET (tvars repl)) (LIST_TO_SET (tyvars (typeof repl))) ∧
      FLOOKUP (tmsof sig) m = some decl_ty := by
  rintro ⟨h,e⟩
  obtain ⟨m',f⟩ := (FLOOKUP_FAPPLY ..).mp e
  obtain ⟨t,r,d,a,b,c,k,u,p,g⟩ := h.2.2.2.2 m m'
  rw [f] at b
  cases b
  subst t
  exact ⟨k,term_ok_welltyped _ _ p,g,u,a⟩

/- HOL4: esubsts_ok sig σ ∧ type_ok (tysof sig) ty ∧ is_instance ty0 ty ⇒
  ∃s. match_type (ty_esubst σ ty0) (ty_esubst σ ty) = SOME s ∧
      TYPE_SUBST s (ty_esubst σ ty0) = ty_esubst σ ty -/
theorem ty_esubst_match_type (sig : SIG) (σ : ESub) (ty ty0 : type) :
    esubsts_ok sig σ ∧ type_ok (tysof sig) ty ∧ is_instance ty0 ty →
      ∃ s, match_type (ty_esubst σ ty0) (ty_esubst σ ty) = some s ∧
          TYPE_SUBST s (ty_esubst σ ty0) = ty_esubst σ ty := by
  rintro ⟨h,p,i,a⟩
  subst ty
  have q := type_ok_TYPE_SUBST_inv _ _ _ p
  obtain ⟨j,e⟩ := ty_esubst_TYPE_SUBST sig.1 sig.2 σ ty0 i ⟨h,p⟩
  obtain ⟨s,k⟩ := match_type_complete _ _ ⟨j,e.symm⟩
  exact ⟨s,k,match_type_SOME _ _ _ (type_ok_arities_match (tysof sig) _ _ ⟨esubsts_ok_type_ok sig σ _ ⟨h,q⟩,esubsts_ok_type_ok sig σ _ ⟨h,p⟩⟩) k⟩

/- HOL4: ∀dbtm s1 s2.
    (∀v. MEM v (dbtyvars dbtm) ⇒
         REV_ASSOCD (Tyvar v) s1 (Tyvar v) = REV_ASSOCD (Tyvar v) s2 (Tyvar v)) ⇒
    dbINST s1 dbtm = dbINST s2 dbtm -/
theorem dbINST_cong :
    ∀ dbtm s1 s2,
        (∀ v, MEM v (dbtyvars dbtm) →
             REV_ASSOCD (Tyvar v) s1 (Tyvar v) = REV_ASSOCD (Tyvar v) s2 (Tyvar v)) →
        dbINST s1 dbtm = dbINST s2 dbtm := by
  intro t i j
  induction t <;> simp [dbINST,dbtyvars,TYPE_SUBST_tyvars,MEM] at * <;> grind

/- HOL4: ∀dbtm v k. set (dbtyvars (bind v k dbtm)) ⊆ set (dbtyvars dbtm) -/
theorem dbtyvars_bind :
    ∀ dbtm v k, SUBSET (LIST_TO_SET (dbtyvars (holSyntaxExtra.bind v k dbtm)))
        (LIST_TO_SET (dbtyvars dbtm)) := by
  intro t v
  induction t <;> simp [holSyntaxExtra.bind,dbtyvars,SUBSET,LIST_TO_SET,MEM] at * <;> intros <;> try split at *
  all_goals (try simp_all [dbtyvars]) <;> grind

/- HOL4: ∀tm. welltyped tm ⇒ set (dbtyvars (db tm)) ⊆ set (tvars tm) -/
theorem dbtyvars_db :
    ∀ tm, welltyped tm → SUBSET (LIST_TO_SET (dbtyvars (db tm))) (LIST_TO_SET (tvars tm)) := by
  intro t w
  obtain ⟨u,h⟩ := w
  induction h with
  | var => exact fun _ h => h
  | const => exact fun _ h => h
  | comb _ _ ia ib =>
    intro x m
    rw [db,dbtyvars] at m
    rw [tvars]
    rw [MEM_LIST_UNION]
    exact (List.mem_append.mp m).imp (ia x) (ib x)
  | abs _ ih =>
    intro x m
    rw [db,dbtyvars] at m
    rw [tvars]
    rw [MEM_LIST_UNION]
    exact (List.mem_append.mp m).imp (fun a => a) (fun a => ih x (dbtyvars_bind _ _ _ x a))

/- HOL4: ∀dbtm tyin1 tyin2.
    dbINST tyin1 (dbINST tyin2 dbtm) =
    dbINST (MAP (λ(ty,a). (TYPE_SUBST tyin1 ty, a)) tyin2 ++ tyin1) dbtm -/
theorem dbINST_compose :
    ∀ dbtm tyin1 tyin2,
        dbINST tyin1 (dbINST tyin2 dbtm) =
        dbINST (MAP (fun (ty, a) => (TYPE_SUBST tyin1 ty, a)) tyin2 ++ tyin1) dbtm := by
  intro t i j
  induction t <;> simp [dbINST,TYPE_SUBST_compose,PAIR_MAP,I, *] <;> rfl

/- HOL4: ∀dbtm tyin.
    EVERY (type_ok (tysof sig)) (MAP FST tyin) ∧
    esubsts_ok sig σ ∧ vtys_ok sig dbtm ∧ dbconsts_ok sig dbtm ⇒
    db_esubst σ (dbINST tyin dbtm) =
    dbINST (MAP (λ(ty,a). (ty_esubst σ ty,a)) tyin) (db_esubst σ dbtm) -/
theorem db_esubst_dbINST_comm (sig : SIG) (σ : ESub) :
    ∀ dbtm tyin,
        EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) ∧
        esubsts_ok sig σ ∧ vtys_ok sig dbtm ∧ dbconsts_ok sig dbtm →
        db_esubst σ (dbINST tyin dbtm) =
        dbINST (MAP (fun (ty, a) => (ty_esubst σ ty, a)) tyin) (db_esubst σ dbtm) := by
  intro t i
  let j := MAP (fun p : type × type => (ty_esubst σ p.1,p.2)) i
  induction t with
  | dbBound => intros; rfl
  | dbVar x u =>
    rintro ⟨h,g,p,_⟩
    exact congrArg (dbVar x) (ty_esubst_TYPE_SUBST_comm sig.1 sig.2 σ u i ⟨g,type_ok_TYPE_SUBST _ _ _ ⟨p,h⟩⟩)
  | dbComb a b ia ib =>
    rintro ⟨h,g,⟨p,q⟩,r,s⟩
    have e := congr (congrArg dbComb (ia ⟨h,g,p,r⟩)) (ib ⟨h,g,q,s⟩)
    exact e
  | dbAbs u b ih =>
    rintro ⟨h,g,⟨p,q⟩,r⟩
    have e := congr (congrArg dbAbs (ty_esubst_TYPE_SUBST_comm sig.1 sig.2 σ u i ⟨g,type_ok_TYPE_SUBST _ _ _ ⟨p,h⟩⟩)) (ih ⟨h,g,q,r⟩)
    exact e
  | dbConst x u =>
    rintro ⟨h,g,p,q⟩
    have pi := type_ok_TYPE_SUBST sig.1 i u ⟨p,h⟩
    have e := ty_esubst_TYPE_SUBST_comm sig.1 sig.2 σ u i ⟨g,pi⟩
    simp only [db_esubst,dbINST,db_esubst_ty,db_esubst_tm]
    cases l : FLOOKUP σ.2 x with
    | none => exact congrArg (dbConst x) e
    | some v =>
      obtain ⟨r,d⟩ := v
      obtain ⟨_,w,ty,sub,lk⟩ := esubsts_ok_FLOOKUP_tmsof sig σ x r d ⟨g,l⟩
      have inst := q d lk
      have inst' : is_instance d (TYPE_SUBST i u) := by
        obtain ⟨k,rfl⟩ := inst
        rw [TYPE_SUBST_compose]
        exact ⟨_,rfl⟩
      obtain ⟨k,a,b⟩ := ty_esubst_match_type sig σ u d ⟨g,p,inst⟩
      obtain ⟨m,c,f⟩ := ty_esubst_match_type sig σ _ d ⟨g,pi,inst'⟩
      simp only [a,c,dbINST_compose]
      apply dbINST_cong
      intro z mz
      have mt := sub z (dbtyvars_db r w z mz)
      rw [ty] at mt
      have eq : TYPE_SUBST (MAP (fun (t,s) => (TYPE_SUBST j t,s)) k ++ j) (ty_esubst σ d) =
          TYPE_SUBST m (ty_esubst σ d) := by
        rw [f,e,← b,TYPE_SUBST_compose]
        rfl
      exact (TYPE_SUBST_tyvars _ _ _).mp eq z mt

/- HOL4: db_esubst_ilist ilist σ (dbConst m t) = [] -/
theorem db_esubst_ilist_const (ilist : List (dbterm_t × dbterm_t)) (σ : ESub) (m : mlstring)
    (t : type) :
    db_esubst_ilist ilist σ (dbConst m t) = [] := by
  rfl

/- HOL4: esubsts_ok sig σ ⇒
  ∀u uty.
    dbVFREE_IN (dbVar u uty) (db_esubst_ty σ tm) ⇔
      ∃oty. dbVFREE_IN (dbVar u oty) tm ∧ uty = ty_esubst σ oty -/
theorem db_esubst_ty_VFREE_IN (sig : SIG) (σ : ESub) (tm : dbterm_t) :
    esubsts_ok sig σ →
      ∀ u uty,
        dbVFREE_IN (dbVar u uty) (db_esubst_ty σ tm) ↔
          ∃ oty, dbVFREE_IN (dbVar u oty) tm ∧ uty = ty_esubst σ oty := by
  intro _ x t
  induction tm <;> simp [db_esubst_ty,dbVFREE_IN, *, eq_comm] <;> grind

/- HOL4: no_dbvar_collapse σ (dbComb dbtm1 dbtm2) ⇒
  no_dbvar_collapse σ dbtm1 ∧ no_dbvar_collapse σ dbtm2 -/
theorem no_dbvar_collapse_comb {α : Type} (σ : fmap mlstring (List mlstring × type) × α)
    (dbtm1 dbtm2 : dbterm_t) :
    no_dbvar_collapse σ (dbComb dbtm1 dbtm2) →
      no_dbvar_collapse σ dbtm1 ∧ no_dbvar_collapse σ dbtm2 := by
  simp only [no_dbvar_collapse,dbVFREE_IN]; grind

/- HOL4: no_dbvar_collapse σ (dbAbs ty t) ⇒ no_dbvar_collapse σ t -/
theorem no_dbvar_collapse_abs {α : Type} (σ : fmap mlstring (List mlstring × type) × α) (ty : type)
    (t : dbterm_t) :
    no_dbvar_collapse σ (dbAbs ty t) → no_dbvar_collapse σ t := by
  simp [no_dbvar_collapse,dbVFREE_IN]

/- HOL4: welltyped tm ∧ no_var_collapse σ tm ⇒ no_dbvar_collapse σ (db tm) -/
theorem no_var_collapse_no_dbvar_collapse (tm : term) (σ : ESub) :
    welltyped tm ∧ no_var_collapse σ tm → no_dbvar_collapse σ (db tm) := by
  rintro ⟨w,h⟩ x a b ⟨p,q,n⟩
  exact h x a b ⟨(dbVFREE_IN_VFREE_IN _ _ w).mp p,(dbVFREE_IN_VFREE_IN _ _ w).mp q,n⟩

/- HOL4: no_combined_collapse σ ilist (dbComb dbtm1 dbtm2) ⇒
  no_combined_collapse σ ilist dbtm1 ∧ no_combined_collapse σ ilist dbtm2 -/
theorem no_combined_collapse_comb {α β : Type} (σ : fmap mlstring (List mlstring × type) × α)
    (ilist : List (β × dbterm_t)) (dbtm1 dbtm2 : dbterm_t) :
    no_combined_collapse σ ilist (dbComb dbtm1 dbtm2) →
      no_combined_collapse σ ilist dbtm1 ∧ no_combined_collapse σ ilist dbtm2 := by
  simp only [no_combined_collapse,dbVFREE_IN]; grind

/- HOL4: no_combined_collapse σ ilist (dbAbs ty t) ⇒ no_combined_collapse σ ilist t -/
theorem no_combined_collapse_abs {α β : Type} (σ : fmap mlstring (List mlstring × type) × α)
    (ilist : List (β × dbterm_t)) (ty : type) (t : dbterm_t) :
    no_combined_collapse σ ilist (dbAbs ty t) → no_combined_collapse σ ilist t := by
  simp [no_combined_collapse,dbVFREE_IN]

/- HOL4: no_dbvar_collapse σ dbtm ∧
  (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty ∧ dbVFREE_IN s dbtm) ⇒
  no_combined_collapse σ ilist dbtm -/
theorem no_dbvar_collapse_no_combined_collapse {α β : Type}
    (σ : fmap mlstring (List mlstring × type) × α) (dbtm : dbterm_t) (ilist : List (β × dbterm_t)) :
    no_dbvar_collapse σ dbtm ∧
      (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty ∧ dbVFREE_IN s dbtm) →
      no_combined_collapse σ ilist dbtm := by
  rintro ⟨h,g⟩ x a b ⟨p,⟨v,m⟩,e⟩
  obtain ⟨_,_,_,q⟩ := g _ _ m
  refine h x a b ⟨?_,q,e⟩
  rcases p with p|⟨w,r⟩
  · exact p
  · obtain ⟨_,_,_,f⟩ := g _ _ r
    exact f

/- HOL4: ∀ilist x ty d.
    (∀ty'. (∃v'. MEM (v', dbVar x ty') ilist) ∧ ty' ≠ ty ⇒
           ty_esubst σ ty' ≠ ty_esubst σ ty) ∧
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty) ⇒
    db_esubst_ty σ (REV_ASSOCD (dbVar x ty) ilist d) =
    REV_ASSOCD (dbVar x (ty_esubst σ ty))
               (MAP (λ(v,k). (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
               (db_esubst_ty σ d) -/
theorem db_esubst_ty_REV_ASSOCD_comm_gen {α : Type} (σ : fmap mlstring (List mlstring × type) × α) :
    ∀ ilist x ty d,
        (∀ ty', (∃ v', MEM (v', dbVar x ty') ilist) ∧ ty' ≠ ty →
               ty_esubst σ ty' ≠ ty_esubst σ ty) ∧
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty) →
        db_esubst_ty σ (REV_ASSOCD (dbVar x ty) ilist d) =
        REV_ASSOCD (dbVar x (ty_esubst σ ty))
                   (MAP (fun (v, k) => (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
                   (db_esubst_ty σ d) := by
  intro l x t d
  induction l with
  | nil => intro; rfl
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    rintro ⟨h,g⟩
    obtain ⟨y,u,rfl⟩ := g _ _ (.head _)
    have e := ih ⟨fun z ⟨⟨w,m⟩,ne⟩ => h z ⟨⟨w,.tail _ m⟩,ne⟩,fun w a m => g w a (.tail _ m)⟩
    by_cases n : y = x
    · subst y
      by_cases q : u = t
      · simp [q,REV_ASSOCD,MAP,db_esubst_ty]
      · have bad := h u ⟨⟨v,.head _⟩,q⟩
        simp [REV_ASSOCD,MAP,db_esubst_ty,q,bad,e]
    · simp [REV_ASSOCD,MAP,db_esubst_ty,n,e]

/- HOL4: ∀ilist x ty.
    (∀ty'. (∃v'. MEM (v', dbVar x ty') ilist) ∧ ty' ≠ ty ⇒
           ty_esubst σ ty' ≠ ty_esubst σ ty) ∧
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty) ⇒
    db_esubst_ty σ (REV_ASSOCD (dbVar x ty) ilist (dbVar x ty)) =
    REV_ASSOCD (dbVar x (ty_esubst σ ty))
               (MAP (λ(v,k). (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
               (dbVar x (ty_esubst σ ty)) -/
theorem db_esubst_ty_REV_ASSOCD_comm {α : Type} (σ : fmap mlstring (List mlstring × type) × α) :
    ∀ ilist x ty,
        (∀ ty', (∃ v', MEM (v', dbVar x ty') ilist) ∧ ty' ≠ ty →
               ty_esubst σ ty' ≠ ty_esubst σ ty) ∧
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty) →
        db_esubst_ty σ (REV_ASSOCD (dbVar x ty) ilist (dbVar x ty)) =
        REV_ASSOCD (dbVar x (ty_esubst σ ty))
                   (MAP (fun (v, k) => (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
                   (dbVar x (ty_esubst σ ty)) := by
  intro l x t h
  exact db_esubst_ty_REV_ASSOCD_comm_gen σ l x t (dbVar x t) h

/- HOL4: ∀dbtm ilist.
    no_combined_collapse σ ilist dbtm ∧
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty) ⇒
    db_esubst_ty σ (dbVSUBST ilist dbtm) =
    dbVSUBST (MAP (λ(v,k). (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
             (db_esubst_ty σ dbtm) -/
theorem db_esubst_ty_dbVSUBST_comm {α : Type} (σ : fmap mlstring (List mlstring × type) × α) :
    ∀ dbtm ilist,
        no_combined_collapse σ ilist dbtm ∧
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty) →
        db_esubst_ty σ (dbVSUBST ilist dbtm) =
        dbVSUBST (MAP (fun (v, k) => (db_esubst_ty σ v, db_esubst_ty σ k)) ilist)
                 (db_esubst_ty σ dbtm) := by
  intro t l
  induction t with
  | dbVar x u =>
    rintro ⟨h,g⟩
    apply db_esubst_ty_REV_ASSOCD_comm σ l x u
    exact ⟨fun a p => Ne.symm (h x u a ⟨.inl rfl,p.1,Ne.symm p.2⟩),g⟩
  | dbComb a b ia ib =>
    rintro ⟨h,g⟩
    obtain ⟨p,q⟩ := no_combined_collapse_comb _ _ _ _ h
    simp [dbVSUBST,db_esubst_ty,ia ⟨p,g⟩,ib ⟨q,g⟩]
  | dbAbs u b ih =>
    rintro ⟨h,g⟩
    simp [dbVSUBST,db_esubst_ty,ih ⟨no_combined_collapse_abs _ _ _ _ h,g⟩]
  | _ => intros; rfl

/- HOL4: ∀dbt z ty' tyin.
    dbVFREE_IN (dbVar z ty') (dbINST tyin dbt) ⇔
    ∃oty. dbVFREE_IN (dbVar z oty) dbt ∧ ty' = TYPE_SUBST tyin oty -/
theorem dbVFREE_IN_dbINST :
    ∀ dbt z ty' tyin,
        dbVFREE_IN (dbVar z ty') (dbINST tyin dbt) ↔
        ∃ oty, dbVFREE_IN (dbVar z oty) dbt ∧ ty' = TYPE_SUBST tyin oty := by
  intro t z u i
  induction t <;> simp [dbINST,dbVFREE_IN, *, eq_comm] <;> grind

/- HOL4: ∀dbt.
    (¬∃n ty. dbVFREE_IN (dbVar n ty) dbt) ⇒
    (¬∃n ty. dbVFREE_IN (dbVar n ty) (dbINST tyin dbt)) -/
theorem dbINST_CLOSED (tyin : List (type × type)) :
    ∀ dbt,
        (¬ ∃ n ty, dbVFREE_IN (dbVar n ty) dbt) →
        (¬ ∃ n ty, dbVFREE_IN (dbVar n ty) (dbINST tyin dbt)) := by
  rintro t h ⟨x,u,p⟩
  obtain ⟨a,q,_⟩ := (dbVFREE_IN_dbINST _ _ _ _).mp p
  exact h ⟨_,_,q⟩

/- HOL4: ∀dbt.
    (¬∃n ty. dbVFREE_IN (dbVar n ty) dbt) ⇒
    dbVSUBST ilist dbt = dbt -/
theorem dbVSUBST_CLOSED (ilist : List (dbterm_t × dbterm_t)) :
    ∀ dbt,
        (¬ ∃ n ty, dbVFREE_IN (dbVar n ty) dbt) →
        dbVSUBST ilist dbt = dbt := by
  intro t h
  induction t <;> simp [dbVFREE_IN,dbVSUBST] at * <;> grind

/- HOL4: CLOSED tm ∧ welltyped tm ⇒ (¬∃n ty. dbVFREE_IN (dbVar n ty) (db tm)) -/
theorem CLOSED_dbCLOSED (tm : term) :
    CLOSED tm ∧ welltyped tm → (¬ ∃ n ty, dbVFREE_IN (dbVar n ty) (db tm)) := by
  rintro ⟨h,w⟩ ⟨x,u,p⟩
  exact h x u ((dbVFREE_IN_VFREE_IN _ _ w).mp p)

/- HOL4: ∀ilist.
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty ∧ vtys_ok sig s2) ∧
    esubsts_ok sig σ ⇒
    db_esubst_tm σ (REV_ASSOCD (dbVar m t) ilist (dbVar m t)) =
    REV_ASSOCD (dbVar m t) (MAP (λ(v,k). (db_esubst_tm σ v,k)) ilist)
               (dbVar m t) -/
theorem db_esubst_tm_dbVSUBST_comm_aux (sig : SIG) (σ : ESub) (m : mlstring) (t : type) :
    ∀ ilist,
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty ∧ vtys_ok sig s2) ∧
        esubsts_ok sig σ →
        db_esubst_tm σ (REV_ASSOCD (dbVar m t) ilist (dbVar m t)) =
        REV_ASSOCD (dbVar m t) (MAP (fun (v, k) => (db_esubst_tm σ v, k)) ilist)
                   (dbVar m t) := by
  intro l _
  rw [REV_ASSOCD_MAP]
  split
  · rfl
  · rename_i h
    rw [REV_ASSOCD_EQ_DEFAULT_i _ _ _ (fun a => .inl (fun p => h ⟨a,p⟩))]
    rfl

/- HOL4: ∀dbtm ilist.
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty ∧ vtys_ok sig s2) ∧
    esubsts_ok sig σ ⇒
    db_esubst_tm σ (dbVSUBST ilist dbtm) =
    dbVSUBST (MAP (λ(v,k). (db_esubst_tm σ v, k)) ilist)
             (db_esubst_tm σ dbtm) -/
theorem db_esubst_tm_dbVSUBST_comm (sig : SIG) (σ : ESub) :
    ∀ dbtm ilist,
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty ∧ vtys_ok sig s2) ∧
        esubsts_ok sig σ →
        db_esubst_tm σ (dbVSUBST ilist dbtm) =
        dbVSUBST (MAP (fun (v, k) => (db_esubst_tm σ v, k)) ilist)
                 (db_esubst_tm σ dbtm) := by
  intro t l h
  induction t with
  | dbVar x u => exact db_esubst_tm_dbVSUBST_comm_aux sig σ x u l h
  | dbConst x u =>
    rw [dbVSUBST,db_esubst_tm]
    split
    · rfl
    · rename_i r d e
      split
      · rfl
      · obtain ⟨p,q,_⟩ := esubsts_ok_FLOOKUP_tmsof sig σ _ _ _ ⟨h.2,e⟩
        exact (dbVSUBST_CLOSED _ _ (dbINST_CLOSED _ _ (CLOSED_dbCLOSED _ ⟨p,q⟩))).symm
  | _ => simp [dbVSUBST,db_esubst_tm, *]

/- HOL4: ∀dbtm. esubsts_ok sig σ ∧ vtys_ok sig dbtm ⇒ vtys_ok sig (db_esubst_ty σ dbtm) -/
theorem vtys_ok_esubst_ty (sig : SIG) (σ : ESub) :
    ∀ dbtm, esubsts_ok sig σ ∧ vtys_ok sig dbtm → vtys_ok sig (db_esubst_ty σ dbtm) := by
  intro t
  induction t <;> simp [vtys_ok,db_esubst_ty] <;> grind [esubsts_ok_type_ok]

/- HOL4: ∀dbtm ilist.
    esubsts_ok sig σ ∧
    no_combined_collapse σ ilist dbtm ∧
    (∀s2 s. MEM (s2,s) ilist ⇒ ∃x ty. s = dbVar x ty ∧ vtys_ok sig s2) ⇒
    db_esubst σ (dbVSUBST ilist dbtm) =
    dbVSUBST (MAP (λ(v,k). (db_esubst σ v, db_esubst_ty σ k)) ilist)
             (db_esubst σ dbtm) -/
theorem db_esubst_dbVSUBST_comm (sig : SIG) (σ : ESub) :
    ∀ dbtm ilist,
        esubsts_ok sig σ ∧
        no_combined_collapse σ ilist dbtm ∧
        (∀ s2 s, MEM (s2, s) ilist → ∃ x ty, s = dbVar x ty ∧ vtys_ok sig s2) →
        db_esubst σ (dbVSUBST ilist dbtm) =
        dbVSUBST (MAP (fun (v, k) => (db_esubst σ v, db_esubst_ty σ k)) ilist)
                 (db_esubst σ dbtm) := by
  rintro t l ⟨h,p,g⟩
  have a : ∀ v k, MEM (v,k) l → ∃ x u, k = dbVar x u := by
    intro v k m
    obtain ⟨x,u,e,_⟩ := g _ _ m
    exact ⟨_,_,e⟩
  unfold db_esubst
  rw [db_esubst_ty_dbVSUBST_comm _ _ _ ⟨p,a⟩,db_esubst_tm_dbVSUBST_comm sig]
  · simp [MAP,Function.comp_def]
  · refine ⟨?_,h⟩
    intro v k m
    obtain ⟨⟨w,b⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨x,u,rfl,q⟩ := g _ _ n
    cases e
    exact ⟨_,_,rfl,vtys_ok_esubst_ty sig σ w ⟨h,q⟩⟩

/- HOL4: ∀n. vtys_ok sig dbtm ∧ type_ok (tysof sig) ty ⇒
      vtys_ok sig (bind (x,ty) n dbtm) -/
theorem vtys_ok_bind (sig : SIG) (dbtm : dbterm_t) (ty : type) (x : mlstring) :
    ∀ n, vtys_ok sig dbtm ∧ type_ok (tysof sig) ty →
          vtys_ok sig (holSyntaxExtra.bind (x, ty) n dbtm) := by
  induction dbtm <;> simp [holSyntaxExtra.bind, vtys_ok] <;> intros <;> try split
  all_goals simp_all [vtys_ok] <;> grind

/- HOL4: ∀n. dbconsts_ok sig dbtm ⇒
      dbconsts_ok sig (bind (x,ty) n dbtm) -/
theorem dbconsts_ok_bind (sig : SIG) (dbtm : dbterm_t) (x : mlstring) (ty : type) :
    ∀ n, dbconsts_ok sig dbtm →
          dbconsts_ok sig (holSyntaxExtra.bind (x, ty) n dbtm) := by
  induction dbtm <;> simp [holSyntaxExtra.bind, dbconsts_ok] <;> intros <;> try split
  all_goals simp_all [dbconsts_ok] <;> grind

/- HOL4: term_ok sig tm ⇒ vtys_ok sig (db tm) -/
theorem term_ok_db_vtys_ok (sig : SIG) (tm : term) :
    term_ok sig tm → vtys_ok sig (db tm) := by
  induction tm with
  | Var _ _ => exact fun h => h
  | Const x u => intro h; rw [term_ok] at h; obtain ⟨_,_,p,_⟩ := h; exact p
  | Comb a b ia ib => rw [term_ok]; exact fun h => ⟨ia h.1,ib h.2.1⟩
  | Abs v b _ ih =>
    rw [term_ok]
    rintro ⟨x,u,rfl,p,q⟩
    exact ⟨p,vtys_ok_bind sig _ u x 0 ⟨ih q,p⟩⟩

/- HOL4: term_ok sig tm ⇒ dbconsts_ok sig (db tm) -/
theorem term_ok_db_dbconsts_ok (sig : SIG) (tm : term) :
    term_ok sig tm → dbconsts_ok sig (db tm) := by
  induction tm with
  | Var _ _ => exact fun _ => trivial
  | Const x u =>
    rw [term_ok,db,dbconsts_ok]
    rintro ⟨d,e,_,q⟩ a h
    change FLOOKUP sig.2 x = some d at e
    rw [e] at h
    cases h; exact q
  | Comb a b ia ib => rw [term_ok]; exact fun h => ⟨ia h.1,ib h.2.1⟩
  | Abs v b _ ih =>
    rw [term_ok]
    rintro ⟨x,u,rfl,p,q⟩
    exact dbconsts_ok_bind sig _ x u 0 (ih q)

/- HOL4: ∀tm.
    theory_ok (sig, axs) ∧
    EVERY (type_ok (tysof sig)) (MAP FST tyin) ∧
    esubsts_ok sig σ ∧ term_ok sig tm ⇒
    ACONV (esubst σ avds1 (INST tyin tm))
          (INST (MAP (λ(ty, a). (ty_esubst σ ty, a)) tyin) (esubst σ avds2 tm)) -/
theorem esubst_INST_comm (sig : SIG) (axs : set term) (tyin : List (type × type)) (σ : ESub)
    (avds1 avds2 : List mlstring) :
    ∀ tm,
        theory_ok (sig, axs) ∧
        EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) ∧
        esubsts_ok sig σ ∧ term_ok sig tm →
        ACONV (esubst σ avds1 (INST tyin tm))
              (INST (MAP (fun (ty, a) => (ty_esubst σ ty, a)) tyin) (esubst σ avds2 tm)) := by
  rintro t ⟨h,k,g,p⟩
  have q := term_ok_INST sig _ _ ⟨p,k⟩
  have w := term_ok_welltyped _ _ p
  have z := esubst_welltyped sig axs σ t avds2 ⟨h,p,g⟩
  apply (ACONV_db _ _ ⟨esubst_welltyped sig axs σ _ _ ⟨h,q,g⟩,INST_WELLTYPED _ _ z⟩).mpr
  rw [db_esubst_thm sig σ _ avds1 ⟨g,q⟩,INST_dbINST _ _ w,INST_dbINST _ _ z,
    db_esubst_thm sig σ _ avds2 ⟨g,p⟩]
  exact db_esubst_dbINST_comm sig σ _ _ ⟨k,g,term_ok_db_vtys_ok sig _ p,term_ok_db_dbconsts_ok sig _ p⟩

/- HOL4: ∀tm avds. term_ok sig tm ∧ esubsts_ok sig σ ⇒
            esubst_ty σ avds tm has_type ty_esubst σ (typeof tm) -/
theorem esubst_ty_has_type (sig : SIG) (σ : ESub) :
    ∀ tm avds, term_ok sig tm ∧ esubsts_ok sig σ →
                has_type (esubst_ty σ avds tm) (ty_esubst σ (typeof tm)) := by
  rintro t a ⟨p,h⟩
  apply (typeof_has_type _ _ (esubst_ty_welltyped sig σ t a ⟨p,h⟩)).mpr
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig a σ t ⟨h,p⟩
  simp only [esubst_ty,e]
  exact esubst_ty0_type sig [] σ a t ⟨h,by simp [MEM],p⟩ v e

/- HOL4: Abbrev(y = NVARIANT n avds tm) ∧
  (∀n. MEM n tgt ⇒ MEM n avds) ⇒
  ¬MEM y tgt -/
theorem NVARIANT_SUBLIST_AVDS (y n : mlstring) (avds : List mlstring) (tm : term)
    (tgt : List mlstring) :
    Abbrev (y = NVARIANT n avds tm) ∧
      (∀ n, MEM n tgt → MEM n avds) →
      ¬ MEM y tgt := by
  rintro ⟨e,h⟩ m
  change y = _ at e
  subst y
  exact NVARIANT_AVDS_THM tm n avds (h _ m)

/- HOL4: term_image f [x] = [f x] -/
theorem term_image_sing (f : term → term) (x : term) :
    term_image f [x] = [f x] := by
  simp [term_image,term_union]; grind

/- HOL4: esubst σ avds (Var x ty) = Var x (ty_esubst σ ty) -/
theorem esubst_var (σ : ESub) (avds : List mlstring) (x : mlstring) (ty : type) :
    esubst σ avds (Var x ty) = Var x (ty_esubst σ ty) := by
  rw [esubst,esubst_ty_var,esubst_tm]

/- HOL4: VFREE_IN (Var x ty) tm ⇒ VFREE_IN (Var x ty) (esubst_tm σ tm) -/
theorem VFREE_IN_esubst_tm (x : mlstring) (ty : type) (tm : term) (σ : ESub) :
    VFREE_IN (Var x ty) tm → VFREE_IN (Var x ty) (esubst_tm σ tm) := by
  induction tm <;> simp [VFREE_IN,esubst_tm] <;> grind

/- HOL4: esubsts_ok sig σ ∧
  theory_ok (sig, axs) ∧
  term_ok sig tm ∧
  VFREE_IN (Var x ty) tm ⇒
  VFREE_IN (Var x (ty_esubst σ ty)) (esubst σ [] tm) -/
theorem VFREE_IN_esubst (sig : SIG) (σ : ESub) (axs : set term) (tm : term) (x : mlstring)
    (ty : type) :
    esubsts_ok sig σ ∧
      theory_ok (sig, axs) ∧
      term_ok sig tm ∧
      VFREE_IN (Var x ty) tm →
      VFREE_IN (Var x (ty_esubst σ ty)) (esubst σ [] tm) := by
  rintro ⟨g,_,p,m⟩
  apply VFREE_IN_esubst_tm
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig [] σ tm ⟨g,p⟩
  simp only [esubst_ty,e]
  exact (esubst_ty0_all_free sig [] σ [] tm v ⟨p,g,by simp [MEM],e⟩ _ _).mpr ⟨_,m,rfl⟩

/- HOL4: term_ok sig tm ∧
  ¬VFREE_IN (Var x ty) tm ⇒
  VSUBST [(y, Var x ty)] tm = tm -/
theorem VSUBST_NOT_FREE_VAR (sig : SIG) (tm : term) (x : mlstring) (ty : type) (y : term) :
    term_ok sig tm ∧
      ¬ VFREE_IN (Var x ty) tm →
      VSUBST [(y, Var x ty)] tm = tm := by
  rintro ⟨p,h⟩
  apply VSUBST_NOT_FREE sig
  refine ⟨p,?_⟩
  intro v k m
  simp [MEM] at m
  exact ⟨_,_,m.2,fun q => h (FVs_VFREER_in _ _ _ q)⟩

/- HOL4: EVERY ($¬ ∘ VFREE_IN (Var x (ty_esubst σ ty))) hσ ∧
  EVERY (term_ok sig) hσ ⇒
  term_image
  (VSUBST [(Var y (ty_esubst σ ty),Var x (ty_esubst σ ty))]) hσ = hσ -/
theorem term_image_VSUBST_VFREE {α : Type} (x : mlstring)
    (σ : fmap mlstring (List mlstring × type) × α) (ty : type) (hσ : List term) (sig : SIG)
    (y : mlstring) :
    EVERY (Not ∘ VFREE_IN (Var x (ty_esubst σ ty))) hσ ∧ EVERY (term_ok sig) hσ →
      term_image (VSUBST [(Var y (ty_esubst σ ty), Var x (ty_esubst σ ty))]) hσ = hσ := by
  induction hσ with
  | nil => intro; rfl
  | cons t l ih =>
    simp only [Aux.PartA.everyMem,List.forall_mem_cons,Function.comp_apply]
    rintro ⟨⟨h,g⟩,p,q⟩
    rw [term_image,VSUBST_NOT_FREE_VAR sig _ _ _ _ ⟨p,h⟩,ih ⟨Aux.PartA.everyMem.mpr g,Aux.PartA.everyMem.mpr q⟩]
    simp

/- HOL4: LENGTH (term_union [f h] t) = LENGTH t ∨
  LENGTH (term_union [f h] t) = LENGTH t + 1 -/
theorem LENGTH_term_union_sing_aux {α : Type} (f : α → term) (h : α) (t : List term) :
    LENGTH (term_union [f h] t) = LENGTH t ∨
      LENGTH (term_union [f h] t) = LENGTH t + 1 := by
  induction t with
  | nil => simp [term_union,LENGTH]
  | cons a l ih =>
    rw [term_union]
    simp only [term_union_left_nil,LENGTH,List.length_cons] at *
    split
    · simp
    · split <;> simp <;> omega

/- HOL4: ∀ts. LENGTH (term_image f ts) ≤ LENGTH ts -/
theorem term_image_LENGTH (f : term → term) :
    ∀ ts, LENGTH (term_image f ts) ≤ LENGTH ts := by
  intro l
  induction l with
  | nil => simp [term_image,LENGTH]
  | cons a l ih =>
    rw [term_image]
    split
    · exact Nat.le_refl _
    · have := LENGTH_term_union_sing_aux f a (term_image f l)
      simp only [LENGTH,List.length_cons] at *
      omega

/- HOL4: ∀xs v n.
    xs = [tm1] ∧ v = Var n typ ∧
    (∀x ty. VFREE_IN (Var x ty) tm1 ⇔ VFREE_IN (Var x ty) tm2) ⇒
    variant xs v = variant [tm2] (Var n typ) -/
theorem VARIANT_EQ_aux (tm1 : term) (typ : type) (tm2 : term) :
    ∀ xs v n,
        xs = [tm1] ∧ v = Var n typ ∧
        (∀ x ty, VFREE_IN (Var x ty) tm1 ↔ VFREE_IN (Var x ty) tm2) →
        variant xs v = variant [tm2] (Var n typ) := by
  rintro _ _ n ⟨rfl,rfl,h⟩
  have aux : ∀ v, variant [tm1] v = variant [tm2] v := by
    intro v
    induction v using variant.induct [tm1] with
    | case1 x u p ih =>
      rw [variant,variant]
      simp [Aux.PartA.existsMem, ← vfree_in_thm] at p
      simp [Aux.PartA.existsMem, ← vfree_in_thm,p,(h _ _).mp p,ih]
    | case5 v p =>
      cases v <;> rw [variant,variant] <;> simp_all [Aux.PartA.existsMem, ← vfree_in_thm,h] <;> split <;> rfl
    | _ => rw [variant,variant]; simp
  exact aux _

/- HOL4: ∀tm1 tm2.
    (∀x ty. VFREE_IN (Var x ty) tm1 ⇔ VFREE_IN (Var x ty) tm2) ⇒
    VARIANT tm1 n typ = VARIANT tm2 n typ -/
theorem VARIANT_EQ (n : string) (typ : type) :
    ∀ tm1 tm2,
        (∀ x ty, VFREE_IN (Var x ty) tm1 ↔ VFREE_IN (Var x ty) tm2) →
        VARIANT tm1 n typ = VARIANT tm2 n typ := by
  intro a b h
  unfold VARIANT VARIANT_PRIMES
  have e : (fun i => ¬ VFREE_IN (Var (implode (STRCAT n (GENLIST (K (chr '\'')) i))) typ) a) =
      (fun i => ¬ VFREE_IN (Var (implode (STRCAT n (GENLIST (K (chr '\'')) i))) typ) b) :=
    funext fun i => propext (not_congr (h _ _))
  rw [e]

/- HOL4: (∀v k. MEM (v,k) ilist ⇒ ∃n m ty. v = Var n ty ∧ k = Var m ty) ⇒
  ∃m typ. REV_ASSOCD (Var x ty) ilist (Var x ty) = Var m typ -/
theorem ilist_ok_REV_ASSOCD_var (ilist : List (term × term)) (x : mlstring) (ty : type) :
    (∀ v k, MEM (v, k) ilist → ∃ n m ty, v = Var n ty ∧ k = Var m ty) →
      ∃ m typ, REV_ASSOCD (Var x ty) ilist (Var x ty) = Var m typ := by
  intro h
  rcases REV_ASSOCD_MEM ilist (Var x ty) (Var x ty) with m|e
  · obtain ⟨n,_,t,p,_⟩ := h _ _ m
    exact ⟨_,_,p⟩
  · exact ⟨_,_,e⟩

/- HOL4: term_ok sig (Abs (Var x ty) t) ∧
  theory_ok (sig,axs) ∧
  esubsts_ok sig σ ⇒
  ∃y body.
    esubst σ avds (Abs (Var x ty) t) =
    Abs (Var y (ty_esubst σ ty)) body ∧
    ACONV body (esubst σ avds (VSUBST [(Var y ty, Var x ty)] t)) ∧
    (x = y ∨ ¬MEM y avds) ∧
    term_ok (esubst_sig σ sig) body -/
theorem simple_esubst_Abs (sig : SIG) (x : mlstring) (ty : type) (t : term) (axs : set term)
    (σ : ESub) (avds : List mlstring) :
    term_ok sig (Abs (Var x ty) t) ∧
      theory_ok (sig, axs) ∧
      esubsts_ok sig σ →
      ∃ y body,
        esubst σ avds (Abs (Var x ty) t) =
        Abs (Var y (ty_esubst σ ty)) body ∧
        ACONV body (esubst σ avds (VSUBST [(Var y ty, Var x ty)] t)) ∧
        (x = y ∨ ¬ MEM y avds) ∧
        term_ok (esubst_sig σ sig) body := by
  rintro ⟨p,h,g⟩
  obtain ⟨_,_,e,k,q⟩ := (term_ok_abs ..).mp p
  cases e
  obtain ⟨b,eb⟩ := esubst_ty0_always_returns sig avds σ _ ⟨g,p⟩
  have main : ∀ y r s, (x = y ∨ ¬ MEM y avds) →
      r = VSUBST [(Var y ty,Var x ty)] t →
      b = Abs (Var y (ty_esubst σ ty)) s →
      esubst_ty0 [(Var y ty,Var y (ty_esubst σ ty))] σ avds r = .return s →
      ∃ body, esubst σ avds (Abs (Var x ty) t) = Abs (Var y (ty_esubst σ ty)) body ∧
        ACONV body (esubst σ avds (VSUBST [(Var y ty,Var x ty)] t)) ∧
        (x = y ∨ ¬ MEM y avds) ∧ term_ok (esubst_sig σ sig) body := by
    rintro y r s d rfl be er
    have pr := term_ok_vsubst_variant sig t y x ty ⟨q,k⟩
    have ps := esubst_ty0_term_ok sig _ _ _ _ _ ⟨er,pr,g,by simp [MEM]; grind⟩
    have eq : esubst σ avds (Abs (Var x ty) t) = Abs (Var y (ty_esubst σ ty)) (esubst_tm σ s) := by
      simp [esubst,esubst_ty,eb,be,esubst_tm]
    have ok := esubst_term_ok sig axs _ σ avds ⟨h,p,g⟩
    rw [eq,term_ok] at ok
    obtain ⟨_,_,j,_,ok⟩ := ok
    refine ⟨_,eq,?_,d,ok⟩
    obtain ⟨v,ev⟩ := esubst_ty0_always_returns sig avds σ _ ⟨g,pr⟩
    have pv := esubst_ty0_term_ok sig _ _ _ _ _ ⟨ev,pr,g,by simp [MEM]⟩
    simp only [esubst,esubst_ty,ev]
    exact esubst_tm_ACONV sig σ _ _ () ⟨g,ps,pv,esubst_ty0_env_aconv sig σ sig axs avds _ _ _ _ _
      ⟨g,pr,h,by simp [MEM],by simp [MEM],term_ok_welltyped _ _ ps,term_ok_welltyped _ _ pv,er,ev⟩⟩
  rw [esubst_ty0] at eb
  simp only [dest_var] at eb
  cases e : esubst_ty0 [(Var x ty,Var x (ty_esubst σ ty))] σ avds t with
  | «return» s =>
    simp [e,errorMonad.bind,littleTheoriesSyntax.try] at eb
    exact ⟨x,main x t s (.inl rfl) (VSUBST_ID sig t _ ⟨q,by simp [MEM]⟩).symm eb.symm e⟩
  | error bad =>
    simp only [e,errorMonad.bind,littleTheoriesSyntax.try] at eb
    split at eb
    · contradiction
    obtain ⟨v,j⟩ := esubst_ty0_always_returns sig avds σ t ⟨g,q⟩
    let y := NVARIANT x avds v
    let r := VSUBST [(Var y ty,Var x ty)] t
    simp only [j,errorMonad.bind] at eb
    change errorMonad.bind (esubst_ty0 [(Var y ty,Var y (ty_esubst σ ty))] σ avds r) _ = _ at eb
    cases m : esubst_ty0 [(Var y ty,Var y (ty_esubst σ ty))] σ avds r <;> simp [m,errorMonad.bind] at eb
    exact ⟨y,main y r _ (.inr (NVARIANT_AVDS_THM v x avds)) rfl eb.symm m⟩

/- HOL4: esubsts_ok sig σ ∧ term_ok sig tm ∧ theory_ok (sig, axs) ⇒
  ACONV (esubst σ avds1 tm) (esubst σ avds2 tm) -/
theorem ACONV_esubst_env (sig : SIG) (σ : ESub) (tm : term) (axs : set term)
    (avds1 avds2 : List mlstring) :
    esubsts_ok sig σ ∧ term_ok sig tm ∧ theory_ok (sig, axs) →
      ACONV (esubst σ avds1 tm) (esubst σ avds2 tm) := by
  rintro ⟨g,p,h⟩
  exact esubst_ACONV sig axs σ avds1 avds2 tm tm ⟨h,g,p,p,ACONV_REFL _⟩

/- HOL4: ∀thy h n c c'.
    (thy,h) |- c ∧ welltyped c' ∧ ACONV c c' ⇒ (thy,h) |- c' -/
theorem proves_ACONV_concl {α : Type} [Nonempty α] :
    ∀ thy h (n : α) c c',
        proves (thy, h) c ∧ welltyped c' ∧ ACONV c c' → proves (thy, h) c' := by
  rintro thy h _ c d ⟨p,w,e⟩
  exact proves_concl_ACONV _ _ _ ⟨p,e,w⟩

/- HOL4: ∀tm.
    term_ok sig tm ∧ welltyped tm ∧ esubsts_ok sig σ ∧ theory_ok (sig, axs) ⇒
    ACONV (esubst σ avds1 tm) (esubst σ avds2 tm) -/
theorem ACONV_esubst_avds (sig : SIG) (σ : ESub) (axs : set term) (avds1 avds2 : List mlstring) :
    ∀ tm,
        term_ok sig tm ∧ welltyped tm ∧ esubsts_ok sig σ ∧ theory_ok (sig, axs) →
        ACONV (esubst σ avds1 tm) (esubst σ avds2 tm) := by
  rintro t ⟨p,_,g,h⟩
  exact ACONV_esubst_env sig σ t axs avds1 avds2 ⟨g,p,h⟩

/- HOL4: ∀tm. theory_ok (sig,axs) ∧ term_ok sig tm ∧ esubsts_ok sig σ ⇒
       typeof (esubst σ avds1 tm) = typeof (esubst σ avds2 tm) -/
theorem esubst_avds_type (sig : SIG) (axs : set term) (σ : ESub) (avds1 avds2 : List mlstring) :
    ∀ tm, theory_ok (sig, axs) ∧ term_ok sig tm ∧ esubsts_ok sig σ →
           typeof (esubst σ avds1 tm) = typeof (esubst σ avds2 tm) := by
  rintro t ⟨h,p,g⟩
  exact ACONV_TYPE _ _ (ACONV_esubst_env sig σ t axs avds1 avds2 ⟨g,p,h⟩)
    ⟨esubst_welltyped sig axs σ t _ ⟨h,p,g⟩,esubst_welltyped sig axs σ t _ ⟨h,p,g⟩⟩

/- HOL4: term_ok sig c ∧
  c has_type Bool ∧
  theory_ok (sig, axs) ∧
  esubsts_ok sig σ ∧
  (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ⇒
  esubst σ avds (VSUBST ilist c) has_type Bool -/
theorem esubst_VSUBST_has_type (sig : SIG) (c : term) (axs : set term) (σ : ESub)
    (ilist : List (term × term)) (avds : List mlstring) :
    term_ok sig c ∧
      has_type c holSyntax.Bool ∧
      theory_ok (sig, axs) ∧
      esubsts_ok sig σ ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
      has_type (esubst σ avds (VSUBST ilist c)) holSyntax.Bool := by
  rintro ⟨p,k,h,g,f⟩
  apply esubst_has_type_bool sig σ axs avds
  refine ⟨vsubst_has_type _ _ _ ⟨k,?_⟩,g,h,term_ok_VSUBST _ _ _ ⟨p,f⟩⟩
  intro a b m
  obtain ⟨x,u,e,q,_⟩ := f a b m
  exact ⟨_,_,e,q⟩

/- HOL4: term_ok sig c ∧
  theory_ok (sig, axs) ∧
  esubsts_ok sig σ ∧
  (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ⇒
  term_ok (esubst_sig σ sig) (esubst σ avds (VSUBST ilist c)) -/
theorem esubst_VSUBST_term_ok (sig : SIG) (c : term) (axs : set term) (σ : ESub)
    (ilist : List (term × term)) (avds : List mlstring) :
    term_ok sig c ∧
      theory_ok (sig, axs) ∧
      esubsts_ok sig σ ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
      term_ok (esubst_sig σ sig) (esubst σ avds (VSUBST ilist c)) := by
  rintro ⟨p,h,g,f⟩
  exact esubst_term_ok sig axs _ σ avds ⟨h,term_ok_VSUBST _ _ _ ⟨p,f⟩,g⟩

/- HOL4: term_ok sig c ∧ theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
  (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ⇒
  welltyped (esubst σ avds (VSUBST ilist c)) -/
theorem esubst_VSUBST_welltyped (sig : SIG) (c : term) (axs : set term) (σ : ESub)
    (ilist : List (term × term)) (avds : List mlstring) :
    term_ok sig c ∧ theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
      welltyped (esubst σ avds (VSUBST ilist c)) := by
  exact fun h => term_ok_welltyped _ _ (esubst_VSUBST_term_ok sig c axs σ ilist avds h)

/- HOL4: term_ok sig tm ∧ esubsts_ok sig σ ∧ theory_ok (sig, axs) ⇒
  typeof (esubst σ avds tm) = ty_esubst σ (typeof tm) -/
theorem typeof_esubst (sig : SIG) (tm : term) (σ : ESub) (axs : set term) (avds : List mlstring) :
    term_ok sig tm ∧ esubsts_ok sig σ ∧ theory_ok (sig, axs) →
      typeof (esubst σ avds tm) = ty_esubst σ (typeof tm) := by
  rintro ⟨p,g,h⟩
  exact has_type_typeof _ _ (esubst_has_type1 sig axs σ tm _ avds ⟨h,g,p,(WELLTYPED _).mp (term_ok_welltyped _ _ p)⟩)

/- HOL4: theory_ok (sig,axs) ∧ esubsts_ok sig σ ∧
  (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ⇒
  theory_ok (esubst_sig σ sig,IMAGE (esubst σ [] ∘ VSUBST ilist) axs) -/
theorem theory_ok_esubst_VSUBST (sig : SIG) (axs : set term) (σ : ESub)
    (ilist : List (term × term)) :
    theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
      (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
      theory_ok (esubst_sig σ sig, IMAGE (esubst σ [] ∘ VSUBST ilist) axs) := by
  rintro ⟨h,g,f⟩
  have a := theory_ok_esubst_axs sig axs σ [] ⟨h,g⟩
  refine ⟨a.1,?_,a.2.2⟩
  rintro _ ⟨t,rfl,m⟩
  obtain ⟨p,k⟩ := h.2.1 t m
  exact ⟨esubst_VSUBST_term_ok sig t axs σ ilist [] ⟨p,h,g,f⟩,esubst_VSUBST_has_type sig t axs σ ilist [] ⟨p,k,h,g,f⟩⟩

/- HOL4: (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ∧
  ACONV tm1 tm2 ∧ term_ok sig tm1 ∧ term_ok sig tm2 ∧
  theory_ok (sig,axs) ∧ esubsts_ok sig σ ⇒
  ACONV (esubst σ avds1 (VSUBST ilist tm1)) (esubst σ avds2 (VSUBST ilist tm2)) -/
theorem esubst_VSUBST_ACONV (ilist : List (term × term)) (sig : SIG) (tm1 tm2 : term)
    (axs : set term) (σ : ESub) (avds1 avds2 : List mlstring) :
    (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') ∧
      ACONV tm1 tm2 ∧ term_ok sig tm1 ∧ term_ok sig tm2 ∧
      theory_ok (sig, axs) ∧ esubsts_ok sig σ →
      ACONV (esubst σ avds1 (VSUBST ilist tm1)) (esubst σ avds2 (VSUBST ilist tm2)) := by
  rintro ⟨f,e,p,q,h,g⟩
  apply esubst_ACONV sig axs
  refine ⟨h,g,term_ok_VSUBST _ _ _ ⟨p,f⟩,term_ok_VSUBST _ _ _ ⟨q,f⟩,ACONV_VSUBST _ _ _ ⟨term_ok_welltyped _ _ p,term_ok_welltyped _ _ q,?_,e⟩⟩
  intro a b m
  obtain ⟨x,u,r,k,_⟩ := f a b m
  exact ⟨_,_,r,k⟩

/- HOL4: (term_image f [] = []) ∧
  term_image f (h::t) =
  if f h = h ∧ term_image f t = t then h::t
  else term_union [f h] (term_image f t) -/
theorem term_image_thm (f : term → term) (h : term) (t : List term) :
    (term_image f [] = []) ∧
      term_image f (h :: t) =
      if f h = h ∧ term_image f t = t then h :: t
      else term_union [f h] (term_image f t) := by
  constructor <;> rw [term_image]

/- HOL4: ∀tm avds.
    esubsts_ok sig σ ∧ term_ok sig tm ⇒
    db (esubst_ty σ avds tm) = db_esubst_ty σ (db tm) -/
theorem db_esubst_ty_thm1 (sig : SIG) (σ : ESub) :
    ∀ tm avds,
        esubsts_ok sig σ ∧ term_ok sig tm →
        db (esubst_ty σ avds tm) = db_esubst_ty σ (db tm) := by
  rintro t a ⟨g,p⟩
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig a σ t ⟨g,p⟩
  simp only [esubst_ty,e]
  exact db_esubst_ty_thm sig σ t [] v a ⟨g,p,term_ok_welltyped _ _ p,by simp [MEM],e⟩

/- HOL4: ∀tm. theory_ok (sig,axs) ∧ term_ok sig tm ∧ tm has_type ty ⇒
       type_ok (tysof sig) ty -/
theorem term_ok_has_type_type_ok (sig : SIG) (axs : set term) (ty : type) :
    ∀ tm, theory_ok (sig, axs) ∧ term_ok sig tm ∧ has_type tm ty →
           type_ok (tysof sig) ty := by
  rintro t ⟨h,p,k⟩
  rw [← has_type_typeof _ _ k]
  exact term_ok_type_ok sig t ⟨h.2.2,p⟩

/- HOL4: ∀tm.
    theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧ term_ok sig tm ∧
    no_var_collapse σ tm ∧
    (∀s' s. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧
                                      term_ok sig s' ∧ VFREE_IN s tm) ⇒
    ACONV (VSUBST (MAP (λ(s',s). (esubst σ [] s', esubst_ty σ [] s)) ilist) (esubst σ avds tm))
          (esubst σ avds' (VSUBST ilist tm)) -/
theorem esubst_VSUBST_comm (sig : SIG) (axs : set term) (σ : ESub) (ilist : List (term × term))
    (avds avds' : List mlstring) :
    ∀ tm,
        theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧ term_ok sig tm ∧
        no_var_collapse σ tm ∧
        (∀ s' s, MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧
                                          term_ok sig s' ∧ VFREE_IN s tm) →
        ACONV (VSUBST (MAP (fun (s', s) => (esubst σ [] s', esubst_ty σ [] s)) ilist) (esubst σ avds tm))
              (esubst σ avds' (VSUBST ilist tm)) := by
  rintro t ⟨h,g,p,c,f⟩
  let D := fun a : term × term => (db a.1,db a.2)
  let E := fun a : term × term => (esubst σ [] a.1,esubst_ty σ [] a.2)
  have w := term_ok_welltyped _ _ p
  have ok := term_ok_VSUBST sig t ilist ⟨p,by
    intro k v m
    obtain ⟨x,u,e,b,r,_⟩ := f v k m
    exact ⟨x,u,e,b,r⟩⟩
  have z := esubst_welltyped sig axs σ t avds ⟨h,p,g⟩
  have q : vsubst_tys_ok (MAP E ilist) := by
    intro k v m
    obtain ⟨⟨b,a⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨x,u,rfl,d,r,_⟩ := f _ _ n
    cases e
    exact ⟨_,_,esubst_ty_var ..,esubst_has_type1 sig axs σ b u [] ⟨h,g,r,d⟩⟩
  have dd : ∀ v k, MEM (v,k) (MAP D ilist) → ∃ x u, k = dbVar x u ∧ dbVFREE_IN k (db t) ∧ vtys_ok sig v := by
    intro v k m
    obtain ⟨⟨b,a⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨x,u,rfl,_,r,d⟩ := f _ _ n
    cases e
    exact ⟨x,u,rfl,(dbVFREE_IN_VFREE_IN _ _ w).mpr d,term_ok_db_vtys_ok sig b r⟩
  have nc := no_dbvar_collapse_no_combined_collapse σ (db t) (MAP D ilist)
    ⟨no_var_collapse_no_dbvar_collapse t σ ⟨w,c⟩,by
      intro v k m
      obtain ⟨x,u,e,d,_⟩ := dd _ _ m
      exact ⟨_,_,e,d⟩⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨z,q⟩,esubst_welltyped sig axs σ _ avds' ⟨h,ok,g⟩⟩).mpr
  rw [VSUBST_dbVSUBST _ _ ⟨z,by
    intro k v m
    obtain ⟨_,_,e,d⟩ := q _ _ m
    exact ⟨⟨_,d⟩,_,_,e⟩⟩,db_esubst_thm sig σ _ _ ⟨g,p⟩,db_esubst_thm sig σ _ _ ⟨g,ok⟩,
    VSUBST_dbVSUBST _ _ ⟨w,by
      intro k v m
      obtain ⟨_,_,e,d,_⟩ := f _ _ m
      exact ⟨⟨_,d⟩,_,_,e⟩⟩,db_esubst_dbVSUBST_comm sig σ _ (MAP D ilist) ⟨g,nc,by
        intro v k m
        obtain ⟨_,_,e,_,d⟩ := dd _ _ m
        exact ⟨_,_,e,d⟩⟩]
  congr 1
  simp only [MAP,List.map_map]
  apply List.map_congr_left
  rintro ⟨v,k⟩ m
  obtain ⟨x,u,rfl,d,r,_⟩ := f _ _ m
  simp only [Function.comp_apply,D,E,esubst_ty_var,db_esubst_thm sig σ v [] ⟨g,r⟩,db,db_esubst_ty]

/- HOL4: ∀tm ilist.
    term_ok sig tm ⇒
    VSUBST ilist tm = VSUBST (FILTER (λ(s',s). VFREE_IN s tm) ilist) tm -/
theorem VSUBST_FILTER_VFREE (sig : SIG) :
    ∀ tm ilist,
        term_ok sig tm →
        VSUBST ilist tm = VSUBST (FILTER (fun (s', s) => VFREE_IN s tm) ilist) tm := by
  intro t
  have aux : ∀ b l (P : term × term → Prop),
      (∀ a, VFREE_IN a.2 b → P a) → VSUBST l b = VSUBST (FILTER P l) b := by
    intro b
    induction b with
    | Var x u =>
      intro l P h
      rw [VSUBST,VSUBST]
      induction l with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨v,k⟩ := a
        by_cases e : k = Var x u
        · subst k; simp [FILTER,h (v,Var x u) rfl,REV_ASSOCD]
        · rw [FILTER]; split <;> simp [REV_ASSOCD,e,ih]
    | Const => intros; rfl
    | Comb a b ia ib =>
      intro l P h
      rw [VSUBST,VSUBST,ia l P (fun z m => h z (.inl m)),ib l P (fun z m => h z (.inr m))]
    | Abs v b _ ih =>
      intro l P h
      let R := fun a : term × term => ¬ a.2 = v
      let Q := fun a : term × term => a.2 = v ∨ P a
      let r := FILTER R l
      have keep : ∀ a, VFREE_IN a.2 b → Q a := fun a m =>
        or_iff_not_imp_left.mpr fun ne => h a ⟨Ne.symm ne,m⟩
      have eq : FILTER R (FILTER P l) = FILTER Q r := by
        unfold r
        induction l with
        | nil => rfl
        | cons a l i =>
          by_cases e : a.2 = v <;> by_cases d : P a <;> simp [FILTER,R,Q,d,e] at i ⊢ <;> exact i
      let C := fun a : term × term => VFREE_IN v a.1 ∧ VFREE_IN a.2 b
      have ex : EXISTS C r ↔ EXISTS C (FILTER Q r) := by
        rw [Aux.PartA.existsMem,Aux.PartA.existsMem]
        exact ⟨fun ⟨a,m,p⟩ => ⟨a,(Aux.PartA.filterMem ..).mpr ⟨m,keep a p.2⟩,p⟩,
          fun ⟨a,m,p⟩ => ⟨a,((Aux.PartA.filterMem ..).mp m).1,p⟩⟩
      have cons : ∀ z, VSUBST ((z,v)::r) b = VSUBST ((z,v)::FILTER Q r) b := by
        intro z
        simpa only [FILTER,if_pos (show Q (z,v) from .inl rfl)] using ih ((z,v)::r) Q keep
      rw [VSUBST,VSUBST]
      dsimp only
      rw [eq,ex,ih r Q keep,cons]
  exact fun l _ => aux t l _ (fun _ h => h)

/- HOL4: ∀l1 l2 k d.
    REV_ASSOCD k (l1 ++ l2) d = REV_ASSOCD k l1 (REV_ASSOCD k l2 d) -/
theorem REV_ASSOCD_APPEND {α β : Type} :
    ∀ (l1 l2 : List (α × β)) k d,
        REV_ASSOCD k (l1 ++ l2) d = REV_ASSOCD k l1 (REV_ASSOCD k l2 d) := by
  intro a b k d
  induction a <;> simp [REV_ASSOCD, *]

/- HOL4: ∀t l1 l2.
    dbVSUBST l2 (dbVSUBST l1 t) =
    dbVSUBST (MAP (λ(v,k). (dbVSUBST l2 v, k)) l1 ++
               FILTER (λ(v,k). ¬MEM k (MAP SND l1)) l2) t -/
theorem dbVSUBST_comp :
    ∀ t l1 l2,
        dbVSUBST l2 (dbVSUBST l1 t) =
        dbVSUBST (MAP (fun (v, k) => (dbVSUBST l2 v, k)) l1 ++
                   FILTER (fun (v, k) => ¬ MEM k (MAP Prod.snd l1)) l2) t := by
  intro t l r
  induction t with
  | dbVar x u =>
    let k := dbVar x u
    rw [dbVSUBST,dbVSUBST,REV_ASSOCD_APPEND]
    by_cases h : MEM k (MAP Prod.snd l)
    · have p := REV_ASSOCD_MEM_IMP l k k h
      change MEM (REV_ASSOCD k l k,k) l at p
      clear h
      have e : ∀ d, REV_ASSOCD k (MAP (fun (v,a) => (dbVSUBST r v,a)) l) d = dbVSUBST r (REV_ASSOCD k l k) := by
        intro d
        induction l with
        | nil => cases p
        | cons a l ih =>
          rcases a with ⟨v,b⟩
          by_cases z : b = k
          · simp [MAP,REV_ASSOCD,z]
          · simp [MAP,REV_ASSOCD,MEM,z,Ne.symm z] at p ⊢; exact ih p
      exact (e _).symm
    · have n : ¬ ∃ v, MEM (v,k) l := by
        rintro ⟨v,m⟩
        exact h (List.mem_map.mpr ⟨_,m,rfl⟩)
      change dbVSUBST r (REV_ASSOCD k l k) = REV_ASSOCD k _ _
      rw [REV_ASSOCD_MAP,if_neg n,REV_ASSOCD_EQ_DEFAULT_i k l k (fun v => .inl (fun m => n ⟨v,m⟩))]
      change REV_ASSOCD k r k = REV_ASSOCD k (FILTER _ r) k
      induction r with
      | nil => rfl
      | cons p r ih =>
        rcases p with ⟨v,a⟩
        by_cases e : a = k
        · simp [e,FILTER,h,REV_ASSOCD]
        · simp [FILTER,REV_ASSOCD,e]; split <;> simp [REV_ASSOCD,e,ih]
  | _ => simp [dbVSUBST, *]

/- HOL4: ∀tm.
    term_ok sig tm ∧
    (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ∧
    (∀s s'. MEM (s',s) ilist' ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok sig s') ⇒
    ACONV (VSUBST (MAP (λ(s',s). (VSUBST ilist' s', s)) ilist ++
                   FILTER (λ(s',s). ¬MEM s (MAP SND ilist)) ilist') tm)
          (VSUBST ilist' (VSUBST ilist tm)) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

def valid (s : SIG) (l : List (term × term)) :=
  ∀ k v, MEM (v,k) l → ∃ x u, k = Var x u ∧ has_type v u ∧ term_ok s v

theorem typed {s l} (h : valid s l) : vsubst_tys_ok l := by
  intro k v m
  obtain ⟨_,_,e,d,_⟩ := h _ _ m
  exact ⟨_,_,e,d⟩

def D (p : term × term) := (db p.1,db p.2)

theorem dbSub {t l} (w : welltyped t) (h : vsubst_tys_ok l) :
    db (VSUBST l t) = dbVSUBST (MAP D l) (db t) := by
  apply VSUBST_dbVSUBST
  refine ⟨w,?_⟩
  intro k v m
  obtain ⟨_,_,e,d⟩ := h _ _ m
  exact ⟨⟨_,d⟩,_,_,e⟩

def compose (l r : List (term × term)) :=
  MAP (fun (v,k) => (VSUBST r v,k)) l ++ FILTER (fun (_,k) => ¬ MEM k (MAP Prod.snd l)) r

theorem validCompose {s l r} (h : valid s l) (g : valid s r) : valid s (compose l r) := by
  intro k v m
  rcases List.mem_append.mp m with a|b
  · obtain ⟨⟨w,j⟩,n,e⟩ := List.mem_map.mp a
    obtain ⟨x,u,rfl,p,q⟩ := h _ _ n
    cases e
    exact ⟨x,u,rfl,vsubst_has_type _ _ _ ⟨p,typed g⟩,term_ok_VSUBST _ _ _ ⟨q,g⟩⟩
  · exact g _ _ ((Aux.PartA.filterMem ..).mp b).1

theorem instVar (x : mlstring) (u : type) (i : List (type × type)) :
    INST i (Var x u) = Var x (TYPE_SUBST i u) := by
  simp [INST,INST_CORE,REV_ASSOCD,RESULT]

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem VSUBST_VSUBST_ACONV (sig : SIG) (ilist ilist' : List (term × term)) :
    ∀ tm,
        term_ok sig tm ∧
        (∀ s s', MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') ∧
        (∀ s s', MEM (s', s) ilist' → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok sig s') →
        ACONV (VSUBST (MAP (fun (s', s) => (VSUBST ilist' s', s)) ilist ++
                       FILTER (fun (s', s) => ¬ MEM s (MAP Prod.snd ilist)) ilist') tm)
              (VSUBST ilist' (VSUBST ilist tm)) := by
  rintro t ⟨p,f,g⟩
  have w := term_ok_welltyped _ _ p
  have a := Aux.M24PartA.typed (s := sig) (l := ilist) f
  have b := Aux.M24PartA.typed (s := sig) (l := ilist') g
  have c := Aux.M24PartA.typed (Aux.M24PartA.validCompose (s := sig) (l := ilist) (r := ilist') f g)
  have z := VSUBST_WELLTYPED t () ilist ⟨w,a⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨w,c⟩,VSUBST_WELLTYPED _ () _ ⟨z,b⟩⟩).mpr
  rw [Aux.M24PartA.dbSub w c,Aux.M24PartA.dbSub z b,Aux.M24PartA.dbSub w a,dbVSUBST_comp]
  congr 1
  unfold Aux.M24PartA.compose
  simp only [MAP,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨v,k⟩ m
    obtain ⟨_,_,_,d,_⟩ := f _ _ m
    exact congrArg (fun u => (u,db k)) (Aux.M24PartA.dbSub ⟨_,d⟩ b)
  · have key : ∀ x u, MEM (dbVar x u) (List.map (Prod.snd ∘ Aux.M24PartA.D) ilist) ↔
        MEM (Var x u) (List.map Prod.snd ilist) := by
      intro x u
      constructor
      · intro m
        obtain ⟨⟨v,k⟩,n,e⟩ := List.mem_map.mp m
        obtain ⟨y,t,rfl,_⟩ := f _ _ n
        simp [Aux.M24PartA.D,db] at e
        exact List.mem_map.mpr ⟨_,n,by simp [e]⟩
      · intro m
        obtain ⟨⟨v,k⟩,n,e⟩ := List.mem_map.mp m
        cases e; exact List.mem_map.mpr ⟨_,n,rfl⟩
    clear b c
    induction ilist' with
    | nil => rfl
    | cons v l ih =>
      obtain ⟨w,k⟩ := v
      obtain ⟨x,u,rfl,_⟩ := g k w (.head _)
      have e := ih (fun j v m => g _ _ (.tail _ m))
      by_cases m : MEM (Var x u) (List.map Prod.snd ilist)
      · have n := (key x u).mpr m
        simp only [FILTER,List.map_cons,Aux.M24PartA.D,db,m,n,not_true_eq_false,if_false] at n e ⊢
        exact e
      · have n := mt (key x u).mp m
        simp only [FILTER,List.map_cons,Aux.M24PartA.D,db,m,n,not_false_eq_true,if_true] at n e ⊢
        rw [e]

/- HOL4: ∀s1 s2 c. apply_steps (s1 ++ s2) c = apply_steps s1 (apply_steps s2 c) -/
theorem apply_steps_append :
    ∀ s1 s2 c, apply_steps (s1 ++ s2) c = apply_steps s1 (apply_steps s2 c) := by
  intro l r c
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [apply_steps,ih]

/- HOL4: ∀s1 s2 sig. steps_ok sig (s1 ++ s2) ⇔ steps_ok sig s1 ∧ steps_ok sig s2 -/
theorem steps_ok_append :
    ∀ s1 s2 sig, steps_ok sig (s1 ++ s2) ↔ steps_ok sig s1 ∧ steps_ok sig s2 := by
  intro l r s
  induction l with
  | nil => simp [steps_ok]
  | cons a l ih => cases a <;> simp [steps_ok,ih,and_assoc]

/- HOL4: ∀steps c sig.
    welltyped c ∧ steps_ok sig steps ⇒
    welltyped (apply_steps steps c) -/
theorem apply_steps_welltyped :
    ∀ steps c sig,
        welltyped c ∧ steps_ok sig steps →
        welltyped (apply_steps steps c) := by
  intro l t s
  induction l with
  | nil => exact fun h => h.1
  | cons a l ih =>
    rintro ⟨p,h⟩
    cases a <;> rw [steps_ok] at h <;> rw [apply_steps]
    · apply VSUBST_WELLTYPED _ ()
      refine ⟨ih ⟨p,h.2⟩,?_⟩
      intro a b m
      obtain ⟨x,u,e,k,_⟩ := h.1 a b m
      exact ⟨_,_,e,k⟩
    · exact INST_WELLTYPED _ _ (ih ⟨p,h.2⟩)

/- HOL4: ∀steps c sig.
    term_ok sig c ∧ steps_ok sig steps ⇒
    term_ok sig (apply_steps steps c) -/
theorem apply_steps_term_ok :
    ∀ steps c sig,
        term_ok sig c ∧ steps_ok sig steps →
        term_ok sig (apply_steps steps c) := by
  intro l t s
  induction l with
  | nil => exact fun h => h.1
  | cons a l ih =>
    rintro ⟨p,h⟩
    cases a <;> rw [steps_ok] at h <;> rw [apply_steps]
    · exact term_ok_VSUBST _ _ _ ⟨ih ⟨p,h.2⟩,h.1⟩
    · exact term_ok_INST _ _ _ ⟨ih ⟨p,h.2⟩,h.1⟩

/- HOL4: ∀steps c sig.
    c has_type Bool ∧ steps_ok sig steps ⇒
    apply_steps steps c has_type Bool -/
theorem apply_steps_has_type_Bool :
    ∀ steps c sig,
        has_type c holSyntax.Bool ∧ steps_ok sig steps →
        has_type (apply_steps steps c) holSyntax.Bool := by
  intro l t s
  induction l with
  | nil => exact fun h => h.1
  | cons a l ih =>
    rintro ⟨p,h⟩
    cases a <;> rw [steps_ok] at h <;> rw [apply_steps]
    · apply VSUBST_HAS_TYPE
      refine ⟨ih ⟨p,h.2⟩,?_⟩
      intro a b m
      obtain ⟨x,u,e,k,_⟩ := h.1 a b m
      exact ⟨_,_,e,k⟩
    · exact INST_HAS_TYPE _ _ _ _ ⟨ih ⟨p,h.2⟩,(TYPE_SUBST_Bool _).symm⟩

/- HOL4: unique_varnames tm ⇒ no_var_collapse σ tm -/
theorem unique_varnames_no_var_collapse (tm : term) (σ : ESub) :
    unique_varnames tm → no_var_collapse σ tm := by
  rintro h x a b ⟨p,q,e⟩
  exact False.elim (e (h _ _ _ ⟨p,q⟩))

/- HOL4: ∀tm tyin. welltyped tm ∧ unique_varnames tm ⇒ unique_varnames (INST tyin tm) -/
theorem unique_varnames_INST :
    ∀ tm tyin, welltyped tm ∧ unique_varnames tm → unique_varnames (INST tyin tm) := by
  rintro t i ⟨w,h⟩ x a b ⟨p,q⟩
  have get : ∀ u, VFREE_IN (Var x u) (INST i t) → ∃ v, VFREE_IN (Var x v) t ∧ u = TYPE_SUBST i v := by
    intro u m
    rw [← dbVFREE_IN_VFREE_IN _ _ (INST_WELLTYPED _ _ w),INST_dbINST _ _ w, db,dbVFREE_IN_dbINST] at m
    obtain ⟨v,f,e⟩ := m
    exact ⟨_,(dbVFREE_IN_VFREE_IN _ _ w).mp f,e⟩
  obtain ⟨u,m,rfl⟩ := get _ p
  obtain ⟨v,n,rfl⟩ := get _ q
  rw [h _ _ _ ⟨m,n⟩]

/- HOL4: ∀body.
    welltyped body ∧
    unique_varnames (Abs (Var x ty) body) ∧ ¬MEM z (tm_names body) ⇒
    unique_varnames (VSUBST [(Var z ty, Var x ty)] body) -/
theorem unique_varnames_abs (x : mlstring) (ty : type) (z : mlstring) :
    ∀ body,
        welltyped body ∧
        unique_varnames (Abs (Var x ty) body) ∧ ¬ MEM z (tm_names body) →
        unique_varnames (VSUBST [(Var z ty, Var x ty)] body) := by
  rintro b ⟨w,h,ne⟩ n a d ⟨p,q⟩
  have get : ∀ u, VFREE_IN (Var n u) (VSUBST [(Var z ty,Var x ty)] b) →
      (n = z ∧ u = ty) ∨ VFREE_IN (Var n u) (Abs (Var x ty) b) := by
    intro u m
    obtain ⟨y,v,k,f⟩ := (VFREE_IN_VSUBST _ _ _ _ w).mp m
    simp only [REV_ASSOCD] at f
    split at f <;> simp [VFREE_IN] at f ⊢ <;> grind
  by_cases e : n = z
  · have g : ∀ u, ¬ VFREE_IN (Var n u) (Abs (Var x ty) b) :=
      fun u m => ne (e ▸ VFREE_IN_tm_names b n u m.2)
    exact ((get a p).resolve_right (g a)).2.trans ((get d q).resolve_right (g d)).2.symm
  · exact h _ _ _ ⟨(get a p).resolve_left (fun m => e m.1),(get d q).resolve_left (fun m => e m.1)⟩

/- HOL4: ∀vars c avds s' s.
    MEM (s',s) (pick_names c avds vars) ⇒
    ∃x ty n. s = Var x ty ∧ s' = Var n ty ∧ MEM (x,ty) vars -/
theorem pick_names_form :
    ∀ vars c avds s' s,
        MEM (s', s) (pick_names c avds vars) →
        ∃ x ty n, s = Var x ty ∧ s' = Var n ty ∧ MEM (x, ty) vars := by
  intro l c
  induction l with
  | nil => simp [MEM,pick_names]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a s v m
    rw [pick_names] at m
    cases m with
    | head => exact ⟨_,_,_,rfl,rfl,.head _⟩
    | tail _ m =>
      obtain ⟨_,_,_,e,f,g⟩ := ih _ _ _ m
      exact ⟨_,_,_,e,f,.tail _ g⟩

/- HOL4: ∀vars c avds n ty x ty'.
    MEM (Var n ty, Var x ty') (pick_names c avds vars) ⇒
    ¬MEM n (tm_names c) ∧ ty = ty' -/
theorem pick_names_fresh :
    ∀ vars c avds n ty x ty',
        MEM (Var n ty, Var x ty') (pick_names c avds vars) →
        ¬ MEM n (tm_names c) ∧ ty = ty' := by
  intro l c
  induction l with
  | nil => simp [MEM,pick_names]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a n u y v m
    rw [pick_names] at m
    cases m with
    | head => exact ⟨NVARIANT_NAMES_THM c x a,rfl⟩
    | tail _ m => exact ih _ _ _ _ _ m

/- HOL4: ∀vars c avds n ty s.
    MEM (Var n ty, s) (pick_names c avds vars) ⇒ ¬MEM n avds -/
theorem pick_names_targets_not_in_avds :
    ∀ vars c avds n ty s,
        MEM (Var n ty, s) (pick_names c avds vars) → ¬ MEM n avds := by
  intro l c
  induction l with
  | nil => simp [MEM,pick_names]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a n u y m
    rw [pick_names] at m
    cases m with
    | head => exact NVARIANT_AVDS_THM c x a
    | tail _ m => exact fun h => ih _ _ _ _ m (.tail _ h)

/- HOL4: ∀vars c avds n ty1 s1 ty2 s2.
    MEM (Var n ty1, s1) (pick_names c avds vars) ∧
    MEM (Var n ty2, s2) (pick_names c avds vars) ⇒
    ty1 = ty2 ∧ s1 = s2 -/
theorem pick_names_targets_inj :
    ∀ vars c avds n ty1 s1 ty2 s2,
        MEM (Var n ty1, s1) (pick_names c avds vars) ∧
        MEM (Var n ty2, s2) (pick_names c avds vars) →
        ty1 = ty2 ∧ s1 = s2 := by
  intro l c
  induction l with
  | nil => simp [MEM,pick_names]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a n u s v r
    rw [pick_names]
    simp only [MEM,List.mem_cons,Prod.mk.injEq,term.Var.injEq]
    rintro ⟨(⟨⟨rfl,rfl⟩,rfl⟩|m),(⟨⟨e,f⟩,g⟩|q)⟩
    · exact ⟨f.symm,g.symm⟩
    · exact False.elim (pick_names_targets_not_in_avds _ _ _ _ _ _ q (.head _))
    · subst n
      exact False.elim (pick_names_targets_not_in_avds _ _ _ _ _ _ m (.head _))
    · exact ih _ _ _ _ _ _ ⟨m,q⟩

/- HOL4: ∀vars c avds.
    ALL_DISTINCT vars ⇒
    ∀t1 t2 x ty.
      MEM (t1, Var x ty) (pick_names c avds vars) ∧
      MEM (t2, Var x ty) (pick_names c avds vars) ⇒
      t1 = t2 -/
theorem pick_names_sources_inj :
    ∀ vars c avds,
        ALL_DISTINCT vars →
        ∀ t1 t2 x ty,
          MEM (t1, Var x ty) (pick_names c avds vars) ∧
          MEM (t2, Var x ty) (pick_names c avds vars) →
          t1 = t2 := by
  intro l c
  induction l with
  | nil => simp [MEM,pick_names]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a hd v w y u
    rw [ALL_DISTINCT] at hd
    rw [pick_names]
    have bad : ∀ b, MEM (b,Var x t) (pick_names c (NVARIANT x a c :: a) l) → False := by
      intro b m
      obtain ⟨_,_,_,e,_,n⟩ := pick_names_form _ _ _ _ _ m
      cases e; exact hd.1 n
    simp only [MEM,List.mem_cons,Prod.mk.injEq,term.Var.injEq]
    grind

/- HOL4: ∀vars c avds x ty.
    MEM (x,ty) vars ⇒ ∃n. MEM (Var n ty, Var x ty) (pick_names c avds vars) -/
theorem pick_names_sources :
    ∀ vars c avds x ty,
        MEM (x, ty) vars → ∃ n, MEM (Var n ty, Var x ty) (pick_names c avds vars) := by
  intro l c
  induction l with
  | nil => simp [MEM]
  | cons p l ih =>
    rcases p with ⟨x,t⟩
    intro a y u m
    rw [pick_names]
    cases m with
    | head => exact ⟨_,.head _⟩
    | tail _ m =>
      obtain ⟨_,p⟩ := ih (NVARIANT x a c :: a) y u m
      exact ⟨_,.tail _ p⟩

/- HOL4: ∀vars c avds y ty d.
    MEM (y, ty) vars ⇒
    ∃n. REV_ASSOCD (Var y ty) (pick_names c avds vars) d = Var n ty ∧
        MEM (Var n ty, Var y ty) (pick_names c avds vars) -/
theorem pick_names_REV_ASSOCD :
    ∀ vars c avds y ty d,
        MEM (y, ty) vars →
        ∃ n, REV_ASSOCD (Var y ty) (pick_names c avds vars) d = Var n ty ∧
            MEM (Var n ty, Var y ty) (pick_names c avds vars) := by
  intro l c a y u d m
  obtain ⟨n,p⟩ := pick_names_sources l c a y u m
  have q := REV_ASSOCD_MEM_IMP (pick_names c a l) (Var y u) d (List.mem_map.mpr ⟨_,p,rfl⟩)
  obtain ⟨_,_,_,e,f,_⟩ := pick_names_form _ _ _ _ _ q
  cases e
  exact ⟨_,f,f ▸ q⟩

/- HOL4: ∀c.
    term_ok sig c ⇒
    ∃ilist_r.
      unique_varnames (VSUBST ilist_r c) ∧
      (∀t s. MEM (t,s) ilist_r ⇒ ∃x ty y. s = Var x ty ∧ t = Var y ty ∧
                                            term_ok sig t ∧ VFREE_IN s c) ∧
      (∀nm ty1 v1 ty2 v2. MEM (Var nm ty1,v1) ilist_r ∧ MEM (Var nm ty2,v2) ilist_r ⇒
                          ty1 = ty2 ∧ v1 = v2) ∧
      (∀nm ty0 v. MEM (Var nm ty0,v) ilist_r ⇒ ¬VFREE_IN (Var nm ty0) c) ∧
      (∀t1 t2 s. MEM (t1, s) ilist_r ∧ MEM (t2, s) ilist_r ⇒ t1 = t2) -/
theorem rename_to_unique_varnames (sig : SIG) :
    ∀ c,
        term_ok sig c →
        ∃ ilist_r,
          unique_varnames (VSUBST ilist_r c) ∧
          (∀ t s, MEM (t, s) ilist_r → ∃ x ty y, s = Var x ty ∧ t = Var y ty ∧
                                                term_ok sig t ∧ VFREE_IN s c) ∧
          (∀ nm ty1 v1 ty2 v2, MEM (Var nm ty1, v1) ilist_r ∧ MEM (Var nm ty2, v2) ilist_r →
                              ty1 = ty2 ∧ v1 = v2) ∧
          (∀ nm ty0 v, MEM (Var nm ty0, v) ilist_r → ¬ VFREE_IN (Var nm ty0) c) ∧
          (∀ t1 t2 s, MEM (t1, s) ilist_r ∧ MEM (t2, s) ilist_r → t1 = t2) := by
  intro t p
  have fl : ∀ b x u, (x,u) ∈ FVs b ↔ MEM (x,u) (FVL b) := by
    intro b x u
    induction b with
    | Var => simp [FVL,MEM]; simp [FVs,Membership.mem,INSERT,EMPTY]
    | Const => simp [FVL,MEM]; simp [FVs,Membership.mem,EMPTY]
    | Comb a b ia ib => rw [FVL,FVs]; exact (or_congr ia ib).trans List.mem_append.symm
    | Abs a b ia ib => rw [FVL,FVs,Aux.PartA.filterMem]; exact and_congr ib (not_congr ia)
  have dedup : ∀ l : List (mlstring × type), ∃ r, ALL_DISTINCT r ∧ ∀ v, MEM v r ↔ MEM v l := by
    intro l
    induction l with
    | nil => exact ⟨[],trivial,fun _ => Iff.rfl⟩
    | cons v l ih =>
      obtain ⟨r,d,h⟩ := ih
      by_cases e : MEM v r
      · exact ⟨r,d,by simp only [MEM,List.mem_cons] at *; grind⟩
      · exact ⟨v::r,⟨e,d⟩,by simp only [MEM,List.mem_cons] at *; grind⟩
  obtain ⟨l,d,h⟩ := dedup (FVL t)
  have fr : ∀ x u, VFREE_IN (Var x u) t ↔ MEM (x,u) l :=
    fun x u => (FVs_VFREE_in sig t x u p).trans ((fl t x u).trans (h _).symm)
  let r := pick_names t [] l
  have hit : ∀ x u, VFREE_IN (Var x u) (VSUBST r t) → ∃ k, MEM (Var x u,k) r := by
    intro x u m
    obtain ⟨y,a,f,e⟩ := (VFREE_IN_VSUBST _ _ _ _ (term_ok_welltyped _ _ p)).mp m
    obtain ⟨n,z,w⟩ := pick_names_REV_ASSOCD l t [] y a (Var y a) ((fr ..).mp f)
    rw [z,VFREE_IN] at e
    cases e; exact ⟨_,w⟩
  refine ⟨r,?_,?_,pick_names_targets_inj l t [],?_,?_⟩
  · rintro x u v ⟨a,b⟩
    obtain ⟨_,m⟩ := hit _ _ a
    obtain ⟨_,n⟩ := hit _ _ b
    exact (pick_names_targets_inj _ _ _ _ _ _ _ _ ⟨m,n⟩).1
  · intro v k m
    obtain ⟨x,u,y,rfl,rfl,n⟩ := pick_names_form _ _ _ _ _ m
    have a := (fr ..).mpr n
    have b := term_ok_VFREE_IN sig t _ ⟨a,p⟩
    exact ⟨_,_,_,rfl,rfl,b,a⟩
  · intro x u v m a
    obtain ⟨_,_,_,rfl,_,_⟩ := pick_names_form _ _ _ _ _ m
    exact (pick_names_fresh _ _ _ _ _ _ _ m).1 (VFREE_IN_tm_names _ _ _ a)
  · rintro v w k ⟨m,n⟩
    obtain ⟨_,_,_,rfl,_,_⟩ := pick_names_form _ _ _ _ _ m
    exact pick_names_sources_inj _ _ _ d _ _ _ _ ⟨m,n⟩

/- HOL4: term_ok sig a ∧ term_ok sig b ∧
  EVERY (type_ok (tysof sig)) (MAP FST tyin) ⇒
  INST tyin (a === b) = INST tyin a === INST tyin b -/
theorem INST_equation (sig : SIG) (a b : term) (tyin : List (type × type)) :
    term_ok sig a ∧ term_ok sig b ∧
      EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) →
      INST tyin (equation a b) = equation (INST tyin a) (INST tyin b) := by
  rintro ⟨p,q,_⟩
  have w := term_ok_welltyped _ _ p
  have e := has_type_typeof _ _ (INST_HAS_TYPE a _ tyin _ ⟨(WELLTYPED a).mp w,rfl⟩)
  obtain ⟨x,h⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT tyin a w)
  obtain ⟨y,g⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT tyin b (term_ok_welltyped _ _ q))
  unfold equation
  rw [e]
  unfold INST
  rw [INST_CORE,INST_CORE,INST_CORE,h,g]
  simp [IS_CLASH,RESULT,TYPE_SUBST,Fun,holSyntax.Bool,holSyntax.Equal,MAP]

/- HOL4: ∀stps.
    term_ok sig x ∧ term_ok sig y ∧ steps_ok sig stps ⇒
    apply_steps stps (x === y) = apply_steps stps x === apply_steps stps y -/
theorem apply_steps_equation (sig : SIG) (x y : term) :
    ∀ stps,
        term_ok sig x ∧ term_ok sig y ∧ steps_ok sig stps →
        apply_steps stps (equation x y) = equation (apply_steps stps x) (apply_steps stps y) := by
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    rintro ⟨p,q,h⟩
    cases a <;> rw [steps_ok] at h <;> rw [apply_steps,ih ⟨p,q,h.2⟩,apply_steps,apply_steps]
    · apply VSUBST_equation sig
      refine ⟨apply_steps_term_ok _ _ sig ⟨p,h.2⟩,?_⟩
      intro a b m
      obtain ⟨x,u,e,k,_⟩ := h.1 a b m
      exact ⟨_,_,e,k⟩
    · exact INST_equation sig _ _ _ ⟨apply_steps_term_ok _ _ sig ⟨p,h.2⟩,apply_steps_term_ok _ _ sig ⟨q,h.2⟩,h.1⟩

/- HOL4: ∀l. MEM (a, k) l ∧ (∀v. MEM (v, k) l ⇒ v = a) ⇒ REV_ASSOCD k l d = a -/
theorem REV_ASSOCD_UNIQUE_MEM {α β : Type} (a : α) (k : β) (d : α) :
    ∀ l, MEM (a, k) l ∧ (∀ v, MEM (v, k) l → v = a) → REV_ASSOCD k l d = a := by
  rintro l ⟨p,h⟩
  exact h _ (REV_ASSOCD_MEM_IMP l k d (List.mem_map.mpr ⟨_,p,rfl⟩))

/- HOL4: ∀c ilist_r.
    term_ok sig c ∧
    (∀t s. MEM (t,s) ilist_r ⇒ ∃x ty y. s = Var x ty ∧ t = Var y ty ∧
                                          term_ok sig t ∧ VFREE_IN s c) ∧
    (∀n ty1 s1 ty2 s2. MEM (Var n ty1,s1) ilist_r ∧ MEM (Var n ty2,s2) ilist_r ⇒
                        ty1 = ty2 ∧ s1 = s2) ∧
    (∀n ty s. MEM (Var n ty,s) ilist_r ⇒ ¬VFREE_IN (Var n ty) c) ⇒
    ACONV c (VSUBST (MAP SWAP ilist_r) (VSUBST ilist_r c)) -/
theorem VSUBST_inverse_ACONV (sig : SIG) :
    ∀ c ilist_r,
        term_ok sig c ∧
        (∀ t s, MEM (t, s) ilist_r → ∃ x ty y, s = Var x ty ∧ t = Var y ty ∧
                                              term_ok sig t ∧ VFREE_IN s c) ∧
        (∀ n ty1 s1 ty2 s2, MEM (Var n ty1, s1) ilist_r ∧ MEM (Var n ty2, s2) ilist_r →
                            ty1 = ty2 ∧ s1 = s2) ∧
        (∀ n ty s, MEM (Var n ty, s) ilist_r → ¬ VFREE_IN (Var n ty) c) →
        ACONV c (VSUBST (MAP SWAP ilist_r) (VSUBST ilist_r c)) := by
  rintro t l ⟨p,f,inj,fr⟩
  have a : Aux.M24PartA.valid sig l := by
    intro k v m
    obtain ⟨x,u,y,rfl,rfl,q,_⟩ := f _ _ m
    exact ⟨_,_,rfl,.var,q⟩
  have b : Aux.M24PartA.valid sig (MAP SWAP l) := by
    intro k v m
    obtain ⟨⟨w,j⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨x,u,y,rfl,rfl,_,q⟩ := f _ _ n
    cases e
    exact ⟨y,u,rfl,.var,term_ok_VFREE_IN sig t _ ⟨q,p⟩⟩
  have h := VSUBST_VSUBST_ACONV sig l (MAP SWAP l) t ⟨p,a,b⟩
  rw [VSUBST_FILTER_VFREE sig t _ p,VSUBST_ID sig t _ ⟨p,?_⟩] at h
  · exact h
  intro v k m
  obtain ⟨j,d⟩ := (Aux.PartA.filterMem ..).mp m
  rcases List.mem_append.mp j with z|z
  · obtain ⟨⟨w,s⟩,n,e⟩ := List.mem_map.mp z
    obtain ⟨x,u,y,rfl,rfl,_,_⟩ := f _ _ n
    cases e
    rw [VSUBST,REV_ASSOCD_UNIQUE_MEM (Var x u) (Var y u) (Var y u) (MAP SWAP l) ⟨List.mem_map.mpr ⟨_,n,rfl⟩,?_⟩]
    · exact ⟨rfl,_,_,rfl⟩
    intro v m
    obtain ⟨⟨w,j⟩,o,e⟩ := List.mem_map.mp m
    simp [SWAP] at e
    obtain ⟨rfl,rfl⟩ := e
    exact (inj _ _ _ _ _ ⟨o,n⟩).2
  · obtain ⟨⟨w,s⟩,n,e⟩ := List.mem_map.mp ((Aux.PartA.filterMem ..).mp z).1
    obtain ⟨x,u,y,rfl,rfl,_,_⟩ := f _ _ n
    cases e
    exact False.elim (fr _ _ _ n d)

/- HOL4: ∀n ty sx sty tm ilist.
    welltyped tm ∧
    VFREE_IN (Var sx sty) tm ∧
    MEM (Var n ty, Var sx sty) ilist ∧
    (∀v'. MEM (v', Var sx sty) ilist ⇒ v' = Var n ty) ⇒
    VFREE_IN (Var n ty) (VSUBST ilist tm) -/
theorem VFREE_IN_VSUBST_UNIQUE_MEM :
    ∀ n ty sx sty tm ilist,
        welltyped tm ∧
        VFREE_IN (Var sx sty) tm ∧
        MEM (Var n ty, Var sx sty) ilist ∧
        (∀ v', MEM (v', Var sx sty) ilist → v' = Var n ty) →
        VFREE_IN (Var n ty) (VSUBST ilist tm) := by
  rintro n t x u b l ⟨w,p,m,g⟩
  apply (VFREE_IN_VSUBST _ _ _ _ w).mpr
  exact ⟨_,_,p,by rw [REV_ASSOCD_UNIQUE_MEM _ _ _ _ ⟨m,g⟩]; rfl⟩

/- HOL4: ∀ilistdb x ty tyin.
    (∀t ty'. MEM (t, dbVar x ty') ilistdb ⇒ ty' = ty) ⇒
    dbINST tyin (REV_ASSOCD (dbVar x ty) ilistdb (dbVar x ty)) =
    REV_ASSOCD (dbVar x (TYPE_SUBST tyin ty))
               (MAP (λ(t,s). (dbINST tyin t, dbINST tyin s)) ilistdb)
               (dbVar x (TYPE_SUBST tyin ty)) -/
theorem REV_ASSOCD_dbINST :
    ∀ ilistdb x ty tyin,
        (∀ t ty', MEM (t, dbVar x ty') ilistdb → ty' = ty) →
        dbINST tyin (REV_ASSOCD (dbVar x ty) ilistdb (dbVar x ty)) =
        REV_ASSOCD (dbVar x (TYPE_SUBST tyin ty))
                   (MAP (fun (t, s) => (dbINST tyin t, dbINST tyin s)) ilistdb)
                   (dbVar x (TYPE_SUBST tyin ty)) := by
  intro l x u i
  induction l with
  | nil => intro; rfl
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    intro h
    have e := ih fun t a m => h t a (.tail _ m)
    cases k <;> simp [REV_ASSOCD,MAP,dbINST,e]
    rename_i y t
    by_cases q : y = x
    · subst y; rw [h v t (.head _)]; simp
    · simpa [q] using e

/- HOL4: ∀dbtm ilistdb tyin.
    (∀x ty1 ty2. dbVFREE_IN (dbVar x ty1) dbtm ∧
                 dbVFREE_IN (dbVar x ty2) dbtm ⇒ ty1 = ty2) ∧
    (∀t x ty. MEM (t, dbVar x ty) ilistdb ⇒ dbVFREE_IN (dbVar x ty) dbtm) ⇒
    [HOL4 proof text removed]
    [HOL4 proof text removed]
             (dbINST tyin dbtm) -/
theorem dbINST_dbVSUBST_comm :
    ∀ dbtm ilistdb tyin,
        (∀ x ty1 ty2, dbVFREE_IN (dbVar x ty1) dbtm ∧
                     dbVFREE_IN (dbVar x ty2) dbtm → ty1 = ty2) ∧
        (∀ t x ty, MEM (t, dbVar x ty) ilistdb → dbVFREE_IN (dbVar x ty) dbtm) →
        dbINST tyin (dbVSUBST ilistdb dbtm) =
        dbVSUBST (MAP (fun (t, s) => (dbINST tyin t, dbINST tyin s)) ilistdb)
                 (dbINST tyin dbtm) := by
  rintro t l i ⟨h,g⟩
  have p : ∀ x u, dbVFREE_IN (dbVar x u) t → ∀ v a, MEM (v,dbVar x a) l → a = u :=
    fun x u m v a n => h _ _ _ ⟨g _ _ _ n,m⟩
  clear h g
  induction t with
  | dbVar x u => exact REV_ASSOCD_dbINST _ _ _ _ (p x u rfl)
  | dbComb a b ia ib =>
    simp [dbINST,dbVSUBST,ia (fun x u m => p x u (.inl m)),ib (fun x u m => p x u (.inr m))]
  | dbAbs u b ih => simp [dbINST,dbVSUBST,ih p]
  | _ => rfl

/- HOL4: ∀tm ilist tyin.
    welltyped tm ∧ unique_varnames tm ∧
    (∀t s. MEM (t,s) ilist ⇒ ∃x ty. s = Var x ty ∧ t has_type ty ∧ VFREE_IN s tm) ⇒
    ACONV (INST tyin (VSUBST ilist tm))
          (VSUBST (MAP (λ(t,s). (INST tyin t, INST tyin s)) ilist) (INST tyin tm)) -/
theorem INST_VSUBST_ACONV :
    ∀ tm ilist tyin,
        welltyped tm ∧ unique_varnames tm ∧
        (∀ t s, MEM (t, s) ilist → ∃ x ty, s = Var x ty ∧ has_type t ty ∧ VFREE_IN s tm) →
        ACONV (INST tyin (VSUBST ilist tm))
              (VSUBST (MAP (fun (t, s) => (INST tyin t, INST tyin s)) ilist) (INST tyin tm)) := by
  rintro t l i ⟨w,h,f⟩
  let I := fun p : term × term => (INST i p.1,INST i p.2)
  have a : vsubst_tys_ok l := by
    intro k v m
    obtain ⟨_,_,e,d,_⟩ := f _ _ m
    exact ⟨_,_,e,d⟩
  have b : vsubst_tys_ok (MAP I l) := by
    intro k v m
    obtain ⟨⟨r,j⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨x,u,rfl,d,_⟩ := f _ _ n
    cases e
    exact ⟨_,_,Aux.M24PartA.instVar ..,INST_HAS_TYPE _ _ _ _ ⟨d,rfl⟩⟩
  have z := VSUBST_WELLTYPED _ () _ ⟨w,a⟩
  have q := INST_WELLTYPED t i w
  apply (ACONV_db _ _ ⟨INST_WELLTYPED _ _ z,VSUBST_WELLTYPED _ () _ ⟨q,b⟩⟩).mpr
  rw [INST_dbINST _ _ z,Aux.M24PartA.dbSub w a,Aux.M24PartA.dbSub q b,INST_dbINST _ _ w,
    dbINST_dbVSUBST_comm _ _ _ ⟨fun x u v m => h x u v
      ⟨(dbVFREE_IN_VFREE_IN _ _ w).mp m.1,(dbVFREE_IN_VFREE_IN _ _ w).mp m.2⟩,?_⟩]
  · congr 1
    simp only [MAP,List.map_map]
    apply List.map_congr_left
    rintro ⟨v,k⟩ m
    obtain ⟨x,u,rfl,d,_⟩ := f _ _ m
    simp only [Function.comp_apply,I,Aux.M24PartA.D,INST_dbINST v i ⟨_,d⟩,Aux.M24PartA.instVar,db,dbINST]
  · intro v x u m
    obtain ⟨⟨r,j⟩,n,e⟩ := List.mem_map.mp m
    obtain ⟨y,b,rfl,_,d⟩ := f _ _ n
    simp [Aux.M24PartA.D,db] at e
    obtain ⟨_,rfl,rfl⟩ := e
    exact (dbVFREE_IN_VFREE_IN _ _ w).mpr d

/- HOL4: ∀tm x ty tyin.
    welltyped tm ∧ VFREE_IN (Var x ty) tm ⇒
    VFREE_IN (Var x (TYPE_SUBST tyin ty)) (INST tyin tm) -/
theorem VFREE_IN_INST_imp :
    ∀ tm x ty tyin,
        welltyped tm ∧ VFREE_IN (Var x ty) tm →
        VFREE_IN (Var x (TYPE_SUBST tyin ty)) (INST tyin tm) := by
  rintro t x u i ⟨w,m⟩
  rw [← dbVFREE_IN_VFREE_IN _ _ (INST_WELLTYPED _ _ w),INST_dbINST _ _ w, db,dbVFREE_IN_dbINST]
  exact ⟨u,(dbVFREE_IN_VFREE_IN _ _ w).mpr m,rfl⟩

/- HOL4: ∀c tyin1 tyin2.
    welltyped c ⇒
    ACONV (INST tyin1 (INST tyin2 c))
          (INST (MAP (λ(ty,a). (TYPE_SUBST tyin1 ty, a)) tyin2 ++ tyin1) c) -/
theorem INST_compose_ACONV :
    ∀ c tyin1 tyin2,
        welltyped c →
        ACONV (INST tyin1 (INST tyin2 c))
              (INST (MAP (fun (ty, a) => (TYPE_SUBST tyin1 ty, a)) tyin2 ++ tyin1) c) := by
  intro t i j w
  have p := INST_WELLTYPED t j w
  apply (ACONV_db _ _ ⟨INST_WELLTYPED _ _ p,INST_WELLTYPED _ _ w⟩).mpr
  rw [INST_dbINST _ _ p,INST_dbINST _ _ w,INST_dbINST _ _ w,dbINST_compose]

/- HOL4: ∀steps c.
    term_ok sig c ∧ steps_ok sig steps ⇒
    ∃ilist_r tyin ilist_f.
      ACONV (apply_steps steps c) (VSUBST ilist_f (INST tyin (VSUBST ilist_r c))) ∧
      unique_varnames (VSUBST ilist_r c) ∧
      (∀t s. MEM (t,s) ilist_r ⇒ ∃x ty y. s = Var x ty ∧ t = Var y ty ∧
                                          term_ok sig t ∧ VFREE_IN s c) ∧
      (∀t s. MEM (t,s) ilist_f ⇒ ∃x ty. s = Var x ty ∧ t has_type ty ∧
                                        term_ok sig t ∧
                                        VFREE_IN s (INST tyin (VSUBST ilist_r c))) ∧
      EVERY (type_ok (FST sig)) (MAP FST tyin) ∧
      (∀nm ty0 v. MEM (Var nm ty0,v) ilist_r ⇒ ¬VFREE_IN (Var nm ty0) c) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

theorem layers (sig : SIG) (c t : term) (p : term_ok sig c) (u : unique_varnames t)
    (q : term_ok sig t) (r : List (term × term)) (a : valid sig r) (e : ACONV c (VSUBST r t)) :
    ∀ l, steps_ok sig l →
    ∃ i f, ACONV (apply_steps l c) (VSUBST f (INST i t)) ∧
      (∀ v k, MEM (v,k) f → ∃ x b, k = Var x b ∧ has_type v b ∧ term_ok sig v ∧ VFREE_IN k (INST i t)) ∧
      EVERY (type_ok sig.1) (MAP Prod.fst i) := by
  have w := term_ok_welltyped _ _ q
  have finish : ∀ b i f, ACONV b (VSUBST f (INST i t)) → valid sig f →
      EVERY (type_ok sig.1) (MAP Prod.fst i) →
      ∃ j l, ACONV b (VSUBST l (INST j t)) ∧
        (∀ v k, MEM (v,k) l → ∃ x d, k = Var x d ∧ has_type v d ∧ term_ok sig v ∧ VFREE_IN k (INST j t)) ∧
        EVERY (type_ok sig.1) (MAP Prod.fst j) := by
    intro b i f h d k
    rw [VSUBST_FILTER_VFREE sig _ _ (term_ok_INST sig _ _ ⟨q,k⟩)] at h
    refine ⟨i,_,h,?_,k⟩
    intro v j m
    obtain ⟨n,g⟩ := (Aux.PartA.filterMem ..).mp m
    obtain ⟨x,y,m,s,z⟩ := d _ _ n
    exact ⟨_,_,m,s,z,g⟩
  intro l
  induction l with
  | nil =>
    intro _
    exact finish c [] r (by rw [INST_nil _ w]; exact e) a trivial
  | cons b l ih =>
    intro s
    cases b <;> rw [steps_ok] at s
    all_goals
      obtain ⟨i,f,h,d,k⟩ := ih s.2
      have vf : valid sig f := by
        intro j v m
        obtain ⟨_,_,x,y,z,_⟩ := d _ _ m
        exact ⟨_,_,x,y,z⟩
      have pt := term_ok_INST sig i t ⟨q,k⟩
      have wt := term_ok_welltyped _ _ pt
      have wl := apply_steps_welltyped l c sig ⟨term_ok_welltyped _ _ p,s.2⟩
      have wf := VSUBST_WELLTYPED _ () _ ⟨wt,typed vf⟩
      rw [apply_steps]
    · rename_i j
      have vj : valid sig j := s.1
      exact finish _ i (compose f j) (ACONV_TRANS _ _ _ ⟨ACONV_VSUBST _ _ _ ⟨wl,wf,typed vj,h⟩,
        ACONV_SYM _ _ (VSUBST_VSUBST_ACONV sig f j _ ⟨pt,vf,vj⟩)⟩) (validCompose vf vj) k
    · rename_i j
      let m := MAP (fun a : type × type => (TYPE_SUBST j a.1,a.2)) i ++ j
      let n := MAP (fun a : term × term => (INST j a.1,INST j a.2)) f
      have vn : valid sig n := by
        intro b v h
        obtain ⟨⟨y,x⟩,z,h⟩ := List.mem_map.mp h
        obtain ⟨_,_,rfl,ht,ok⟩ := vf _ _ z
        cases h
        exact ⟨_,_,instVar ..,INST_HAS_TYPE _ _ _ _ ⟨ht,rfl⟩,term_ok_INST _ _ _ ⟨ok,s.1⟩⟩
      have km : EVERY (type_ok sig.1) (MAP Prod.fst m) := by
        apply Aux.PartA.everyMem.mpr
        intro v z
        obtain ⟨b,h,rfl⟩ := List.mem_map.mp z
        rcases List.mem_append.mp h with y|y
        · obtain ⟨x,g,rfl⟩ := List.mem_map.mp y
          exact type_ok_TYPE_SUBST _ j x.1 ⟨Aux.PartA.everyMem.mp k _ (List.mem_map.mpr ⟨_,g,rfl⟩),s.1⟩
        · exact Aux.PartA.everyMem.mp s.1 _ (List.mem_map.mpr ⟨_,y,rfl⟩)
      apply finish _ m n _ vn km
      apply ACONV_TRANS
      refine ⟨ACONV_INST _ _ _ ⟨wl,wf,h⟩,ACONV_TRANS _ _ _ ⟨INST_VSUBST_ACONV _ _ _
        ⟨wt,unique_varnames_INST _ _ ⟨w,u⟩,?_⟩,ACONV_VSUBST _ _ _
        ⟨INST_WELLTYPED _ _ wt,INST_WELLTYPED _ _ w,typed vn,INST_compose_ACONV t j i w⟩⟩⟩
      intro v b z
      obtain ⟨_,_,d,h,_,q⟩ := d _ _ z
      exact ⟨_,_,d,h,q⟩

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem apply_steps_3layer (sig : SIG) :
    ∀ steps c,
        term_ok sig c ∧ steps_ok sig steps →
        ∃ ilist_r tyin ilist_f,
          ACONV (apply_steps steps c) (VSUBST ilist_f (INST tyin (VSUBST ilist_r c))) ∧
          unique_varnames (VSUBST ilist_r c) ∧
          (∀ t s, MEM (t, s) ilist_r → ∃ x ty y, s = Var x ty ∧ t = Var y ty ∧
                                              term_ok sig t ∧ VFREE_IN s c) ∧
          (∀ t s, MEM (t, s) ilist_f → ∃ x ty, s = Var x ty ∧ has_type t ty ∧
                                            term_ok sig t ∧
                                            VFREE_IN s (INST tyin (VSUBST ilist_r c))) ∧
          EVERY (type_ok (Prod.fst sig)) (MAP Prod.fst tyin) ∧
          (∀ nm ty0 v, MEM (Var nm ty0, v) ilist_r → ¬ VFREE_IN (Var nm ty0) c) := by
  rintro l c ⟨p,s⟩
  obtain ⟨r,u,f,d,n,_⟩ := rename_to_unique_varnames sig c p
  have a : Aux.M24PartA.valid sig r := by
    intro k v m
    obtain ⟨_,_,_,rfl,rfl,h,_⟩ := f _ _ m
    exact ⟨_,_,rfl,.var,h⟩
  have b : Aux.M24PartA.valid sig (MAP SWAP r) := by
    intro k v m
    obtain ⟨⟨w,j⟩,m,e⟩ := List.mem_map.mp m
    obtain ⟨x,t,y,rfl,rfl,_,h⟩ := f _ _ m
    cases e
    exact ⟨y,t,rfl,.var,term_ok_VFREE_IN sig c _ ⟨h,p⟩⟩
  obtain ⟨i,j,h,q,k⟩ := Aux.M24PartA.layers sig c _ p u (term_ok_VSUBST sig c r ⟨p,a⟩) _ b
    (VSUBST_inverse_ACONV sig c r ⟨p,f,d,n⟩) l s
  exact ⟨r,i,j,h,u,f,q,k,n⟩

/- HOL4: ∀env σ avds tm subst_tm.
    term_ok sig tm ∧ esubsts_ok sig σ ∧
    (∀s s'. MEM (s,s') env ⇒ ∃x ty. s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
    esubst_ty0 env σ avds tm = return subst_tm ⇒
    (VFREE_IN (Var x ty) (esubst_tm σ subst_tm) ⇔
     VFREE_IN (Var x ty) subst_tm) -/
theorem VFREE_IN_esubst_ty0 (sig : SIG) (x : mlstring) (ty : type) :
    ∀ env σ avds tm subst_tm,
        term_ok sig tm ∧ esubsts_ok sig σ ∧
        (∀ s s', MEM (s, s') env → ∃ x ty, s = Var x ty ∧ s' = Var x (ty_esubst σ ty)) ∧
        esubst_ty0 env σ avds tm = errorMonad.error.return subst_tm →
        (VFREE_IN (Var x ty) (esubst_tm σ subst_tm) ↔
         VFREE_IN (Var x ty) subst_tm) := by
  rintro l σ a t v ⟨p,g,f,e⟩
  have q := esubst_ty0_term_ok sig _ _ _ _ _ ⟨e,p,g,f⟩
  clear p e f
  induction v with
  | Var _ _ => rfl
  | Const n t =>
    rw [term_ok] at q
    obtain ⟨d,z,_,i,rfl⟩ := q
    rw [esubst_tm]
    split
    · rfl
    · rename_i r u b
      obtain ⟨k,w,_,_,h⟩ := esubsts_ok_FLOOKUP_tmsof sig σ n r u ⟨g,b⟩
      change (sig.2.look n).map (ty_esubst σ) = some d at z
      change sig.2.look n = some u at h
      rw [h] at z
      cases z
      obtain ⟨j,m⟩ := match_type_complete _ _ ⟨i,rfl⟩
      rw [m]
      simp [VFREE_IN,CLOSED_INST r j ⟨k,w⟩ x ty]
  | Comb a b ia ib =>
    rw [term_ok] at q
    simp only [esubst_tm,VFREE_IN,ia q.1,ib q.2.1]
  | Abs v b _ ih =>
    rw [term_ok] at q
    obtain ⟨_,_,_,_,k⟩ := q
    simp only [esubst_tm,VFREE_IN,ih k]

/- HOL4: esubsts_ok sig σ ∧ term_ok sig tm ∧
  ¬VFREE_IN (Var x ty) tm ∧
  (∀oty. VFREE_IN (Var x oty) tm ∧ ty_esubst σ oty = ty_esubst σ ty ⇒ oty = ty) ⇒
  ¬VFREE_IN (Var x (ty_esubst σ ty)) (esubst σ [] tm) -/
theorem esubst_not_VFREE_IN (sig : SIG) (σ : ESub) (tm : term) (x : mlstring) (ty : type) :
    esubsts_ok sig σ ∧ term_ok sig tm ∧
      ¬ VFREE_IN (Var x ty) tm ∧
      (∀ oty, VFREE_IN (Var x oty) tm ∧ ty_esubst σ oty = ty_esubst σ ty → oty = ty) →
      ¬ VFREE_IN (Var x (ty_esubst σ ty)) (esubst σ [] tm) := by
  rintro ⟨g,p,h,f⟩ m
  obtain ⟨v,e⟩ := esubst_ty0_always_returns sig [] σ tm ⟨g,p⟩
  simp only [esubst,esubst_ty,e] at m
  have q := (VFREE_IN_esubst_ty0 sig x _ [] σ [] tm v ⟨p,g,by simp [MEM],e⟩).mp m
  obtain ⟨u,r,k⟩ := (esubst_ty0_all_free sig [] σ [] tm v ⟨p,g,by simp [MEM],e⟩ _ _).mp q
  exact h (f u ⟨r,k.symm⟩ ▸ r)

/- HOL4: ∀x y. unique_varnames (Comb x y) ⇒ unique_varnames x ∧ unique_varnames y -/
theorem unique_varnames_comb :
    ∀ x y, unique_varnames (Comb x y) → unique_varnames x ∧ unique_varnames y := by
  simp only [unique_varnames,VFREE_IN]; grind

/- HOL4: ∀x y. unique_varnames (x === y) ⇒ unique_varnames x ∧ unique_varnames y -/
theorem unique_varnames_equation :
    ∀ x y, unique_varnames (equation x y) → unique_varnames x ∧ unique_varnames y := by
  intro x y h
  exact ⟨(unique_varnames_comb _ _ (unique_varnames_comb _ _ h).1).2,(unique_varnames_comb _ _ h).2⟩

/- HOL4: ∀ilist.
    (∀k v. MEM (v,k) ilist ⇒ x = v) ⇒
    REV_ASSOCD x ilist x = x -/
theorem REV_ASSOCD_ID {α : Type} (x : α) :
    ∀ ilist,
        (∀ k v, MEM (v, k) ilist → x = v) →
        REV_ASSOCD x ilist x = x := by
  intro l h
  apply REV_ASSOCD_EQ_DEFAULT_i
  intro a
  exact or_iff_not_imp_left.mpr (fun m => (h x a (not_not.mp m)).symm)

/- HOL4: theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
  term_ok sig t ∧ unique_varnames t ∧
  EVERY (type_ok (tysof sig)) (MAP FST tyin) ∧
  (∀s' s. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧
                                      term_ok sig s' ∧
                                      VFREE_IN s (INST tyin t)) ⇒
  ACONV (VSUBST (MAP (λ(s',s). (esubst σ [] s', esubst_ty σ [] s)) ilist)
                (INST (MAP (λ(ty,a). (ty_esubst σ ty, a)) tyin)
                      (esubst σ [] t)))
        (esubst σ [] (VSUBST ilist (INST tyin t))) -/
theorem esubst_INST_VSUBST_ACONV (sig : SIG) (axs : set term) (σ : ESub) (t : term)
    (tyin : List (type × type)) (ilist : List (term × term)) :
    theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
      term_ok sig t ∧ unique_varnames t ∧
      EVERY (type_ok (tysof sig)) (MAP Prod.fst tyin) ∧
      (∀ s' s, MEM (s', s) ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧
                                          term_ok sig s' ∧
                                          VFREE_IN s (INST tyin t)) →
      ACONV (VSUBST (MAP (fun (s', s) => (esubst σ [] s', esubst_ty σ [] s)) ilist)
                    (INST (MAP (fun (ty, a) => (ty_esubst σ ty, a)) tyin)
                          (esubst σ [] t)))
            (esubst σ [] (VSUBST ilist (INST tyin t))) := by
  rintro ⟨h,g,p,u,k,f⟩
  have q := term_ok_INST sig _ _ ⟨p,k⟩
  have e := esubst_INST_comm sig axs tyin σ [] [] t ⟨h,k,g,p⟩
  apply ACONV_TRANS
  refine ⟨?_,esubst_VSUBST_comm sig axs σ ilist [] [] _ ⟨h,g,q,unique_varnames_no_var_collapse _ _
    (unique_varnames_INST _ _ ⟨term_ok_welltyped _ _ p,u⟩),f⟩⟩
  apply ACONV_VSUBST
  refine ⟨INST_WELLTYPED _ _ (esubst_welltyped sig axs σ _ _ ⟨h,p,g⟩),
    esubst_welltyped sig axs σ _ _ ⟨h,q,g⟩,?_,ACONV_SYM _ _ e⟩
  intro a b m
  obtain ⟨⟨v,j⟩,n,d⟩ := List.mem_map.mp m
  obtain ⟨x,w,rfl,r,s,_⟩ := f _ _ n
  cases d
  exact ⟨_,_,esubst_ty_var ..,esubst_has_type1 sig axs σ _ _ [] ⟨h,g,s,r⟩⟩

/- HOL4: ∀stps c.
    theory_ok (sig,axs) ∧
    c ∈ axs ∧
    no_var_collapse σ c ∧
    esubsts_ok sig σ ∧
    steps_ok sig stps ⇒
    ((esubst_sig σ sig, IMAGE (esubst σ []) axs), []) |-
      esubst σ [] (apply_steps stps c) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

theorem deriveSub {sig axs σ t l}
    (h : theory_ok (sig,axs)) (g : esubsts_ok sig σ) (f : valid sig l)
    (d : proves ((esubst_sig σ sig,IMAGE (esubst σ []) axs),[]) t) :
    proves ((esubst_sig σ sig,IMAGE (esubst σ []) axs),[])
      (VSUBST (MAP (fun (v,k) => (esubst σ [] v,esubst_ty σ [] k)) l) t) := by
  apply proves.INST (h := []) _ d
  intro k v m
  obtain ⟨⟨w,b⟩,n,e⟩ := List.mem_map.mp m
  obtain ⟨x,u,rfl,j,q⟩ := f _ _ n
  cases e
  exact ⟨_,_,esubst_ty_var ..,esubst_has_type1 sig axs σ _ _ [] ⟨h,g,q,j⟩,
    esubst_term_ok sig axs _ σ [] ⟨h,q,g⟩⟩

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem axiom_steps_derivable (sig : SIG) (axs : set term) (σ : ESub) :
    ∀ stps c,
        theory_ok (sig, axs) ∧ c ∈ axs ∧ no_var_collapse σ c ∧
        esubsts_ok sig σ ∧ steps_ok sig stps →
        proves ((esubst_sig σ sig, IMAGE (esubst σ []) axs), []) (esubst σ [] (apply_steps stps c)) := by
  rintro l c ⟨h,m,n,g,s⟩
  have p := (h.2.1 c m).1
  obtain ⟨r,i,f,e,u,a,b,k,_⟩ := apply_steps_3layer sig l c ⟨p,s⟩
  have vr : Aux.M24PartA.valid sig r := by
    intro j v d
    obtain ⟨_,_,_,rfl,rfl,q,_⟩ := a _ _ d
    exact ⟨_,_,rfl,.var,q⟩
  have vf : Aux.M24PartA.valid sig f := by
    intro j v d
    obtain ⟨_,_,z,t,q,_⟩ := b _ _ d
    exact ⟨_,_,z,t,q⟩
  have q := term_ok_VSUBST sig c r ⟨p,vr⟩
  have z := term_ok_VSUBST sig _ f ⟨term_ok_INST sig i _ ⟨q,k⟩,vf⟩
  have w := apply_steps_term_ok _ _ _ ⟨p,s⟩
  have base : proves ((esubst_sig σ sig,IMAGE (esubst σ []) axs),[]) (esubst σ [] c) :=
    .axioms (theory_ok_esubst_axs sig axs σ [] ⟨h,g⟩) ⟨c,rfl,m⟩
  have dr := proves_concl_ACONV _ _ _ ⟨Aux.M24PartA.deriveSub h g vr base,
    esubst_VSUBST_comm sig axs σ r [] [] c ⟨h,g,p,n,by
      intro v j d
      obtain ⟨_,_,_,rfl,rfl,q,m⟩ := a _ _ d
      exact ⟨_,_,rfl,.var,q,m⟩⟩,esubst_welltyped sig axs σ _ _ ⟨h,q,g⟩⟩
  let j := MAP (fun (v,a) => (ty_esubst σ v,a)) i
  have kj : EVERY (type_ok (esubst_sig σ sig).1) (MAP Prod.fst j) := by
    apply Aux.PartA.everyMem.mpr
    intro t mt
    obtain ⟨v,o,rfl⟩ := List.mem_map.mp mt
    obtain ⟨⟨b,a⟩,d,rfl⟩ := List.mem_map.mp o
    exact esubsts_ok_type_ok sig σ b ⟨g,Aux.PartA.everyMem.mp k _ (List.mem_map.mpr ⟨_,d,rfl⟩)⟩
  have di := proves.INST_TYPE (tyin := j) kj dr
  exact proves_concl_ACONV _ _ _ ⟨Aux.M24PartA.deriveSub h g vf di,ACONV_TRANS _ _ _
    ⟨esubst_INST_VSUBST_ACONV sig axs σ _ i f ⟨h,g,q,u,k,b⟩,
      esubst_ACONV sig axs σ [] [] _ _ ⟨h,g,z,w,ACONV_SYM _ _ e⟩⟩,
    esubst_welltyped sig axs σ _ _ ⟨h,w,g⟩⟩

/- HOL4: ∀stps.
    term_ok sig x ∧ term_ok sig y ∧ steps_ok sig stps ⇒
    apply_steps stps (Comb x y) =
    Comb (apply_steps stps x) (apply_steps stps y) -/
theorem apply_steps_comb (sig : SIG) (x y : term) :
    ∀ stps,
        term_ok sig x ∧ term_ok sig y ∧ steps_ok sig stps →
        apply_steps stps (Comb x y) =
        Comb (apply_steps stps x) (apply_steps stps y) := by
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    rintro ⟨p,q,h⟩
    cases a <;> rw [steps_ok] at h <;> rw [apply_steps,ih ⟨p,q,h.2⟩,apply_steps,apply_steps]
    · rw [VSUBST]
    · exact INST_COMB _ _ _ ⟨apply_steps_welltyped _ _ sig ⟨term_ok_welltyped _ _ p,h.2⟩,apply_steps_welltyped _ _ sig ⟨term_ok_welltyped _ _ q,h.2⟩⟩

/- HOL4: ∀stps n0 ty0 abs_bd.
    steps_ok sig stps ⇒ welltyped abs_bd ⇒
    ∃n2 ty2 bd2. apply_steps stps (Abs (Var n0 ty0) abs_bd) = Abs (Var n2 ty2) bd2 ∧
                  welltyped bd2 -/
theorem apply_steps_Abs (sig : SIG) :
    ∀ stps n0 ty0 abs_bd,
        steps_ok sig stps → welltyped abs_bd →
        ∃ n2 ty2 bd2, apply_steps stps (Abs (Var n0 ty0) abs_bd) = Abs (Var n2 ty2) bd2 ∧
                      welltyped bd2 := by
  intro l n u b h w
  have z : welltyped (Abs (Var n u) b) := ⟨_,.abs ((WELLTYPED _).mp w)⟩
  have a := apply_steps_welltyped l _ sig ⟨z,h⟩
  have f : ∃ v t, apply_steps l (Abs (Var n u) b) = Abs v t := by
    clear a
    induction l with
    | nil => exact ⟨_,_,rfl⟩
    | cons s l ih =>
      cases s with
      | VStep i =>
        rw [steps_ok] at h
        obtain ⟨v,t,e⟩ := ih h.2
        rw [apply_steps,e,VSUBST]
        split <;> exact ⟨_,_,rfl⟩
      | TStep i =>
        rw [steps_ok] at h
        obtain ⟨v,t,e⟩ := ih h.2
        have p := apply_steps_welltyped l _ sig ⟨z,h.2⟩
        rw [e] at p
        obtain ⟨r,k⟩ := IS_RESULT_IMP_Result _ (INST_CORE_NIL_IS_RESULT i _ p)
        rw [apply_steps,e,INST,k]
        rw [INST_CORE] at k
        dsimp only at k
        split at k
        · cases k; exact ⟨_,_,rfl⟩
        · rename_i hn
          split at k
          · rw [k] at hn; exact False.elim (hn trivial)
          · split at k
            · cases k; exact ⟨_,_,rfl⟩
            · rename_i ne; rw [k] at ne; exact False.elim (ne trivial)
  obtain ⟨v,t,e⟩ := f
  rw [e] at a
  obtain ⟨x,y,rfl,q⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp a
  exact ⟨_,_,_,e,q⟩

/- HOL4: ∀l x d1 d2. (∃v. MEM (v,x) l) ⇒ REV_ASSOCD x l d1 = REV_ASSOCD x l d2 -/
theorem REV_ASSOCD_default_eq {α β : Type} :
    ∀ (l : List (α × β)) x d1 d2, (∃ v, MEM (v, x) l) → REV_ASSOCD x l d1 = REV_ASSOCD x l d2 := by
  intro l x a b
  induction l with
  | nil => simp [MEM]
  | cons p l ih =>
    rcases p with ⟨v,k⟩
    by_cases h : k = x <;> simp [REV_ASSOCD,MEM,h] at ih ⊢ <;> grind

/- HOL4: welltyped bd ∧ welltyped v ∧ v has_type ty ∧
  (∀s s'. MEM (s',s) l ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty ∧ welltyped s') ∧
  VSUBST l (Abs (Var n ty) bd) = Abs (Var n' ty') bd' ⇒
  ACONV (VSUBST [(VSUBST l v, Var n' ty')] bd')
        (VSUBST l (VSUBST [(v, Var n ty)] bd)) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

theorem singleton {v u} (x : mlstring) (h : has_type v u) : vsubst_tys_ok [(v,Var x u)] := by
  intro k w m
  simp [MEM] at m
  obtain ⟨rfl,rfl⟩ := m
  exact ⟨_,_,rfl,h⟩

theorem absWT (x : mlstring) (u : type) {b} (w : welltyped b) :
    welltyped (Abs (Var x u) b) := ⟨_,.abs ((WELLTYPED _).mp w)⟩

theorem bodyWT {x u b} (w : welltyped (Abs (Var x u) b)) : welltyped b := by
  obtain ⟨_,_,_,h⟩ := (WELLTYPED_CLAUSES.2.2.2 ..).mp w
  exact h

theorem closedDb (b : term) : db_ok 0 (db b) := by
  have lift : ∀ t k v, db_ok k t → db_ok (k+1) (holSyntaxExtra.bind v k t) := by
    intro t
    induction t <;> simp [db_ok,holSyntaxExtra.bind] <;> intros <;> try split
    all_goals (try simp_all [db_ok]) <;> grind
  induction b <;> simp [db_ok,db, *]

theorem openBody {b v u} (x : mlstring) (w : welltyped b) (h : has_type v u) :
    db (VSUBST [(v,Var x u)] b) = unbind (db v) 0 (holSyntaxExtra.bind (x,u) 0 (db b)) := by
  have aux : ∀ t k, db_ok k t → unbind (db v) k (holSyntaxExtra.bind (x,u) k t) =
      dbVSUBST [(db v,dbVar x u)] t := by
    intro t
    induction t <;> simp [db_ok,holSyntaxExtra.bind,dbVSUBST,REV_ASSOCD,unbind] <;> intros <;> try split
    all_goals simp_all [unbind] <;> grind
  rw [dbSub w (singleton x h)]
  exact (aux _ _ (closedDb b)).symm

theorem unbindSub (l : List (term × term)) (v : dbterm_t) :
    ∀ t k, unbind (dbVSUBST (MAP D l) v) k (dbVSUBST (MAP D l) t) =
      dbVSUBST (MAP D l) (unbind v k t) := by
  have closed : ∀ t n k w, db_ok n t → n ≤ k → unbind w k t = t := by
    intro t
    induction t <;> simp [unbind,db_ok] <;> try grind
    intro n k w h e
    exact ‹∀ n k w, db_ok n _ → n ≤ k → unbind w k _ = _› _ _ w h (Nat.succ_le_succ e)
  intro t
  induction t with
  | dbVar x u =>
    intro k
    rw [unbind,dbVSUBST]
    rcases REV_ASSOCD_MEM (MAP D l) (dbVar x u) (dbVar x u) with m|e
    · obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_map.mp m
      rw [← (Prod.mk.inj h).1]
      exact closed _ 0 k _ (closedDb a) (Nat.zero_le _)
    · rw [e]; rfl
  | _ => simp [unbind,dbVSUBST, *] <;> intros <;> split <;> simp [dbVSUBST]

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem VSUBST_Abs_beta_ACONV (bd v : term) (ty : type) (l : List (term × term)) (n n' : mlstring)
    (ty' : type) (bd' : term) :
    welltyped bd ∧ welltyped v ∧ has_type v ty ∧
      (∀ s s', MEM (s', s) l → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ welltyped s') ∧
      VSUBST l (Abs (Var n ty) bd) = Abs (Var n' ty') bd' →
      ACONV (VSUBST [(VSUBST l v, Var n' ty')] bd')
            (VSUBST l (VSUBST [(v, Var n ty)] bd)) := by
  rintro ⟨w,_,h,f,e⟩
  have a : vsubst_tys_ok l := by
    intro k v m
    obtain ⟨_,_,d,q,_⟩ := f _ _ m
    exact ⟨_,_,d,q⟩
  have z := Aux.M24PartA.absWT n ty w
  have p := VSUBST_WELLTYPED _ () _ ⟨z,a⟩
  have d := Aux.M24PartA.dbSub z a
  rw [e] at p d
  simp only [db,typeof,dbVSUBST,dest_var,dbterm_t.dbAbs.injEq] at d
  obtain ⟨rfl,d⟩ := d
  have r := Aux.M24PartA.bodyWT p
  have s := vsubst_has_type _ _ _ ⟨h,a⟩
  have j := VSUBST_WELLTYPED _ () _ ⟨w,Aux.M24PartA.singleton n h⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨r,Aux.M24PartA.singleton n' s⟩,VSUBST_WELLTYPED _ () _ ⟨j,a⟩⟩).mpr
  rw [Aux.M24PartA.openBody n' r s,Aux.M24PartA.dbSub j a,Aux.M24PartA.openBody n w h,
    Aux.M24PartA.dbSub ⟨_,h⟩ a,d,Aux.M24PartA.unbindSub]

/- HOL4: ∀dbt v k. db_ok k dbt ⇒ db_ok (k+1) (bind v k dbt) -/
theorem db_ok_bind :
    ∀ dbt v k, db_ok k dbt → db_ok (k+1) (holSyntaxExtra.bind v k dbt) := by
  intro t v
  induction t <;> simp [db_ok,holSyntaxExtra.bind] <;> intros <;> try split
  all_goals (try simp_all [db_ok]) <;> grind

/- HOL4: ∀tm. db_ok 0 (db tm) -/
theorem db_ok_db :
    ∀ tm, db_ok 0 (db tm) := by
  intro t
  induction t <;> simp [db_ok,db, *]
  apply db_ok_bind
  assumption

/- HOL4: ∀dbt val x ty k. db_ok k dbt ⇒
    unbind val k (bind (x,ty) k dbt) = dbVSUBST [(val, dbVar x ty)] dbt -/
theorem unbind_bind :
    ∀ dbt val x ty k, db_ok k dbt →
        unbind val k (holSyntaxExtra.bind (x, ty) k dbt) = dbVSUBST [(val, dbVar x ty)] dbt := by
  intro t v x u
  induction t <;> simp [db_ok,holSyntaxExtra.bind,dbVSUBST,REV_ASSOCD,unbind] <;> intros <;> try split
  all_goals simp_all [unbind] <;> grind

/- HOL4: ∀dbt val k tyin.
    unbind (dbINST tyin val) k (dbINST tyin dbt) = dbINST tyin (unbind val k dbt) -/
theorem unbind_dbINST :
    ∀ dbt val k tyin,
        unbind (dbINST tyin val) k (dbINST tyin dbt) = dbINST tyin (unbind val k dbt) := by
  intro t
  induction t <;> simp [dbINST,unbind, *] <;> intros <;> split <;> simp [dbINST]

/- HOL4: ∀dbt val x ty. db_ok 0 dbt ⇒
    dbVSUBST [(val, dbVar x ty)] dbt = unbind val 0 (bind (x,ty) 0 dbt) -/
theorem unbind_bind_0 :
    ∀ dbt val x ty, db_ok 0 dbt →
        dbVSUBST [(val, dbVar x ty)] dbt = unbind val 0 (holSyntaxExtra.bind (x, ty) 0 dbt) := by
  exact fun t v x u h => (unbind_bind t v x u 0 h).symm

/- HOL4: welltyped bd ∧ welltyped v ∧ v has_type ty ∧
  INST tyin (Abs (Var n ty) bd) = Abs (Var n' ty') bd' ⇒
  ACONV (VSUBST [(INST tyin v, Var n' ty')] bd')
        (INST tyin (VSUBST [(v, Var n ty)] bd)) -/
theorem INST_Abs_beta_ACONV (bd v : term) (ty : type) (tyin : List (type × type)) (n n' : mlstring)
    (ty' : type) (bd' : term) :
    welltyped bd ∧ welltyped v ∧ has_type v ty ∧
      INST tyin (Abs (Var n ty) bd) = Abs (Var n' ty') bd' →
      ACONV (VSUBST [(INST tyin v, Var n' ty')] bd')
            (INST tyin (VSUBST [(v, Var n ty)] bd)) := by
  rintro ⟨w,wv,h,e⟩
  have z := Aux.M24PartA.absWT n ty w
  have p := INST_WELLTYPED _ tyin z
  have d := INST_dbINST _ tyin z
  rw [e] at p d
  simp only [db,typeof,dbINST,dest_var,dbterm_t.dbAbs.injEq] at d
  obtain ⟨rfl,d⟩ := d
  have r := Aux.M24PartA.bodyWT p
  have s := INST_HAS_TYPE v ty tyin _ ⟨h,rfl⟩
  have j := VSUBST_WELLTYPED _ () _ ⟨w,Aux.M24PartA.singleton n h⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨r,Aux.M24PartA.singleton n' s⟩,INST_WELLTYPED _ _ j⟩).mpr
  rw [Aux.M24PartA.openBody n' r s,INST_dbINST _ _ j,Aux.M24PartA.openBody n w h,
    INST_dbINST _ _ wv,d,unbind_dbINST]

/- HOL4: ∀stps x x1 ty ty1 t t1.
    steps_ok sig stps ∧ term_ok sig (Abs (Var x ty) t) ∧
    apply_steps stps (Abs (Var x ty) t) = Abs (Var x1 ty1) t1 ⇒
    apply_steps stps (Var x ty) has_type ty1 -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

def stepType : List subst_step → type → type
  | [], u => u
  | VStep _ :: l, u => stepType l u
  | TStep i :: l, u => TYPE_SUBST i (stepType l u)

theorem stepBinder {sig : SIG} {l x u b y v c}
    (p : term_ok sig (Abs (Var x u) b)) (s : steps_ok sig l)
    (e : apply_steps l (Abs (Var x u) b) = Abs (Var y v) c) : v = stepType l u := by
  obtain ⟨_,_,_,_,q⟩ := (term_ok_abs ..).mp p
  have w := term_ok_welltyped _ _ q
  induction l generalizing y v c with
  | nil => simpa [apply_steps,stepType] using (term.Var.inj (term.Abs.inj e).1).2.symm
  | cons a l ih =>
    cases a <;> rw [steps_ok] at s
    all_goals
      obtain ⟨n,t,r,d,j⟩ := apply_steps_Abs sig l x u b s.2 w
      have m := ih s.2 d
      rw [apply_steps,d] at e
    · rw [VSUBST] at e
      dsimp only [dest_var] at e
      split at e <;> cases e <;> exact m
    · rename_i i
      have f := INST_dbINST _ i (absWT n t j)
      rw [e] at f
      simp only [db,typeof,dbINST,dbterm_t.dbAbs.injEq] at f
      exact f.1.trans (congrArg (TYPE_SUBST i) m)

theorem stepTyped {sig : SIG} {l t u} (s : steps_ok sig l) (h : has_type t u) :
    has_type (apply_steps l t) (stepType l u) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    cases a <;> rw [steps_ok] at s
    · exact vsubst_has_type _ _ _ ⟨ih s.2,typed (s := sig) s.1⟩
    · exact INST_HAS_TYPE _ _ _ _ ⟨ih s.2,rfl⟩

theorem stepBeta {sig : SIG} {l x u b y v c t}
    (p : term_ok sig (Abs (Var x u) b)) (s : steps_ok sig l)
    (e : apply_steps l (Abs (Var x u) b) = Abs (Var y v) c) (ht : has_type t u) :
    ACONV (VSUBST [(apply_steps l t,Var y v)] c)
      (apply_steps l (VSUBST [(t,Var x u)] b)) := by
  obtain ⟨_,_,_,_,q⟩ := (term_ok_abs ..).mp p
  have w := term_ok_welltyped _ _ q
  have z := VSUBST_WELLTYPED _ () _ ⟨w,singleton x ht⟩
  induction l generalizing y v c with
  | nil =>
    rw [apply_steps] at e
    cases e
    exact ACONV_REFL _
  | cons a l ih =>
    cases a <;> rw [steps_ok] at s
    all_goals
      obtain ⟨n,r,d,j,k⟩ := apply_steps_Abs sig l x u b s.2 w
      have ht' := stepTyped s.2 ht
      rw [← stepBinder p s.2 j] at ht'
      have wt := VSUBST_WELLTYPED _ () _ ⟨k,singleton n ht'⟩
      have wz := apply_steps_welltyped _ _ _ ⟨z,s.2⟩
      rw [apply_steps,j] at e
      rw [apply_steps,apply_steps]
    · rename_i i
      have a := typed (s := sig) (l := i) s.1
      exact ACONV_TRANS _ _ _ ⟨VSUBST_Abs_beta_ACONV _ _ _ _ _ _ _ _
        ⟨k,⟨_,ht'⟩,ht',by
          intro k v m
          obtain ⟨_,_,d,r⟩ := a _ _ m
          exact ⟨_,_,d,r,_,r⟩,e⟩,ACONV_VSUBST _ _ _ ⟨wt,wz,a,ih s.2 j⟩⟩
    · exact ACONV_TRANS _ _ _ ⟨INST_Abs_beta_ACONV _ _ _ _ _ _ _ _ ⟨k,⟨_,ht'⟩,ht',e⟩,
        ACONV_INST _ _ _ ⟨wt,wz,ih s.2 j⟩⟩

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem apply_steps_Abs_has_type (sig : SIG) :
    ∀ stps x x1 ty ty1 t t1,
        steps_ok sig stps ∧ term_ok sig (Abs (Var x ty) t) ∧
        apply_steps stps (Abs (Var x ty) t) = Abs (Var x1 ty1) t1 →
        has_type (apply_steps stps (Var x ty)) ty1 := by
  rintro l x y u v b c ⟨s,p,e⟩
  rw [Aux.M24PartA.stepBinder p s e]
  exact Aux.M24PartA.stepTyped s .var

/- HOL4: ∀stps x ty t n2 ty2 bd2.
    term_ok sig (Abs (Var x ty) t) ∧ steps_ok sig stps ∧
    apply_steps stps (Abs (Var x ty) t) = Abs (Var n2 ty2) bd2 ⇒
    ACONV (VSUBST [(apply_steps stps (Var x ty), Var n2 ty2)] bd2)
          (apply_steps stps t) -/
theorem apply_steps_Abs_beta (sig : SIG) :
    ∀ stps x ty t n2 ty2 bd2,
        term_ok sig (Abs (Var x ty) t) ∧ steps_ok sig stps ∧
        apply_steps stps (Abs (Var x ty) t) = Abs (Var n2 ty2) bd2 →
        ACONV (VSUBST [(apply_steps stps (Var x ty), Var n2 ty2)] bd2)
              (apply_steps stps t) := by
  rintro l x u b y v c ⟨p,s,e⟩
  have a := Aux.M24PartA.stepBeta p s e (t := Var x u) .var
  obtain ⟨_,_,_,_,q⟩ := (term_ok_abs ..).mp p
  rwa [VSUBST_ID sig b _ ⟨q,by simp [MEM]⟩] at a

/- HOL4: db_esubst σ (dbAbs ty body) = dbAbs (ty_esubst σ ty) (db_esubst σ body) -/
theorem db_esubst_dbAbs (σ : ESub) (ty : type) (body : dbterm_t) :
    db_esubst σ (dbAbs ty body) = dbAbs (ty_esubst σ ty) (db_esubst σ body) := by
  rfl

/- HOL4: ∀dbt val k. unbind (db_esubst_ty σ val) k (db_esubst_ty σ dbt) =
              db_esubst_ty σ (unbind val k dbt) -/
theorem unbind_db_esubst_ty {α : Type} (σ : fmap mlstring (List mlstring × type) × α) :
    ∀ dbt val k, unbind (db_esubst_ty σ val) k (db_esubst_ty σ dbt) =
                  db_esubst_ty σ (unbind val k dbt) := by
  intro t
  induction t <;> simp [db_esubst_ty,unbind, *] <;> intros <;> split <;> simp [db_esubst_ty]

/- HOL4: ∀dbt n val k. db_ok n dbt ∧ k ≥ n ⇒ unbind val k dbt = dbt -/
theorem unbind_db_ok :
    ∀ dbt n val k, db_ok n dbt ∧ k ≥ n → unbind val k dbt = dbt := by
  intro t
  induction t <;> simp [unbind,db_ok] <;> grind

/- HOL4: ∀dbt n tyin. db_ok n dbt ⇒ db_ok n (dbINST tyin dbt) -/
theorem db_ok_dbINST :
    ∀ dbt n tyin, db_ok n dbt → db_ok n (dbINST tyin dbt) := by
  intro t
  induction t <;> simp [dbINST,db_ok] <;> grind

/- HOL4: ∀tm val k. unbind val k (db tm) = db tm -/
theorem unbind_dbtm :
    ∀ tm val k, unbind val k (db tm) = db tm := by
  exact fun t v k => unbind_db_ok _ 0 v k ⟨db_ok_db t,Nat.zero_le _⟩

/- HOL4: ∀tm val k tyin. unbind val k (dbINST tyin (db tm)) = dbINST tyin (db tm) -/
theorem unbind_dbINST_dbtm :
    ∀ tm val k tyin, unbind val k (dbINST tyin (db tm)) = dbINST tyin (db tm) := by
  exact fun t v k i => unbind_db_ok _ 0 v k ⟨db_ok_dbINST _ _ i (db_ok_db t),Nat.zero_le _⟩

/- HOL4: ∀dbt val k. unbind (db_esubst_tm σ val) k (db_esubst_tm σ dbt) =
              db_esubst_tm σ (unbind val k dbt) -/
theorem unbind_db_esubst_tm (σ : ESub) :
    ∀ dbt val k, unbind (db_esubst_tm σ val) k (db_esubst_tm σ dbt) =
                  db_esubst_tm σ (unbind val k dbt) := by
  intro t
  induction t with
  | dbConst x u =>
    intro v k
    rw [unbind,db_esubst_tm]
    split
    · rfl
    · split
      · rfl
      · exact unbind_dbINST_dbtm ..
  | _ => simp [db_esubst_tm,unbind, *] <;> intros <;> split <;> simp [db_esubst_tm]

/- HOL4: ∀dbt val k. unbind (db_esubst σ val) k (db_esubst σ dbt) =
              db_esubst σ (unbind val k dbt) -/
theorem unbind_db_esubst (σ : ESub) :
    ∀ dbt val k, unbind (db_esubst σ val) k (db_esubst σ dbt) =
                  db_esubst σ (unbind val k dbt) := by
  intros; rw [db_esubst,db_esubst,db_esubst,unbind_db_esubst_tm,unbind_db_esubst_ty]

/- HOL4: term_ok sig (Abs (Var n ty) bd) ∧
  theory_ok (sig,axs) ∧ esubsts_ok sig σ ∧
  term_ok sig v ∧ v has_type ty ∧
  esubst σ avds (Abs (Var n ty) bd) = Abs (Var n' (ty_esubst σ ty)) bd' ⇒
  ACONV (VSUBST [(esubst σ [] v, Var n' (ty_esubst σ ty))] bd')
        (esubst σ [] (VSUBST [(v, Var n ty)] bd)) -/
theorem esubst_Abs_beta_ACONV (sig : SIG) (n : mlstring) (ty : type) (bd : term) (axs : set term)
    (σ : ESub) (v : term) (avds : List mlstring) (n' : mlstring) (bd' : term) :
    term_ok sig (Abs (Var n ty) bd) ∧
      theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
      term_ok sig v ∧ has_type v ty ∧
      esubst σ avds (Abs (Var n ty) bd) = Abs (Var n' (ty_esubst σ ty)) bd' →
      ACONV (VSUBST [(esubst σ [] v, Var n' (ty_esubst σ ty))] bd')
            (esubst σ [] (VSUBST [(v, Var n ty)] bd)) := by
  rintro ⟨p,h,g,q,k,e⟩
  have d := db_esubst_thm sig σ _ avds ⟨g,p⟩
  have z := esubst_welltyped sig axs σ _ avds ⟨h,p,g⟩
  rw [e] at d z
  simp only [db,typeof,dest_var,db_esubst_dbAbs,dbterm_t.dbAbs.injEq,true_and] at d
  have r := Aux.M24PartA.bodyWT z
  have s := esubst_has_type1 sig axs σ v ty [] ⟨h,g,q,k⟩
  obtain ⟨_,_,_,_,b⟩ := (term_ok_abs ..).mp p
  have j := term_ok_VSUBST sig bd [(v,Var n ty)] ⟨b,by
    intro a w m
    simp [MEM] at m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨_,_,rfl,k,q⟩⟩
  apply (ACONV_db _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨r,Aux.M24PartA.singleton n' s⟩,esubst_welltyped sig axs σ _ _ ⟨h,j,g⟩⟩).mpr
  rw [Aux.M24PartA.openBody n' r s,db_esubst_thm sig σ _ [] ⟨g,j⟩,
    Aux.M24PartA.openBody n (term_ok_welltyped _ _ b) k,db_esubst_thm sig σ _ [] ⟨g,q⟩,d,unbind_db_esubst]

/- HOL4: ∀stps.
    term_ok sig t ∧
    theory_ok (sig,axs) ∧ esubsts_ok sig σ ∧
    type_ok (tysof sig) ty ∧ steps_ok sig stps ⇒
    ∃z ty' body.
      esubst σ avds (apply_steps stps (Abs (Var x ty) t)) = Abs (Var z ty') body ∧
      term_ok (esubst_sig σ sig) body ∧
      type_ok (tysof (esubst_sig σ sig)) ty' ∧
      esubst σ [] (apply_steps stps (Var x ty)) has_type ty' ∧
      ACONV (VSUBST [(esubst σ [] (apply_steps stps (Var x ty)), Var z ty')] body)
            (esubst σ [] (apply_steps stps t)) -/
theorem esubst_apply_steps_Abs (sig : SIG) (t : term) (axs : set term) (σ : ESub) (ty : type)
    (avds : List mlstring) (x : mlstring) :
    ∀ stps,
        term_ok sig t ∧
        theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
        type_ok (tysof sig) ty ∧ steps_ok sig stps →
        ∃ z ty' body,
          esubst σ avds (apply_steps stps (Abs (Var x ty) t)) = Abs (Var z ty') body ∧
          term_ok (esubst_sig σ sig) body ∧
          type_ok (tysof (esubst_sig σ sig)) ty' ∧
          has_type (esubst σ [] (apply_steps stps (Var x ty))) ty' ∧
          ACONV (VSUBST [(esubst σ [] (apply_steps stps (Var x ty)), Var z ty')] body)
                (esubst σ [] (apply_steps stps t)) := by
  rintro l ⟨q,h,g,k,s⟩
  have p : term_ok sig (Abs (Var x ty) t) := ⟨x,ty,rfl,k,q⟩
  obtain ⟨y,u,b,e,w⟩ := apply_steps_Abs sig l x ty t s (term_ok_welltyped _ _ q)
  have a := apply_steps_term_ok _ _ _ ⟨p,s⟩
  rw [e] at a
  obtain ⟨z,c,d,_,_,r⟩ := simple_esubst_Abs sig y u b axs σ avds ⟨a,h,g⟩
  have v := apply_steps_term_ok l (Var x ty) sig ⟨k,s⟩
  have j := apply_steps_Abs_has_type sig _ _ _ _ _ _ _ ⟨s,p,e⟩
  have ac := esubst_Abs_beta_ACONV sig y u b axs σ _ avds z c ⟨a,h,g,v,j,d⟩
  obtain ⟨_,_,m,o,bb⟩ := (term_ok_abs ..).mp a
  cases m
  refine ⟨z,_,c,by rw [e,d],r,esubsts_ok_type_ok sig σ u ⟨g,o⟩,
    esubst_has_type1 sig axs σ _ _ [] ⟨h,g,v,j⟩,ACONV_TRANS _ _ _ ⟨ac,?_⟩⟩
  apply esubst_ACONV sig axs σ
  refine ⟨h,g,term_ok_VSUBST _ _ _ ⟨bb,?_⟩,apply_steps_term_ok _ _ _ ⟨q,s⟩,
    apply_steps_Abs_beta sig _ _ _ _ _ _ _ ⟨p,s,e⟩⟩
  intro k w m
  simp [MEM] at m
  obtain ⟨rfl,rfl⟩ := m
  exact ⟨_,_,rfl,j,v⟩

/- HOL4: ∀sig axs h c.
     theory_ok (sig,axs) ∧
     ((sig, axs), h) |- c ⇒
     ∀σ steps.
       (∀ax. ax ∈ axs ⇒ no_var_collapse σ ax) ∧
       esubsts_ok sig σ ∧
       steps_ok sig steps ⇒
       ((esubst_sig σ sig, IMAGE (esubst σ []) axs),
        term_image (esubst σ []) (term_image (apply_steps steps) h))
       |- esubst σ (FLAT (MAP tm_names h)) (apply_steps steps c) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

def target (th : holSyntax.thy) (σ : ESub) : holSyntax.thy :=
  (esubst_sig σ th.1, IMAGE (esubst σ []) th.2)

def trans (σ : ESub) (l : List subst_step) (t : term) := esubst σ [] (apply_steps l t)

def ready (th : holSyntax.thy) (σ : ESub) (l : List subst_step) :=
  theory_ok th ∧ esubsts_ok th.1 σ ∧ steps_ok th.1 l

def ok (th : holSyntax.thy) (t : term) := term_ok th.1 t
def truth (th : holSyntax.thy) (t : term) := ok th t ∧ has_type t holSyntax.Bool

variable {th : holSyntax.thy} {σ : ESub} {l : List subst_step} {a b c : term} {h j : List term}

theorem conclusion (d : proves (th,h) c) : ok th c := (proves_term_ok _ _ d).2.1.1

theorem parts (d : proves (th,h) (equation a b)) : ok th a ∧ ok th b := by
  obtain ⟨p,q,_⟩ := (term_ok_equation _ _ _ (holSyntaxExtra.proves_theory_ok _ _ d).2.2).mp (conclusion d)
  exact ⟨p,q⟩

theorem targetOk (r : ready th σ l) : theory_ok (target th σ) :=
  theory_ok_esubst_axs _ _ _ _ ⟨r.1,r.2.1⟩

theorem transOk (r : ready th σ l) (p : ok th a) : ok (target th σ) (trans σ l a) :=
  esubst_term_ok th.1 th.2 _ _ _ ⟨r.1,apply_steps_term_ok _ _ _ ⟨p,r.2.2⟩,r.2.1⟩

theorem transWT (r : ready th σ l) (p : ok th a) : welltyped (trans σ l a) :=
  term_ok_welltyped _ _ (transOk r p)

theorem transTruth (r : ready th σ l) (p : truth th a) : truth (target th σ) (trans σ l a) :=
  ⟨transOk r p.1,esubst_has_type_bool th.1 σ th.2 [] _
    ⟨apply_steps_has_type_Bool _ _ _ ⟨p.2,r.2.2⟩,r.2.1,r.1,apply_steps_term_ok _ _ _ ⟨p.1,r.2.2⟩⟩⟩

theorem transEq (r : ready th σ l) (p : ok th a) (q : ok th b) :
    trans σ l (equation a b) = equation (trans σ l a) (trans σ l b) := by
  unfold trans
  rw [apply_steps_equation th.1 _ _ _ ⟨p,q,r.2.2⟩,esubst_equation th.1 _ _ _ _
    ⟨r.2.1,apply_steps_term_ok _ _ _ ⟨p,r.2.2⟩,apply_steps_term_ok _ _ _ ⟨q,r.2.2⟩,r.1.2.2⟩]

theorem transComb (r : ready th σ l) (p : ok th a) (q : ok th b) :
    trans σ l (Comb a b) = Comb (trans σ l a) (trans σ l b) := by
  unfold trans
  rw [apply_steps_comb th.1 _ _ _ ⟨p,q,r.2.2⟩,esubst_comb th.1 _ _ _ _
    ⟨r.2.1,apply_steps_term_ok _ _ _ ⟨p,r.2.2⟩,apply_steps_term_ok _ _ _ ⟨q,r.2.2⟩⟩]

theorem stepConv {s : SIG} (f : steps_ok s l) (p : welltyped a) (q : welltyped b) (e : ACONV a b) :
    ACONV (apply_steps l a) (apply_steps l b) := by
  induction l with
  | nil => exact e
  | cons x l ih =>
    cases x <;> rw [steps_ok] at f <;> rw [apply_steps,apply_steps]
    · exact ACONV_VSUBST _ _ _ ⟨apply_steps_welltyped _ _ s ⟨p,f.2⟩,apply_steps_welltyped _ _ s ⟨q,f.2⟩,
        typed (s := s) f.1,ih f.2⟩
    · exact ACONV_INST _ _ _ ⟨apply_steps_welltyped _ _ s ⟨p,f.2⟩,apply_steps_welltyped _ _ s ⟨q,f.2⟩,ih f.2⟩

theorem transConv (r : ready th σ l) (p : ok th a) (q : ok th b) (e : ACONV a b) :
    ACONV (trans σ l a) (trans σ l b) :=
  esubst_ACONV th.1 th.2 σ [] [] _ _ ⟨r.1,r.2.1,apply_steps_term_ok _ _ _ ⟨p,r.2.2⟩,
    apply_steps_term_ok _ _ _ ⟨q,r.2.2⟩,stepConv r.2.2 (term_ok_welltyped _ _ p) (term_ok_welltyped _ _ q) e⟩

def covers (f : term → term) (j h : List term) :=
  ∀ x, MEM x j → ∃ y, MEM y h ∧ ACONV x (f y)

theorem moveProof (r : ready th σ l) (d : proves (th,h) c)
    (p : proves (target th σ,j) (trans σ l c)) (m : covers (trans σ l) j h) :
    proves (target th σ,term_image (trans σ l) h) (trans σ l c) := by
  have z := (proves_term_ok _ _ d).1
  apply proves_ACONV_lemma _ _ _ [] j
  refine ⟨p,hypset_ok_term_image _ _ z,Aux.PartA.everyMem.mpr ?_,Aux.PartA.everyMem.mpr ?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := m x hx
    obtain ⟨w,hw,b⟩ := MEM_term_image _ (trans σ l) _ ⟨hy,z⟩
    exact Aux.PartA.existsMem.mpr ⟨_,hw,ACONV_TRANS _ _ _ ⟨e,b⟩⟩
  · intro v n
    obtain ⟨y,hy,rfl⟩ := MEM_term_image_imp _ _ _ n
    exact transTruth r (Aux.PartA.everyMem.mp (proves_term_ok _ _ d).2.2 _ hy)

theorem unionCover (r : ready th σ l) {h' j' : List term}
    (d : proves (th,term_union h j) c) (ph : hypset_ok h) (pj : hypset_ok j)
    (oh : ∀ x, MEM x h → ok th x) (oj : ∀ x, MEM x j → ok th x)
    (mh : covers (trans σ l) h' h) (mj : covers (trans σ l) j' j) :
    covers (trans σ l) (term_union h' j') (term_union h j) := by
  intro x m
  have y : ∃ y, (MEM y h ∨ MEM y j) ∧ ACONV x (trans σ l y) := by
    rcases MEM_term_union_imp _ _ _ m with n|n
    · obtain ⟨v,t,e⟩ := mh _ n
      exact ⟨v,.inl t,e⟩
    · obtain ⟨v,t,e⟩ := mj _ n
      exact ⟨v,.inr t,e⟩
  obtain ⟨y,q,e⟩ := y
  obtain ⟨z,b,g⟩ := MEM_term_union _ _ _ ⟨ph,pj,q⟩
  have pz := (Aux.PartA.everyMem.mp (proves_term_ok _ _ d).2.2 _ b).1
  exact ⟨_,b,ACONV_TRANS _ _ _ ⟨e,transConv r (q.elim (oh y) (oj y)) pz g⟩⟩

theorem imageCover (f : term → term) (h : List term) : covers f (term_image f h) h := by
  intro x m
  obtain ⟨y,n,rfl⟩ := MEM_term_image_imp _ _ _ m
  exact ⟨_,n,ACONV_REFL _⟩

theorem hypOk (d : proves (th,h) c) : ∀ x, MEM x h → ok th x :=
  fun _ m => (Aux.PartA.everyMem.mp (proves_term_ok _ _ d).2.2 _ m).1

theorem removeCover (r : ready th σ l) (d : proves (th,h) c) (p : ok th a) :
    covers (trans σ l) (term_remove (trans σ l a) (term_image (trans σ l) h)) (term_remove a h) := by
  intro x m
  have z := (proves_term_ok _ _ d).1
  obtain ⟨n,e⟩ := MEM_term_remove_imp _ _ _ m
  obtain ⟨y,b,rfl⟩ := MEM_term_image_imp _ _ _ n
  exact ⟨_,MEM_term_remove h a y ⟨b,fun g => e (hypset_ok_term_image _ _ z) (transConv r p (hypOk d _ b) g),z⟩,ACONV_REFL _⟩

theorem freshSteps (l : List subst_step) :
    ∃ ns : List mlstring, ∀ z, z ∉ ns → ∀ u, apply_steps l (Var z u) = Var z (stepType l u) := by
  induction l with
  | nil => exact ⟨[],fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ns,f⟩ := ih
    cases a with
    | TStep i => exact ⟨ns,fun z n u => by rw [apply_steps,f z n,instVar]; rfl⟩
    | VStep i =>
      refine ⟨ns ++ i.flatMap (fun p => tm_names p.2),?_⟩
      intro z n u
      rw [apply_steps,f z (fun m => n (List.mem_append_left _ m)),VSUBST]
      apply REV_ASSOCD_EQ_DEFAULT_i
      exact fun v => .inl fun m => n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self ..⟩))

theorem singleValid {s : SIG} {t u} (x : mlstring) (p : term_ok s t) (q : has_type t u) :
    valid s [(t,Var x u)] := by
  intro k v m
  simp [MEM] at m
  obtain ⟨rfl,rfl⟩ := m
  exact ⟨_,_,rfl,q,p⟩

theorem transAbs (r : ready th σ l) {x u t z} (p : ok th t) (k : type_ok th.1.1 u)
    (f : apply_steps l (Var z u) = Var z (stepType l u))
    (n : z ∉ tm_names (trans σ l (Abs (Var x u) t))) :
    ACONV (trans σ l (Abs (Var x u) t))
      (Abs (Var z (ty_esubst σ (stepType l u))) (trans σ l (VSUBST [(Var z u,Var x u)] t))) := by
  obtain ⟨h,g,s⟩ := r
  have pa : term_ok th.1 (Abs (Var x u) t) := ⟨_,_,rfl,k,p⟩
  obtain ⟨y,v,b,e,w⟩ := apply_steps_Abs th.1 l x u t s (term_ok_welltyped _ _ p)
  have eq := stepBinder pa s e
  subst v
  have a := apply_steps_term_ok _ _ _ ⟨pa,s⟩
  rw [e] at a
  obtain ⟨j,c,d,_,_,q⟩ := simple_esubst_Abs th.1 y _ b th.2 σ [] ⟨a,h,g⟩
  have pj := esubst_term_ok th.1 th.2 _ σ [] ⟨h,a,g⟩
  rw [d] at pj
  have pv := apply_steps_term_ok l (Var z u) th.1 ⟨k,s⟩
  have ht := stepTyped s (t := Var z u) .var
  have ac := esubst_Abs_beta_ACONV th.1 y _ b th.2 σ _ [] j c ⟨a,h,g,pv,ht,d⟩
  have beta := stepBeta pa s e (t := Var z u) .var
  obtain ⟨_,_,_,_,pb⟩ := (term_ok_abs ..).mp a
  have pr := term_ok_VSUBST _ _ _ ⟨pb,singleValid y pv ht⟩
  have pt := apply_steps_term_ok l _ th.1 ⟨term_ok_vsubst_variant th.1 t z x u ⟨p,k⟩,s⟩
  have m := ACONV_TRANS _ _ _ ⟨ac,esubst_ACONV th.1 th.2 σ [] [] _ _ ⟨h,g,pr,pt,beta⟩⟩
  rw [f,esubst_var] at m
  unfold trans at n ⊢
  rw [e,d] at n ⊢
  exact ACONV_TRANS _ _ _ ⟨replace_binder_ACONV _ _ _ z _ ⟨pj,fun o =>
    n (List.mem_append_right _ (VFREE_IN_tm_names _ _ _ o))⟩,
    ACONV_ABS _ _ _ _ ⟨VSUBST_WELLTYPED _ () _ ⟨term_ok_welltyped _ _ q,singleton _ .var⟩,
      esubst_welltyped th.1 th.2 σ _ _ ⟨h,pt,g⟩,m⟩⟩

theorem betaRule (r : ready th σ l) {x u t} (p : ok th t) (k : type_ok th.1.1 u) :
    proves (target th σ,[]) (trans σ l (equation (Comb (Abs (Var x u) t) (Var x u)) t)) := by
  have a : ok th (Abs (Var x u) t) := ⟨_,_,rfl,k,p⟩
  have v : ok th (Var x u) := k
  have b : ok th (Comb (Abs (Var x u) t) (Var x u)) :=
    ⟨a,v,_,.comb (.abs ((WELLTYPED _).mp (term_ok_welltyped _ _ p))) .var⟩
  have wb := transWT r b
  rw [transEq r b p,transComb r a v]
  rw [transComb r a v] at wb
  have pv := transOk r v
  obtain ⟨z,w,c,e,q,j,d,m⟩ := esubst_apply_steps_Abs th.1 t th.2 σ u [] x l ⟨p,r.1,r.2.1,k,r.2.2⟩
  change trans σ l (Abs (Var x u) t) = _ at e
  rw [e] at wb ⊢
  let i := [(trans σ l (Var x u),Var z w)]
  have vi : valid (target th σ).1 i := singleValid z pv d
  have base := proves.BETA (x := z) (ty := w) (t := c) (targetOk r) j q
  have sub := proves.INST (ilist := i) vi base
  have pc : term_ok (target th σ).1 (Abs (Var z w) c) := ⟨_,_,rfl,j,q⟩
  have comb : term_ok (target th σ).1 (Comb (Abs (Var z w) c) (Var z w)) :=
    ⟨pc,j,_,.comb (.abs ((WELLTYPED _).mp (term_ok_welltyped _ _ q))) .var⟩
  rw [VSUBST_equation _ _ _ _ ⟨comb,typed vi⟩,VSUBST] at sub
  unfold i at sub
  rw [VSUBST_NOT_FREE_VAR _ _ _ _ _ ⟨pc,by simp [VFREE_IN]⟩,VSUBST_sing_var,if_pos rfl] at sub
  have wt := transWT r p
  have wc := term_ok_welltyped _ _ (term_ok_VSUBST _ _ _ ⟨q,vi⟩)
  have eq := ACONV_equation _ _ _ _ ⟨wb,wb,wc,wt,ACONV_REFL _,m⟩
  have out := transWT r (show ok th (equation (Comb (Abs (Var x u) t) (Var x u)) t) from
    conclusion (proves.BETA (th := th) (x := x) r.1 k p))
  rw [transEq r b p,transComb r a v,e] at out
  exact proves_concl_ACONV _ _ _ ⟨sub,eq,out⟩

def transport (pair : holSyntax.thy × List term) (c : term) (σ : ESub) :=
  ∀ l, ready pair.1 σ l → (∀ x, x ∈ pair.1.2 → no_var_collapse σ x) →
    proves (target pair.1 σ,term_image (trans σ l) pair.2) (trans σ l c)

theorem absRule {x u} (d : proves (th,h) (equation a b)) (ih : transport (th,h) (equation a b) σ)
    (m : ¬ EXISTS (VFREE_IN (Var x u)) h) (k : type_ok th.1.1 u) :
    transport (th,h) (equation (Abs (Var x u) a) (Abs (Var x u) b)) σ := by
  intro l r collapse
  change ready th σ l at r
  obtain ⟨p,q⟩ := parts d
  let A := Abs (Var x u) a
  let B := Abs (Var x u) b
  have pa : ok th A := ⟨_,_,rfl,k,p⟩
  have pb : ok th B := ⟨_,_,rfl,k,q⟩
  let H := term_image (trans σ l) h
  obtain ⟨ns,fr⟩ := freshSteps l
  let names := ns ++ tm_names (trans σ l A) ++ tm_names (trans σ l B) ++ H.flatMap tm_names
  let z := nvar_aux names x
  have fresh : z ∉ names := nvar_aux_never_mem _ _
  simp only [names,List.mem_append,not_or] at fresh
  let i := [(Var z u,Var x u)]
  let l' := l ++ [VStep i]
  have f := fr z fresh.1.1.1 u
  have vi : valid th.1 i := singleValid x k .var
  have s : steps_ok th.1 l' := (steps_ok_append ..).mpr ⟨r.2.2,vi,trivial⟩
  have eq : ∀ t, trans σ l' t = trans σ l (VSUBST i t) := by
    intro t; unfold trans l'; rw [apply_steps_append]; rfl
  have e := ih l' ⟨r.1,r.2.1,s⟩ collapse
  change proves (target th σ,term_image (trans σ l') h) (trans σ l' (equation a b)) at e
  rw [transEq (show ready th σ l' from ⟨r.1,r.2.1,s⟩) p q,eq a,eq b] at e
  have eh : ∀ j : List term, (∀ t, MEM t j → MEM t h) →
      term_image (trans σ l') j = term_image (trans σ l) j := by
    intro j
    induction j with
    | nil => intro; rfl
    | cons t j hj =>
      intro sub
      have mt := sub t (.head _)
      have no : ¬ VFREE_IN (Var x u) t := fun o => m (Aux.PartA.existsMem.mpr ⟨_,mt,o⟩)
      rw [term_image,term_image,hj (fun _ g => sub _ (.tail _ g)),eq]
      rw [show VSUBST i t = t from VSUBST_NOT_FREE_VAR th.1 t x u _ ⟨hypOk d _ mt,no⟩]
  rw [eh h (fun _ h => h)] at e
  have ha := transAbs r p k f fresh.1.1.2
  have hb := transAbs r q k f fresh.1.2
  let v := ty_esubst σ (stepType l u)
  have pv := transOk r (show ok th (Var z u) from k)
  unfold ok trans at pv
  rw [f,esubst_var] at pv
  have nv : ¬ EXISTS (VFREE_IN (Var z v)) H := by
    intro hx
    obtain ⟨t,j,g⟩ := Aux.PartA.existsMem.mp hx
    exact fresh.2 (List.mem_flatMap.mpr ⟨_,j,VFREE_IN_tm_names _ _ _ g⟩)
  have da := proves.ABS nv pv e
  obtain ⟨oa,ob⟩ := parts da
  have wt := transWT r (conclusion (proves.ABS m k d))
  rw [transEq r pa pb] at wt
  change proves (target th σ,H) (trans σ l (equation A B))
  rw [transEq r pa pb]
  exact proves_concl_ACONV _ _ _ ⟨da,ACONV_equation _ _ _ _
    ⟨term_ok_welltyped _ _ oa,transWT r pa,term_ok_welltyped _ _ ob,transWT r pb,
      ACONV_SYM _ _ ha,ACONV_SYM _ _ hb⟩,wt⟩

theorem transportStep {step : subst_step} {f : term → term}
    (s : steps_ok th.1 [step]) (e : ∀ t, apply_steps [step] t = f t)
    (d : proves (th,h) c) (df : proves (th,term_image f h) (f c))
    (ih : transport (th,h) c σ) : transport (th,term_image f h) (f c) σ := by
  intro l r collapse
  change ready th σ l at r
  have sk := (steps_ok_append ..).mpr ⟨r.2.2,s⟩
  have a := ih _ ⟨r.1,r.2.1,sk⟩ collapse
  have eq : ∀ t, trans σ (l ++ [step]) t = trans σ l (f t) := by
    intro t; unfold trans; rw [apply_steps_append,e]
  rw [eq c] at a
  apply moveProof r df a
  intro x m
  obtain ⟨y,n,rfl⟩ := MEM_term_image_imp _ _ _ m
  obtain ⟨z,b,g⟩ := MEM_term_image _ f y ⟨n,(proves_term_ok _ _ d).1⟩
  rw [eq]
  have py : ok th (f y) := by rw [← e]; exact apply_steps_term_ok _ _ _ ⟨hypOk d _ n,s⟩
  exact ⟨_,b,transConv r py (hypOk df _ b) g⟩

theorem transportAll (σ : ESub) {pair : holSyntax.thy × List term} (d : proves pair c) :
    transport pair c σ := by
  induction d with
  | ABS n k d ih => exact absRule d ih n k
  | @INST i th h t f d ih =>
    exact transportStep (step := VStep i) ⟨f,trivial⟩ (fun _ => rfl) d (.INST f d) ih
  | @INST_TYPE i th h t f d ih =>
    exact transportStep (step := TStep i) ⟨f,trivial⟩ (fun _ => rfl) d (.INST_TYPE f d) ih
  | @BETA th u t x h k p =>
    intro l r _
    exact betaRule (th := th) (x := x) (u := u) (t := t) r p k
  | @ASSUME th a h k p =>
    intro l r _
    change ready th σ l at r
    obtain ⟨q,v⟩ := transTruth r (a := a) ⟨p,k⟩
    change proves (_,term_image _ [a]) _
    rw [term_image_sing]
    exact .ASSUME (targetOk r) v q
  | @REFL th a h p =>
    intro l r _
    change ready th σ l at r
    rw [transEq r (a := a) (b := a) p p]
    exact .REFL (targetOk r) (transOk r p)
  | @axioms th c h m =>
    intro l r k
    exact axiom_steps_derivable th.1 th.2 σ l c ⟨h,m,k c m,r.2.1,r.2.2⟩
  | @EQ_MP th h j a b c d e g ih ij =>
    intro l r k
    change ready th σ l at r
    obtain ⟨p,q⟩ := parts d
    have ha := ih l r k
    rw [transEq r p q] at ha
    exact moveProof r (.EQ_MP d e g)
      (.EQ_MP ha (ij l r k) (transConv r p (conclusion e) g))
      (unionCover r (.EQ_MP d e g) (proves_term_ok _ _ d).1 (proves_term_ok _ _ e).1
        (hypOk d) (hypOk e) (imageCover _ _) (imageCover _ _))
  | @DEDUCT_ANTISYM th h j a b d e ih ij =>
    intro l r k
    change ready th σ l at r
    have p := conclusion d
    have q := conclusion e
    have z := proves.DEDUCT_ANTISYM d e
    apply moveProof r z (j := term_union
      (term_remove (trans σ l b) (term_image (trans σ l) h))
      (term_remove (trans σ l a) (term_image (trans σ l) j)))
    · rw [transEq r p q]
      exact .DEDUCT_ANTISYM (ih l r k) (ij l r k)
    · exact unionCover r z (hypset_ok_term_remove _ (proves_term_ok _ _ d).1 _)
        (hypset_ok_term_remove _ (proves_term_ok _ _ e).1 _)
        (fun _ m => hypOk d _ (MEM_term_remove_imp _ _ _ m).1)
        (fun _ m => hypOk e _ (MEM_term_remove_imp _ _ _ m).1)
        (removeCover r d q) (removeCover r e p)
  | @MK_COMB th h j a b c f d e w ih ij =>
    intro l r k
    change ready th σ l at r
    obtain ⟨pa,pb⟩ := parts d
    obtain ⟨pc,pf⟩ := parts e
    have z := proves.MK_COMB d e w
    obtain ⟨p,q⟩ := parts z
    have ha := ih l r k
    have hb := ij l r k
    rw [transEq r pa pb] at ha
    rw [transEq r pc pf] at hb
    have wt := transWT r p
    rw [transComb r pa pc] at wt
    apply moveProof r z (j := term_union (term_image (trans σ l) h) (term_image (trans σ l) j))
    · rw [transEq r p q,transComb r pa pc,transComb r pb pf]
      exact .MK_COMB ha hb wt
    · exact unionCover r z (proves_term_ok _ _ d).1 (proves_term_ok _ _ e).1
        (hypOk d) (hypOk e) (imageCover _ _) (imageCover _ _)

theorem nested (r : ready th σ l) (d : proves (th,h) c)
    (k : ∀ t, t ∈ th.2 → no_var_collapse σ t) (ns : List mlstring) :
    proves (target th σ, term_image (esubst σ []) (term_image (apply_steps l) h))
      (esubst σ ns (apply_steps l c)) := by
  have p := apply_steps_term_ok l c th.1 ⟨conclusion d,r.2.2⟩
  have z := (proves_term_ok _ _ d).1
  have j := hypset_ok_term_image _ (apply_steps l) z
  refine proves_ACONV _ _ _ _ _ ⟨transportAll σ d l r k,
    esubst_welltyped th.1 th.2 σ _ _ ⟨r.1,p,r.2.1⟩,
    ACONV_esubst_env th.1 σ _ th.2 [] ns ⟨r.2.1,p,r.1⟩,hypset_ok_term_image _ _ j,
    Aux.PartA.everyMem.mpr ?_,Aux.PartA.everyMem.mpr ?_⟩
  · intro t m
    obtain ⟨a,b,rfl⟩ := MEM_term_image_imp _ _ _ m
    obtain ⟨v,n,e⟩ := MEM_term_image h (apply_steps l) a ⟨b,z⟩
    obtain ⟨y,f,g⟩ := MEM_term_image _ (esubst σ []) v ⟨n,j⟩
    obtain ⟨w,o,rfl⟩ := MEM_term_image_imp _ _ _ n
    exact Aux.PartA.existsMem.mpr ⟨_,f,ACONV_TRANS _ _ _ ⟨esubst_ACONV th.1 th.2 σ [] [] _ _
      ⟨r.1,r.2.1,apply_steps_term_ok _ _ _ ⟨hypOk d _ b,r.2.2⟩,
        apply_steps_term_ok _ _ _ ⟨hypOk d _ o,r.2.2⟩,e⟩,g⟩⟩
  · intro t m
    obtain ⟨x,b,rfl⟩ := MEM_term_image_imp _ _ _ m
    obtain ⟨y,o,rfl⟩ := MEM_term_image_imp _ _ _ b
    exact transTruth r (Aux.PartA.everyMem.mp (proves_term_ok _ _ d).2.2 _ o)

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem proves_substitutable_aux :
    ∀ sig axs h c,
        theory_ok (sig, axs) ∧ proves ((sig, axs), h) c →
        ∀ σ steps,
          (∀ ax, ax ∈ axs → no_var_collapse σ ax) ∧ esubsts_ok sig σ ∧ steps_ok sig steps →
          proves ((esubst_sig σ sig, IMAGE (esubst σ []) axs),
                  term_image (esubst σ []) (term_image (apply_steps steps) h))
                 (esubst σ (FLAT (MAP tm_names h)) (apply_steps steps c)) := by
  rintro sig axs h c ⟨p,d⟩ σ l ⟨k,g,s⟩
  exact Aux.M24PartA.nested ⟨p,g,s⟩ d k _

/- HOL4: ∀thy h σ avds1 avds2 c.
    theory_ok (sig, axs) ∧
    esubsts_ok sig σ ∧
    term_ok sig c ∧
    ((sig, axs), h) |- esubst σ avds1 c ⇒
    ((sig, axs), h) |- esubst σ avds2 c -/
theorem proves_esubst_avds {α : Type} [Nonempty α] (sig : SIG) (axs : set term) :
    ∀ (thy : α) h σ avds1 avds2 c,
        theory_ok (sig, axs) ∧
        esubsts_ok sig σ ∧
        term_ok sig c ∧
        proves ((sig, axs), h) (esubst σ avds1 c) →
        proves ((sig, axs), h) (esubst σ avds2 c) := by
  rintro _ h σ a b t ⟨p,g,q,f⟩
  exact proves_concl_ACONV _ _ _ ⟨f,ACONV_esubst_env sig σ t axs a b ⟨g,q,p⟩,esubst_welltyped sig axs σ t b ⟨p,q,g⟩⟩

/- HOL4: ∀dbt z ty k.
    ¬dbVFREE_IN (dbVar z ty) dbt ⇒
    bind (z, ty) k (unbind (dbVar z ty) k dbt) = dbt -/
theorem bind_unbind_fresh :
    ∀ dbt z ty k,
        ¬ dbVFREE_IN (dbVar z ty) dbt →
        holSyntaxExtra.bind (z, ty) k (unbind (dbVar z ty) k dbt) = dbt := by
  intro t z u
  induction t <;> simp [dbVFREE_IN,unbind,holSyntaxExtra.bind] <;> intros <;> try split
  all_goals simp_all [holSyntaxExtra.bind] <;> grind

/- HOL4: ∀dbt z ty k tyin.
    (∀ty'. dbVFREE_IN (dbVar z ty') dbt ⇒ ty' = ty) ⇒
    dbINST tyin (bind (z, ty) k dbt) =
    bind (z, TYPE_SUBST tyin ty) k (dbINST tyin dbt) -/
theorem dbINST_bind_commute :
    ∀ dbt z ty k tyin,
        (∀ ty', dbVFREE_IN (dbVar z ty') dbt → ty' = ty) →
        dbINST tyin (holSyntaxExtra.bind (z, ty) k dbt) =
        holSyntaxExtra.bind (z, TYPE_SUBST tyin ty) k (dbINST tyin dbt) := by
  intro t z u
  induction t <;> simp [dbVFREE_IN,dbINST,holSyntaxExtra.bind] <;> intros <;> try split
  all_goals simp_all [dbINST] <;> grind

/- HOL4: ∀stps x ty t z.
    term_ok sig t ∧ steps_ok sig stps ∧
    ¬MEM z (tm_names (Abs (Var x ty) t)) ∧
    type_ok (tysof sig) ty ∧
    EVERY (λstep. case step of
        [HOL4 proof text removed]
      | TStep _ => T) stps ⇒
    ∃ty2.
      ACONV (apply_steps stps (Abs (Var x ty) t))
            (Abs (Var z ty2) (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t))) ∧
      welltyped (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t)) ∧
      (∀ty'. VFREE_IN (Var z ty')
                      (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t)) ⇒
             ty' = ty2) -/
end littleTheoriesSyntaxOldSystem

namespace Aux.M24PartA
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax littleTheoriesSyntaxOldSystem

def avoids (z : mlstring) (l : List subst_step) :=
  EVERY (fun step => match step with
    | VStep i => EVERY (fun (v,k) => ¬ MEM z (tm_names v ++ tm_names k)) i
    | TStep _ => True) l

theorem stepFresh {sig : SIG} {l z} (s : steps_ok sig l) (f : avoids z l) (u : type) :
    apply_steps l (Var z u) = Var z (stepType l u) ∧
    ∀ t, welltyped t → ∀ v, VFREE_IN (Var z v) (apply_steps l t) →
      ∃ a, VFREE_IN (Var z a) t ∧ v = stepType l a := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ _ m => ⟨_,m,rfl⟩⟩
  | cons a l ih =>
    cases a with
    | TStep i =>
      rw [steps_ok] at s
      obtain ⟨d,h⟩ := ih s.2 f.2
      refine ⟨by rw [apply_steps,d,instVar]; rfl,?_⟩
      intro t w v m
      have wt := apply_steps_welltyped l t sig ⟨w,s.2⟩
      rw [apply_steps,← dbVFREE_IN_VFREE_IN _ _ (INST_WELLTYPED _ _ wt),INST_dbINST _ _ wt,db,dbVFREE_IN_dbINST] at m
      obtain ⟨b,j,rfl⟩ := m
      obtain ⟨a,q,rfl⟩ := h t w b ((dbVFREE_IN_VFREE_IN _ _ wt).mp j)
      exact ⟨_,q,rfl⟩
    | VStep i =>
      rw [steps_ok] at s
      obtain ⟨d,h⟩ := ih s.2 f.2
      have ne : ∀ a b, MEM (a,b) i → ¬ MEM z (tm_names a ++ tm_names b) :=
        fun a b m => Aux.PartA.everyMem.mp f.1 _ m
      constructor
      · rw [apply_steps,d,VSUBST]
        apply REV_ASSOCD_EQ_DEFAULT_i
        exact fun a => .inl fun m => ne _ _ m (List.mem_append_right _ (.head _))
      · intro t w v m
        rw [apply_steps,VFREE_IN_VSUBST _ _ _ _ (apply_steps_welltyped _ _ sig ⟨w,s.2⟩)] at m
        obtain ⟨y,b,q,j⟩ := m
        rcases REV_ASSOCD_MEM i (Var y b) (Var y b) with r|r
        · exact False.elim (ne _ _ r (List.mem_append_left _ (VFREE_IN_tm_names _ _ _ j)))
        · rw [r,VFREE_IN] at j
          cases j; exact h _ w _ q

theorem stepAlpha {sig : SIG} {l x u t z} (p : term_ok sig t) (s : steps_ok sig l)
    (n : ¬ MEM z (tm_names (Abs (Var x u) t))) (k : type_ok (tysof sig) u) (f : avoids z l) :
    ACONV (apply_steps l (Abs (Var x u) t))
      (Abs (Var z (stepType l u)) (apply_steps l (VSUBST [(Var z u,Var x u)] t))) ∧
    welltyped (apply_steps l (VSUBST [(Var z u,Var x u)] t)) ∧
    ∀ v, VFREE_IN (Var z v) (apply_steps l (VSUBST [(Var z u,Var x u)] t)) → v = stepType l u := by
  let b := VSUBST [(Var z u,Var x u)] t
  have q : term_ok sig (Abs (Var x u) t) := ⟨_,_,rfl,k,p⟩
  have w := term_ok_welltyped _ _ p
  have wb := VSUBST_WELLTYPED t () _ ⟨w,singleton x (v := Var z u) .var⟩
  have wt := apply_steps_welltyped _ _ _ ⟨wb,s⟩
  obtain ⟨e,h⟩ := stepFresh s f u
  refine ⟨?_,wt,?_⟩
  · obtain ⟨y,v,c,d,wc⟩ := apply_steps_Abs sig l x u t s w
    have a := stepBeta q s d (t := Var z u) .var
    have vu := stepBinder q s d
    subst v
    rw [e] at a
    have j := VSUBST_WELLTYPED c () _ ⟨wc,singleton y (v := Var z (stepType l u)) .var⟩
    have eq := (ACONV_db _ _ ⟨j,wt⟩).mp a
    rw [openBody y wc .var] at eq
    have fr : ¬ VFREE_IN (Var z (stepType l u)) (Abs (Var y (stepType l u)) c) := by
      rw [← d]
      intro m
      obtain ⟨_,r,_⟩ := h _ (absWT x u w) _ m
      exact n (VFREE_IN_tm_names _ _ _ r)
    rw [← dbVFREE_IN_VFREE_IN _ _ (absWT y _ wc),db,db,dbVFREE_IN] at fr
    rw [d]
    apply (ACONV_db _ _ ⟨absWT _ _ wc,absWT _ _ wt⟩).mpr
    simp only [db,typeof,dest_var,← eq]
    simp only [dest_var] at fr
    rw [bind_unbind_fresh _ _ _ _ fr]
  · intro v m
    obtain ⟨a,j,rfl⟩ := h _ wb _ m
    rw [VFREE_IN_VSUBST _ _ _ _ w] at j
    obtain ⟨y,r,j,d⟩ := j
    simp only [REV_ASSOCD] at d
    split at d
    · rw [VFREE_IN] at d; cases d; rfl
    · rw [VFREE_IN] at d; cases d
      exact False.elim (n (List.mem_append_right _ (VFREE_IN_tm_names _ _ _ j)))

end Aux.M24PartA

namespace littleTheoriesSyntaxOldSystem
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra littleTheoriesSyntax

theorem apply_steps_Abs_alpha (sig : SIG) :
    ∀ stps x ty t z,
        term_ok sig t ∧ steps_ok sig stps ∧
        ¬ MEM z (tm_names (Abs (Var x ty) t)) ∧
        type_ok (tysof sig) ty ∧
        EVERY (fun step =>
          match step with
            | VStep ilist => EVERY (fun (s', s) => ¬ MEM z (tm_names s' ++ tm_names s)) ilist
            | TStep _ => True) stps →
        ∃ ty2,
          ACONV (apply_steps stps (Abs (Var x ty) t))
                (Abs (Var z ty2) (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t))) ∧
          welltyped (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t)) ∧
          (∀ ty', VFREE_IN (Var z ty')
                          (apply_steps stps (VSUBST [(Var z ty, Var x ty)] t)) →
                 ty' = ty2) := by
  rintro l x u t z ⟨p,s,n,k,f⟩
  exact ⟨_,Aux.M24PartA.stepAlpha p s n k f⟩

/- HOL4: ∀z ty body.
    term_ok sig (Abs (Var z ty) body) ∧
    theory_ok (sig,axs) ∧ esubsts_ok sig σ ∧
    (∀ty2. VFREE_IN (Var z ty2) body ⇒ ty2 = ty) ⇒
    ACONV (esubst σ avds (Abs (Var z ty) body))
          (Abs (Var z (ty_esubst σ ty)) (esubst σ [] body)) -/
theorem esubst_Abs_alpha (sig : SIG) (axs : set term) (σ : ESub) (avds : List mlstring) :
    ∀ z ty body,
        term_ok sig (Abs (Var z ty) body) ∧
        theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
        (∀ ty2, VFREE_IN (Var z ty2) body → ty2 = ty) →
        ACONV (esubst σ avds (Abs (Var z ty) body))
              (Abs (Var z (ty_esubst σ ty)) (esubst σ [] body)) := by
  intro z t b
  rintro ⟨p,h,g,k⟩
  have q := p
  rw [term_ok_abs] at q
  obtain ⟨_,_,e,a,r⟩ := q
  cases e
  have w := term_ok_welltyped _ _ r
  have v := esubst_welltyped sig axs σ b [] ⟨h,r,g⟩
  apply (ACONV_db _ _ ⟨esubst_welltyped sig axs σ _ _ ⟨h,p,g⟩,⟨_,.abs ((WELLTYPED _).mp v)⟩⟩).mpr
  rw [db_esubst_thm sig σ _ _ ⟨g,p⟩,db,db,db_esubst_thm sig σ _ _ ⟨g,r⟩,db_esubst_dbAbs]
  unfold db_esubst
  rw [db_esubst_tm_bind,db_esubst_ty_bind]
  · rfl
  · exact fun u m => k u ((dbVFREE_IN_VFREE_IN _ _ w).mp m.1)
  · intro m r d f
    obtain ⟨a,b,_⟩ := esubsts_ok_FLOOKUP_tmsof sig σ m r d ⟨g,f⟩
    exact ⟨a,b⟩

/- HOL4: ∀stps nms.
    term_ok sig l ∧ term_ok sig r ∧
    theory_ok (sig,axs) ∧ esubsts_ok sig σ ∧
    type_ok (tysof sig) ty ∧ steps_ok sig stps ⇒
    ∃z ty'.
      ACONV (esubst σ avds (apply_steps stps (Abs (Var x ty) l)))
            (Abs (Var z ty') (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] l)))) ∧
      ACONV (esubst σ avds (apply_steps stps (Abs (Var x ty) r)))
            (Abs (Var z ty') (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] r)))) ∧
      ¬MEM z nms ∧
      type_ok (tysof (esubst_sig σ sig)) ty' ∧
      term_ok (esubst_sig σ sig)
              (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] l))) ∧
      term_ok (esubst_sig σ sig)
              (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] r))) -/
theorem esubst_apply_steps_Abs_alpha (sig : SIG) (l r : term) (axs : set term) (σ : ESub)
    (ty : type) (avds : List mlstring) (x : mlstring) :
    ∀ stps nms,
        term_ok sig l ∧ term_ok sig r ∧
        theory_ok (sig, axs) ∧ esubsts_ok sig σ ∧
        type_ok (tysof sig) ty ∧ steps_ok sig stps →
        ∃ z ty',
          ACONV (esubst σ avds (apply_steps stps (Abs (Var x ty) l)))
                (Abs (Var z ty') (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] l)))) ∧
          ACONV (esubst σ avds (apply_steps stps (Abs (Var x ty) r)))
                (Abs (Var z ty') (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] r)))) ∧
          ¬ MEM z nms ∧
          type_ok (tysof (esubst_sig σ sig)) ty' ∧
          term_ok (esubst_sig σ sig)
                  (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] l))) ∧
          term_ok (esubst_sig σ sig)
                  (esubst σ [] (apply_steps stps (VSUBST [(Var z ty, Var x ty)] r))) := by
  rintro st ns ⟨pl,pr,h,g,k,s⟩
  have finite : ∀ steps, ∃ names : List mlstring, ∀ z, z ∉ names → Aux.M24PartA.avoids z steps := by
    intro steps
    induction steps with
    | nil => exact ⟨[],fun _ _ => trivial⟩
    | cons a steps ih =>
      obtain ⟨names,e⟩ := ih
      cases a with
      | TStep => exact ⟨names,fun z n => ⟨trivial,e z n⟩⟩
      | VStep i =>
        refine ⟨names ++ (i.flatMap fun p => tm_names p.1 ++ tm_names p.2),?_⟩
        intro z n
        refine ⟨Aux.PartA.everyMem.mpr ?_,e z (fun m => n (List.mem_append_left _ m))⟩
        rintro ⟨v,b⟩ m q
        exact n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,q⟩))
  obtain ⟨names,e⟩ := finite st
  let ns' := names ++ ns ++ tm_names (Abs (Var x ty) l) ++ tm_names (Abs (Var x ty) r)
  let z := nvar_aux ns' x
  have n : z ∉ ns' := nvar_aux_never_mem _ _
  simp only [ns',List.mem_append,not_or] at n
  let u := Aux.M24PartA.stepType st ty
  have ku : type_ok (tysof sig) u := by
    have a := apply_steps_term_ok st (Var x ty) sig ⟨k,s⟩
    exact term_ok_has_type_type_ok sig axs u _ ⟨h,a,Aux.M24PartA.stepTyped s .var⟩
  have main : ∀ t, term_ok sig t → ¬ MEM z (tm_names (Abs (Var x ty) t)) →
      ACONV (esubst σ avds (apply_steps st (Abs (Var x ty) t)))
        (Abs (Var z (ty_esubst σ u)) (esubst σ [] (apply_steps st (VSUBST [(Var z ty,Var x ty)] t)))) ∧
      term_ok (esubst_sig σ sig) (esubst σ [] (apply_steps st (VSUBST [(Var z ty,Var x ty)] t))) := by
    intro t p m
    obtain ⟨a,w,d⟩ := Aux.M24PartA.stepAlpha p s m k (e z n.1.1.1)
    have b := apply_steps_term_ok st _ sig ⟨term_ok_vsubst_variant sig t z x ty ⟨p,k⟩,s⟩
    have q := apply_steps_term_ok st (Abs (Var x ty) t) sig ⟨⟨_,_,rfl,k,p⟩,s⟩
    have j : term_ok sig (Abs (Var z u) (apply_steps st (VSUBST [(Var z ty,Var x ty)] t))) :=
      ⟨_,_,rfl,ku,b⟩
    exact ⟨ACONV_TRANS _ _ _ ⟨esubst_ACONV sig axs σ avds [] _ _ ⟨h,g,q,j,a⟩,
      esubst_Abs_alpha sig axs σ [] _ _ _ ⟨j,h,g,d⟩⟩,esubst_term_ok sig axs _ σ [] ⟨h,b,g⟩⟩
  obtain ⟨a,b⟩ := main l pl n.1.2
  obtain ⟨c,d⟩ := main r pr n.2
  exact ⟨z,_,a,c,n.1.1.2,esubsts_ok_type_ok sig σ _ ⟨g,ku⟩,b,d⟩

/- HOL4: ∀ls f g.
    (∀t. MEM t ls ⇒ f t = g t) ⇒ term_image f ls = term_image g ls -/
theorem term_image_cong :
    ∀ ls f g,
        (∀ t, MEM t ls → f t = g t) → term_image f ls = term_image g ls := by
  intro l f g
  induction l with
  | nil => intro; rfl
  | cons t l ih =>
    intro h
    rw [term_image,term_image,h _ (.head _),ih (fun x m => h x (.tail _ m))]

/- HOL4: ∀stps t1 t2.
    steps_ok sig stps ∧ term_ok sig t1 ∧ term_ok sig t2 ∧
    typeof t1 = typeof t2 ⇒
    typeof (apply_steps stps t1) = typeof (apply_steps stps t2) -/
theorem apply_steps_typeof_eq (sig : SIG) :
    ∀ stps t1 t2,
        steps_ok sig stps ∧ term_ok sig t1 ∧ term_ok sig t2 ∧
        typeof t1 = typeof t2 →
        typeof (apply_steps stps t1) = typeof (apply_steps stps t2) := by
  intro l a b
  induction l with
  | nil => exact fun h => h.2.2.2
  | cons s l ih =>
    rintro ⟨h,p,q,e⟩
    cases s <;> rw [steps_ok] at h <;> rw [apply_steps,apply_steps]
    · rename_i i
      have ok : ∀ v u, MEM (v,u) i → ∃ _ : Unit, ∃ x t, has_type v t ∧ u = Var x t := by
        intro v u m
        obtain ⟨x,t,k,r,_⟩ := h.1 u v m
        exact ⟨(),x,t,r,k⟩
      rw [typeof_vsubst1 sig _ _ ⟨apply_steps_term_ok _ _ sig ⟨p,h.2⟩,ok⟩,typeof_vsubst1 sig _ _ ⟨apply_steps_term_ok _ _ sig ⟨q,h.2⟩,ok⟩]
      exact ih ⟨h.2,p,q,e⟩
    · rename_i i
      have aux : ∀ t, term_ok sig t → typeof (INST i t) = TYPE_SUBST i (typeof t) :=
        fun t k => has_type_typeof _ _ (INST_HAS_TYPE _ _ _ _ ⟨(WELLTYPED _).mp (term_ok_welltyped _ _ k),rfl⟩)
      rw [aux _ (apply_steps_term_ok _ _ sig ⟨p,h.2⟩),aux _ (apply_steps_term_ok _ _ sig ⟨q,h.2⟩),ih ⟨h.2,p,q,e⟩]

/- HOL4: ∀stps x y.
    steps_ok sig stps ∧
    welltyped x ∧
    welltyped y ∧
    ACONV x y ⇒
    ACONV (apply_steps stps x) (apply_steps stps y) -/
theorem apply_steps_ACONV (sig : SIG) :
    ∀ stps x y,
        steps_ok sig stps ∧
        welltyped x ∧
        welltyped y ∧
        ACONV x y →
        ACONV (apply_steps stps x) (apply_steps stps y) := by
  intro l x y
  induction l with
  | nil => exact fun h => h.2.2.2
  | cons s l ih =>
    rintro ⟨h,p,q,e⟩
    cases s <;> rw [steps_ok] at h <;> rw [apply_steps,apply_steps]
    · apply ACONV_VSUBST
      refine ⟨apply_steps_welltyped _ _ sig ⟨p,h.2⟩,apply_steps_welltyped _ _ sig ⟨q,h.2⟩,?_,ih ⟨h.2,p,q,e⟩⟩
      intro a b m
      obtain ⟨x,u,e,k,_⟩ := h.1 a b m
      exact ⟨_,_,e,k⟩
    · exact ACONV_INST _ _ _ ⟨apply_steps_welltyped _ _ sig ⟨p,h.2⟩,apply_steps_welltyped _ _ sig ⟨q,h.2⟩,ih ⟨h.2,p,q,e⟩⟩

/- HOL4: ∀l stps y.
    MEM y (term_image (apply_steps stps) l) ∧
    steps_ok sig stps ∧
    (∀t. MEM t l ⇒ term_ok sig t) ⇒
    term_ok sig y -/
theorem term_ok_MEM_term_image_apply_steps (sig : SIG) :
    ∀ l stps y,
        MEM y (term_image (apply_steps stps) l) ∧
        steps_ok sig stps ∧
        (∀ t, MEM t l → term_ok sig t) →
        term_ok sig y := by
  rintro l s y ⟨m,h,g⟩
  obtain ⟨t,p,rfl⟩ := MEM_term_image_imp _ _ _ m
  exact apply_steps_term_ok _ _ _ ⟨g _ p,h⟩

/- HOL4: ∀l stps x y.
    MEM y l ∧ ACONV x y ∧ hypset_ok l ∧
    (∀t. MEM t l ⇒ term_ok sig t) ∧
    term_ok sig x ∧
    steps_ok sig stps ∧ esubsts_ok sig σ ∧ theory_ok (sig,axs) ⇒
    ∃e. MEM e (term_image (esubst σ []) (term_image (apply_steps stps) l)) ∧
        ACONV (esubst σ [] (apply_steps stps x)) e -/
theorem MEM_term_image_compose_ACONV (sig : SIG) (σ : ESub) (axs : set term) :
    ∀ l stps x y,
        MEM y l ∧ ACONV x y ∧ hypset_ok l ∧
        (∀ t, MEM t l → term_ok sig t) ∧
        term_ok sig x ∧
        steps_ok sig stps ∧ esubsts_ok sig σ ∧ theory_ok (sig, axs) →
        ∃ e, MEM e (term_image (esubst σ []) (term_image (apply_steps stps) l)) ∧
            ACONV (esubst σ [] (apply_steps stps x)) e := by
  rintro l s x y ⟨m,e,k,f,p,r,g,h⟩
  obtain ⟨v,n,a⟩ := MEM_term_image l (apply_steps s) y ⟨m,k⟩
  obtain ⟨u,d,b⟩ := MEM_term_image _ (esubst σ []) v ⟨n,hypset_ok_term_image _ _ k⟩
  refine ⟨u,d,ACONV_TRANS _ _ _ ⟨?_,b⟩⟩
  apply esubst_ACONV sig axs
  exact ⟨h,g,apply_steps_term_ok _ _ sig ⟨p,r⟩,term_ok_MEM_term_image_apply_steps sig _ _ _ ⟨n,r,f⟩,
    ACONV_TRANS _ _ _ ⟨apply_steps_ACONV sig _ _ _ ⟨r,term_ok_welltyped _ _ p,term_ok_welltyped _ _ (f y m),e⟩,a⟩⟩

/- HOL4: thy |- c ⇒ welltyped c -/
theorem proves_concl_welltyped (thy : holSyntax.thy × List term) (c : term) :
    proves thy c → welltyped c := by
  intro p
  exact term_ok_welltyped _ _ (Aux.PartA.everyMem.mp (proves_term_ok _ _ p).2 c (.head _)).1

/- HOL4: ∀σ a b.
    esubsts_ok sig σ ∧ (∃rty. a = Fun b rty) ⇒
    ∃rty. ty_esubst σ a = Fun (ty_esubst σ b) rty -/
theorem ty_esubst_Fun_ex (sig : SIG) :
    ∀ σ a b,
        esubsts_ok sig σ ∧ (∃ rty, a = Fun b rty) →
        ∃ rty, ty_esubst σ a = Fun (ty_esubst σ b) rty := by
  rintro σ _ b ⟨h,r,rfl⟩
  exact ⟨_,ty_esubst_fun sig σ _ _ h⟩

/- HOL4: ∀stps.
    steps_ok sig stps ∧ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2) ⇒
    welltyped (Comb (apply_steps stps t1) (apply_steps stps t2)) -/
theorem apply_steps_welltyped_Comb (sig : SIG) (t1 t2 : term) :
    ∀ stps,
        steps_ok sig stps ∧ term_ok sig t1 ∧ term_ok sig t2 ∧ welltyped (Comb t1 t2) →
        welltyped (Comb (apply_steps stps t1) (apply_steps stps t2)) := by
  rintro l ⟨h,p,q,w⟩
  rw [← apply_steps_comb sig _ _ _ ⟨p,q,h⟩]
  exact apply_steps_welltyped _ _ sig ⟨w,h⟩

/- HOL4: apply_steps [] = (λp. p) -/
theorem apply_steps_id :
    apply_steps [] = (fun p => p) := by
  rfl

/- HOL4: ∀sig axs h c.
    theory_ok (sig,axs) ∧ ((sig,axs),h) |- c ∧
    esubsts_ok sig σ ∧
    (∀ax. ax ∈ axs ⇒ no_var_collapse σ ax) ⇒
    ((esubst_sig σ sig,IMAGE (esubst σ []) axs),
     term_image (esubst σ []) h) |-
     esubst σ (FLAT (MAP tm_names h)) c -/
theorem proves_substitutable (σ : ESub) :
    ∀ sig axs h c,
        theory_ok (sig, axs) ∧ proves ((sig, axs), h) c ∧ esubsts_ok sig σ ∧
        (∀ ax, ax ∈ axs → no_var_collapse σ ax) →
        proves ((esubst_sig σ sig, IMAGE (esubst σ []) axs), term_image (esubst σ []) h)
               (esubst σ (FLAT (MAP tm_names h)) c) := by
  rintro sig axs h c ⟨p,q,g,f⟩
  have a := proves_substitutable_aux sig axs h c ⟨p,q⟩ σ [] ⟨f,g,trivial⟩
  rw [apply_steps_id,term_image_id] at a
  exact a

end littleTheoriesSyntaxOldSystem
