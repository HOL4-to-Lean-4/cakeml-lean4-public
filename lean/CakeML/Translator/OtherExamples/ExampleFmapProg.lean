-- Translation of CakeML `translator/other-examples/example_fmapProgScript.sml` (milestone 7).
import CakeML.Basis.MapProg
import CakeML.Aux.M7PartC.Eval
import CakeML.Prelude.Specification
import CakeML.Prelude.TypeDefinition

noncomputable section
open Classical
namespace Aux.M7PartC
open HOL

theorem listOrder {α : Type} (c : α → α → ordering) (h : TotOrd c) : TotOrd (list_cmp c) := by
  obtain ⟨eq,gt,lt⟩ := h
  have reflC (x) := (eq x x).mpr rfl
  have less (a b : α) (xs ys : List α) :
      list_compare c (a :: xs) (b :: ys) = LESS ↔
        c a b = LESS ∨ a = b ∧ list_compare c xs ys = LESS := by
    rw [list_compare, ← eq]
    cases c a b <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp [list_cmp, list_compare]
    | cons x xs ih =>
      intro ys
      cases ys with
      | nil => simp [list_cmp, list_compare]
      | cons y ys =>
        change list_compare c _ _ = _ ↔ _
        rw [list_compare, List.cons.injEq, ← eq]
        specialize ih ys
        cases c x y <;> simp [list_cmp] at ih ⊢ <;> exact ih
  · intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp [list_cmp, list_compare]
    | cons x xs ih =>
      intro ys
      cases ys with
      | nil => simp [list_cmp, list_compare]
      | cons y ys =>
        specialize ih ys
        have := gt x y
        have := gt y x
        simp only [list_cmp, list_compare] at ih ⊢
        cases h1 : c x y <;> cases h2 : c y x <;> simp <;> grind
  · intro xs
    induction xs with
    | nil => intro ys zs; cases ys <;> cases zs <;> simp [list_cmp, list_compare]
    | cons x xs ih =>
      intro ys zs
      cases ys <;> cases zs <;> simp only [list_cmp, less] <;> try simp [list_compare]
      unfold list_cmp at ih
      all_goals grind

open mlstring ast «namespace» semanticPrimitives std_prelude
open ml_translator hiding Eq And
set_option maxRecDepth 8192

theorem cmpString : Arrow STRING_TYPE (Arrow STRING_TYPE ORDERING_TYPE)
    mlstring.compare StringProg.compare_1_v := by
  apply closure
  intro x u hx
  apply Eval_Fun
  intro w y hy
  have h : mlstring.compare x y =
      if mlstring_lt x y then LESS else if mlstring_le x y then EQUAL else GREATER := by
    unfold mlstring_lt mlstring_le
    cases mlstring.compare x y <;> simp
  rw [h]
  refine branch (Eval_mlstring_lt _ _ _ x y (variableEval hx rfl) (variableEval hy rfl)) ?_ ?_
  · intro _; exact conZero rfl rfl
  · intro _
    refine branch (Eval_mlstring_le _ _ _ x y (variableEval hx rfl) (variableEval hy rfl)) ?_ ?_
    · intro _; exact conZero rfl rfl
    · intro _; exact conZero rfl rfl

theorem fstPair {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by
  apply closure
  rintro ⟨x,y⟩ w ⟨u,t,rfl,hx,hy⟩
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact variableEval hx rfl

theorem sndPair {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by
  apply closure
  rintro ⟨x,y⟩ w ⟨u,t,rfl,hx,hy⟩
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact variableEval hy rfl

theorem optionResult {α : Type} {A : α → v → Prop} {x : Option α} {env : sem_env v}
    {e : exp} {P : v → Prop} {ps : List (pat × exp)}
    (h : Eval env e (OPTION_TYPE A x))
    (k : ∀ w, OPTION_TYPE A x w → (∀ rs, ready env rs w ps = true) ∧
      ∃ xs d, (∀ rs, selectCase env rs w ps = some (xs,d)) ∧ Eval (push env xs) d P) :
    Eval env (Mat e ps) P := by
  apply Aux.M5PartA.matEval h
  intro w hw st
  obtain ⟨ok,xs,d,sel,hb⟩ := k w hw
  exact ⟨ready_sound _ _ _ (ok _), _, _, hb, fun _ => selected _ _ _ (sel _)⟩

end Aux.M7PartC

namespace example_fmapProg
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open MapProg (MAP_TYPE MapProg_env_74 empty_po)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: num_str_cmp = sum_cmp num_cmp compare -/
def num_str_cmp : Nat ⊕ mlstring → Nat ⊕ mlstring → ordering := misc.sum_cmp num_cmp mlstring.compare
/- HOL4: num_str_pair_cmp = pair_cmp num_cmp compare -/
def num_str_pair_cmp : Nat × mlstring → Nat × mlstring → ordering := pair_cmp num_cmp mlstring.compare
/- HOL4: str_list_cmp = list_cmp compare -/
def str_list_cmp : List mlstring → List mlstring → ordering := list_cmp mlstring.compare

/- HOL4: Datatype:
  ekey = KName mlstring | KIdx num | KBoth mlstring num -/
inductive ekey where
  | KName : (mlstring) → ekey
  | KIdx : (Nat) → ekey
  | KBoth : (mlstring) → (Nat) → ekey
instance : Nonempty (ekey) := ⟨.KName Classical.ofNonempty⟩
export ekey (KName KIdx KBoth)
/- HOL4: (∀a0 f f0 f1. ekey_CASE (KName a0) f f0 f1 = f a0) ∧ (∀a0 f f0 f1. ekey_CASE (KIdx a0) f f0 f1 = f0 a0) ∧
  ∀a0 a1 f f0 f1. ekey_CASE (KBoth a0 a1) f f0 f1 = f1 a0 a1 -/
def ekey_CASE {ρ : Type} : ekey → ((mlstring) → ρ) → ((Nat) → ρ) → ((mlstring) → (Nat) → ρ) → ρ
  | .KName a0, f, f0, f1 => f a0
  | .KIdx a0, f, f0, f1 => f0 a0
  | .KBoth a0 a1, f, f0, f1 => f1 a0 a1
/- HOL4: (∀a0. ekey_size (KName a0) = 1 + mlstring_size a0) ∧ (∀a0. ekey_size (KIdx a0) = 1 + a0) ∧
  ∀a0 a1. ekey_size (KBoth a0 a1) = 1 + mlstring_size a0 + a1 -/
def ekey_size  : ekey → Nat
  | .KName a0 => 1 + (mlstring_size a0)
  | .KIdx a0 => 1 + a0
  | .KBoth a0 a1 => (1 + (mlstring_size a0)) + a1
def Aux.ekey_from : ((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat)) → ekey
  | .inl x0 => .KName x0
  | .inr (.inl x0) => .KIdx x0
  | .inr (.inr ((x0, x1))) => .KBoth x0 x1
def Aux.ekey_to : ekey → ((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat))
  | .KName x0 => .inl x0
  | .KIdx x0 => .inr (.inl x0)
  | .KBoth x0 x1 => .inr (.inr ((x0, x1)))
/- HOL4: (∀a. ekey_ABS (ekey_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ekey_REP (ekey_ABS r) = r -/
def Aux.ekey_bij : HOL.Aux.DatatypeBijection (((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat))) ekey :=
  Classical.choice ⟨⟨Aux.ekey_from, Aux.ekey_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. ekey_ABS (ekey_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ekey_REP (ekey_ABS r) = r -/
def ekey_ABS : ((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat)) → ekey := Aux.ekey_bij.abs
/- HOL4: (∀a. ekey_ABS (ekey_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ekey_REP (ekey_ABS r) = r -/
def ekey_REP : ekey → ((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat)) := Aux.ekey_bij.rep
/- HOL4: ekey_CONS = ekey_ABS -/
def ekey_CONS : ((mlstring)) ⊕ ((Nat)) ⊕ ((mlstring) × (Nat)) → ekey := ekey_ABS

/- HOL4: ∀k1 k2.
    ekey_cmp k1 k2 =
    case k1 of
      KName s1 => (case k2 of KName s2 => compare s1 s2 | KIdx v1 => Less | KBoth v2 v3 => Less)
    | KIdx n1 => (case k2 of KName v => Greater | KIdx n2 => num_cmp n1 n2 | KBoth v2 v3 => Less)
    | KBoth s1' n1' =>
      case k2 of
        KName v => Greater
      | KIdx v1 => Greater
      | KBoth s2 n2 => case compare s1' s2 of Less => Less | Equal => num_cmp n1' n2 | Greater => Greater -/
def ekey_cmp (k1 k2 : ekey) : ordering :=
  match k1 with
  | .KName s1 =>
    match k2 with
    | .KName s2 => mlstring.compare s1 s2
    | .KIdx _ => HOL.Less
    | .KBoth _ _ => HOL.Less
  | .KIdx n1 =>
    match k2 with
    | .KName _ => HOL.Greater
    | .KIdx n2 => num_cmp n1 n2
    | .KBoth _ _ => HOL.Less
  | .KBoth s1' n1' =>
    match k2 with
    | .KName _ => HOL.Greater
    | .KIdx _ => HOL.Greater
    | .KBoth s2 n2 =>
      match mlstring.compare s1' s2 with
      | .LESS => HOL.Less
      | .EQUAL => num_cmp n1' n2
      | .GREATER => HOL.Greater
/- HOL4: ekey_num_cmp = pair_cmp ekey_cmp num_cmp -/
def ekey_num_cmp : ekey × Nat → ekey × Nat → ordering := pair_cmp ekey_cmp num_cmp
/- HOL4: ekey_num_list_cmp = list_cmp ekey_num_cmp -/
def ekey_num_list_cmp : List (ekey × Nat) → List (ekey × Nat) → ordering := list_cmp ekey_num_cmp

/- HOL4: fempty = empty num_cmp -/
def fempty : mlmap.map Nat β := mlmap.empty num_cmp
/- HOL4: fempty_0 = empty compare -/
def fempty_0 : mlmap.map mlstring β := mlmap.empty mlstring.compare
/- HOL4: fempty_1 = empty num_str_cmp -/
def fempty_1 : mlmap.map (Nat ⊕ mlstring) β := mlmap.empty num_str_cmp
/- HOL4: fempty_2 = empty num_str_pair_cmp -/
def fempty_2 : mlmap.map (Nat × mlstring) β := mlmap.empty num_str_pair_cmp
/- HOL4: fempty_3 = empty str_list_cmp -/
def fempty_3 : mlmap.map (List mlstring) β := mlmap.empty str_list_cmp
/- HOL4: fempty_4 = empty ekey_cmp -/
def fempty_4 : mlmap.map ekey β := mlmap.empty ekey_cmp
/- HOL4: fempty_5 = empty ekey_num_list_cmp -/
def fempty_5 : mlmap.map (List (ekey × Nat)) β := mlmap.empty ekey_num_list_cmp

/- HOL4: build_ekey_map [] = FEMPTY ∧ ∀v rest k. build_ekey_map ((k,v)::rest) = fmap_update (build_ekey_map rest) k v -/
def build_ekey_map : List (ekey × Nat) → fmap ekey Nat
  | [] => FEMPTY
  | (k, v) :: rest => misc.fmap_update (build_ekey_map rest) k v
/- HOL4: ∀m k d. lookup_default m k d = case FLOOKUP m k of NONE => d | SOME v => v -/
def lookup_default (m : fmap (Nat ⊕ mlstring) Nat) (k : Nat ⊕ mlstring) (d : Nat) : Nat :=
  match FLOOKUP m k with
  | none => d
  | some v => v
/- HOL4: (∀m. delete_keys m [] = m) ∧ ∀m k ks. delete_keys m (k::ks) = delete_keys (m \\ k) ks -/
def delete_keys : fmap (List mlstring) Nat → List (List mlstring) → fmap (List mlstring) Nat
  | m, [] => m
  | m, k :: ks => delete_keys (fdomsub m k) ks
/- HOL4: ∀m1 m2. merge_maps m1 m2 = m1 ⊌ m2 -/
def merge_maps (m1 m2 : fmap (List (ekey × Nat)) mlstring) : fmap (List (ekey × Nat)) mlstring := FUNION m1 m2
/- HOL4: ∀m outer k v.
    insert_inner m outer k v =
    case FLOOKUP m outer of
      NONE => fmap_update m outer (fmap_update FEMPTY k v)
    | SOME inner => fmap_update m outer (fmap_update inner k v) -/
def insert_inner (m : fmap mlstring (fmap Nat mlstring)) (outer : mlstring) (k : Nat) (v : mlstring) :
    fmap mlstring (fmap Nat mlstring) :=
  match FLOOKUP m outer with
  | none => misc.fmap_update m outer (misc.fmap_update FEMPTY k v)
  | some inner => misc.fmap_update m outer (misc.fmap_update inner k v)

/- HOL4: (∀m. EXAMPLE_FMAPPROG_EKEY_v (KName m) = Conv (SOME (TypeStamp «Kname» 11 0)) [STRING_v m]) ∧
  (∀n. EXAMPLE_FMAPPROG_EKEY_v (KIdx n) = Conv (SOME (TypeStamp «Kidx» 11 1)) [NUM_v n]) ∧
  ∀m n. EXAMPLE_FMAPPROG_EKEY_v (KBoth m n) = Conv (SOME (TypeStamp «Kboth» 11 2)) [STRING_v m; NUM_v n] -/
def EXAMPLE_FMAPPROG_EKEY_v : ekey → v
  | .KName m => Conv (some (TypeStamp (mlit "Kname") 11 0)) [STRING_v m]
  | .KIdx n => Conv (some (TypeStamp (mlit "Kidx") 11 1)) [NUM_v n]
  | .KBoth m n => Conv (some (TypeStamp (mlit "Kboth") 11 2)) [STRING_v m, NUM_v n]
/- HOL4: (∀x_1_x1_1_ v.
     EXAMPLE_FMAPPROG_EKEY_TYPE (KName x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Kname» 11 0)) [v3_1] ∧ STRING_TYPE x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     EXAMPLE_FMAPPROG_EKEY_TYPE (KIdx x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Kidx» 11 1)) [v2_1] ∧ NUM x_2_x2_1_ v2_1) ∧
  ∀x_4_x3_1_ x_3_x3_2_ v.
    EXAMPLE_FMAPPROG_EKEY_TYPE (KBoth x_4_x3_1_ x_3_x3_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Kboth» 11 2)) [v1_1; v1_2] ∧ STRING_TYPE x_4_x3_1_ v1_1 ∧ NUM x_3_x3_2_ v1_2 -/
def EXAMPLE_FMAPPROG_EKEY_TYPE : ekey → v → Prop
  | .KName x_1_x1_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Kname") 11 0)) [v3_1])) ∧ (STRING_TYPE x_1_x1_1_ v3_1)
  | .KIdx x_2_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Kidx") 11 1)) [v2_1])) ∧ (NUM x_2_x2_1_ v2_1)
  | .KBoth x_4_x3_1_ x_3_x3_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Kboth") 11 2)) [v1_1, v1_2])) ∧ ((STRING_TYPE x_4_x3_1_ v1_1) ∧ (NUM x_3_x3_2_ v1_2))
/- The translated empty maps: HOL4 saves no equation, only the theorem used here as their specification. -/
/- HOL4: MAP_TYPE NUM b fempty fempty_v -/
def fempty_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop), MAP_TYPE NUM b fempty w).val
/- HOL4: MAP_TYPE STRING_TYPE b fempty_0 fempty_0_v -/
def fempty_0_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop), MAP_TYPE STRING_TYPE b fempty_0 w).val
/- HOL4: MAP_TYPE (SUM_TYPE NUM STRING_TYPE) b fempty_1 fempty_1_v -/
def fempty_1_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
    MAP_TYPE (SUM_TYPE NUM STRING_TYPE) b fempty_1 w).val
/- HOL4: MAP_TYPE (PAIR_TYPE NUM STRING_TYPE) b fempty_2 fempty_2_v -/
def fempty_2_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
    MAP_TYPE (PAIR_TYPE NUM STRING_TYPE) b fempty_2 w).val
/- HOL4: MAP_TYPE (LIST_TYPE STRING_TYPE) b fempty_3 fempty_3_v -/
def fempty_3_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
    MAP_TYPE (LIST_TYPE STRING_TYPE) b fempty_3 w).val
/- HOL4: MAP_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE b fempty_4 fempty_4_v -/
def fempty_4_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
    MAP_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE b fempty_4 w).val
/- HOL4: MAP_TYPE (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) b fempty_5 fempty_5_v -/
def fempty_5_v : v :=
  (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
    MAP_TYPE (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) b fempty_5 w).val
/- HOL4: ∀po. fempty_refs po = [] -/
def fempty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure femptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_po (a constant without a saved equation) -/
def fempty_po := (Classical.choice (inferInstance : Nonempty femptyOracle)).fn
/- HOL4: ∀po. fempty_5_refs po = [] -/
def fempty_5_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_5Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_5_po (a constant without a saved equation) -/
def fempty_5_po := (Classical.choice (inferInstance : Nonempty fempty_5Oracle)).fn
/- HOL4: ∀po. fempty_4_refs po = [] -/
def fempty_4_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_4Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_4_po (a constant without a saved equation) -/
def fempty_4_po := (Classical.choice (inferInstance : Nonempty fempty_4Oracle)).fn
/- HOL4: ∀po. fempty_3_refs po = [] -/
def fempty_3_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_3Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_3_po (a constant without a saved equation) -/
def fempty_3_po := (Classical.choice (inferInstance : Nonempty fempty_3Oracle)).fn
/- HOL4: ∀po. fempty_2_refs po = [] -/
def fempty_2_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_2Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_2_po (a constant without a saved equation) -/
def fempty_2_po := (Classical.choice (inferInstance : Nonempty fempty_2Oracle)).fn
/- HOL4: ∀po. fempty_1_refs po = [] -/
def fempty_1_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_1Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_1_po (a constant without a saved equation) -/
def fempty_1_po := (Classical.choice (inferInstance : Nonempty fempty_1Oracle)).fn
/- HOL4: ∀po. fempty_0_refs po = [] -/
def fempty_0_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure fempty_0Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: fempty_0_po (a constant without a saved equation) -/
def fempty_0_po := (Classical.choice (inferInstance : Nonempty fempty_0Oracle)).fn
/- HOL4: num_str_cmp_v =
  Closure (merge_env MapProg_env_74 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                App Opapp [App Opapp [Var (Long «Int» (Short «compare»)); Var (Short «v3»)]; Var (Short «v1»)]);
               (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Con (SOME (Short «Less»)) [])]);
           (Pcon (SOME (Short «Inr»)) [Pvar «v6»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Inl»)) [Pvar «v4»],Con (SOME (Short «Greater»)) []);
               (Pcon (SOME (Short «Inr»)) [Pvar «v5»],
                App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v6»)]; Var (Short «v5»)])])])) -/
def num_str_cmp_v : v :=
  Closure (merge_env MapProg_env_74 init_env) (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "compare"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "v5")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "compare"))), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))])])]))
/- HOL4: example_fmapProg_env = write «num_str_cmp» num_str_cmp_v MapProg_env_74 -/
def example_fmapProg_env : sem_env v :=
  write (mlit "num_str_cmp") num_str_cmp_v MapProg_env_74
/- HOL4: num_str_pair_cmp_v =
  Closure (merge_env example_fmapProg_env init_env) «v1»
    (Fun «v2»
       (Mat
          (App Opapp
             [App Opapp [Var (Long «Int» (Short «compare»)); App Opapp [Var (Short «fst»); Var (Short «v1»)]];
              App Opapp [Var (Short «fst»); Var (Short «v2»)]])
          [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
           (Pcon (SOME (Short «Equal»)) [],
            App Opapp
              [App Opapp [Var (Long «String» (Short «compare»)); App Opapp [Var (Short «snd»); Var (Short «v1»)]];
               App Opapp [Var (Short «snd»); Var (Short «v2»)]]);
           (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])) -/
def num_str_pair_cmp_v : v :=
  Closure (merge_env example_fmapProg_env init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "compare"))), ast.App ast.Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v1"))]], ast.App ast.Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v2"))]]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "compare"))), ast.App ast.Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v1"))]], ast.App ast.Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Con (some (Short (mlit "Greater"))) [])]))
/- HOL4: example_fmapProg_env_0 = write «num_str_pair_cmp» num_str_pair_cmp_v example_fmapProg_env -/
def example_fmapProg_env_0 : sem_env v :=
  write (mlit "num_str_pair_cmp") num_str_pair_cmp_v example_fmapProg_env
/- HOL4: list_compare_v =
  Recclosure (merge_env example_fmapProg_env_0 init_env)
    [(«list_compare»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Mat (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                      [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                       (Pcon (SOME (Short «Equal»)) [],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «list_compare»); Var (Short «v7»)]; Var (Short «v5»)];
                           Var (Short «v3»)]); (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])])))]
    «list_compare» -/
def list_compare_v : v :=
  Recclosure (merge_env example_fmapProg_env_0 init_env) [((mlit "list_compare"), (mlit "v7"), ast.Fun (mlit "v8") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Equal"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "list_compare")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Con (some (Short (mlit "Greater"))) [])])])])))] (mlit "list_compare")
/- HOL4: example_fmapProg_env_1 = write «list_compare» list_compare_v example_fmapProg_env_0 -/
def example_fmapProg_env_1 : sem_env v :=
  write (mlit "list_compare") list_compare_v example_fmapProg_env_0
/- HOL4: str_list_cmp_v =
  Closure (merge_env example_fmapProg_env_1 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «list_compare»); Var (Long «String» (Short «compare»))]; Var (Short «v1»)];
           Var (Short «v2»)])) -/
def str_list_cmp_v : v :=
  Closure (merge_env example_fmapProg_env_1 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "list_compare")), ast.Var (Long (mlit "String") (Short (mlit "compare")))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: example_fmapProg_env_2 = write «str_list_cmp» str_list_cmp_v example_fmapProg_env_1 -/
def example_fmapProg_env_2 : sem_env v :=
  write (mlit "str_list_cmp") str_list_cmp_v example_fmapProg_env_1
/- HOL4: example_fmapProg_env_3 =
  write_cons «Kboth» (2,TypeStamp «Kboth» 11 2)
    (write_cons «Kidx» (1,TypeStamp «Kidx» 11 1) (write_cons «Kname» (1,TypeStamp «Kname» 11 0) example_fmapProg_env_2)) -/
def example_fmapProg_env_3 : sem_env v :=
  write_cons (mlit "Kboth") (2, TypeStamp (mlit "Kboth") 11 2) (write_cons (mlit "Kidx") (1, TypeStamp (mlit "Kidx") 11 1) (write_cons (mlit "Kname") (1, TypeStamp (mlit "Kname") 11 0) example_fmapProg_env_2))
/- HOL4: ekey_cmp_v =
  Closure (merge_env example_fmapProg_env_3 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v17»))
          [(Pcon (SOME (Short «Kname»)) [Pvar «v5»],
            Mat (Var (Short «v18»))
              [(Pcon (SOME (Short «Kname»)) [Pvar «v1»],
                App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v5»)]; Var (Short «v1»)]);
               (Pcon (SOME (Short «Kidx»)) [Pvar «v2»],Con (SOME (Short «Less»)) []);
               (Pcon (SOME (Short «Kboth»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «Less»)) [])]);
           (Pcon (SOME (Short «Kidx»)) [Pvar «v10»],
            Mat (Var (Short «v18»))
              [(Pcon (SOME (Short «Kname»)) [Pvar «v6»],Con (SOME (Short «Greater»)) []);
               (Pcon (SOME (Short «Kidx»)) [Pvar «v7»],
                App Opapp [App Opapp [Var (Long «Int» (Short «compare»)); Var (Short «v10»)]; Var (Short «v7»)]);
               (Pcon (SOME (Short «Kboth»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «Less»)) [])]);
           (Pcon (SOME (Short «Kboth»)) [Pvar «v16»; Pvar «v15»],
            Mat (Var (Short «v18»))
              [(Pcon (SOME (Short «Kname»)) [Pvar «v11»],Con (SOME (Short «Greater»)) []);
               (Pcon (SOME (Short «Kidx»)) [Pvar «v12»],Con (SOME (Short «Greater»)) []);
               (Pcon (SOME (Short «Kboth»)) [Pvar «v14»; Pvar «v13»],
                Mat
                  (App Opapp [App Opapp [Var (Long «String» (Short «compare»)); Var (Short «v16»)]; Var (Short «v14»)])
                  [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                   (Pcon (SOME (Short «Equal»)) [],
                    App Opapp [App Opapp [Var (Long «Int» (Short «compare»)); Var (Short «v15»)]; Var (Short «v13»)]);
                   (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])])) -/
def ekey_cmp_v : v :=
  Closure (merge_env example_fmapProg_env_3 init_env) (mlit "v17") (ast.Fun (mlit "v18") (ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "Kname"))) [ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon (some (Short (mlit "Kname"))) [ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "compare"))), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "Kidx"))) [ast.Pvar (mlit "v2")], ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Kboth"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "Kidx"))) [ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon (some (Short (mlit "Kname"))) [ast.Pvar (mlit "v6")], ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "Kidx"))) [ast.Pvar (mlit "v7")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "compare"))), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Kboth"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8")], ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "Kboth"))) [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.Mat (ast.Var (Short (mlit "v18"))) [(ast.Pcon (some (Short (mlit "Kname"))) [ast.Pvar (mlit "v11")], ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "Kidx"))) [ast.Pvar (mlit "v12")], ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "Kboth"))) [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "compare"))), ast.Var (Short (mlit "v16"))], ast.Var (Short (mlit "v14"))]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "compare"))), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v13"))]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Con (some (Short (mlit "Greater"))) [])])])]))
/- HOL4: example_fmapProg_env_4 = write «ekey_cmp» ekey_cmp_v example_fmapProg_env_3 -/
def example_fmapProg_env_4 : sem_env v :=
  write (mlit "ekey_cmp") ekey_cmp_v example_fmapProg_env_3
/- HOL4: ekey_num_cmp_v =
  Closure (merge_env example_fmapProg_env_4 init_env) «v1»
    (Fun «v2»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «ekey_cmp»); App Opapp [Var (Short «fst»); Var (Short «v1»)]];
              App Opapp [Var (Short «fst»); Var (Short «v2»)]])
          [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
           (Pcon (SOME (Short «Equal»)) [],
            App Opapp
              [App Opapp [Var (Long «Int» (Short «compare»)); App Opapp [Var (Short «snd»); Var (Short «v1»)]];
               App Opapp [Var (Short «snd»); Var (Short «v2»)]]);
           (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])) -/
def ekey_num_cmp_v : v :=
  Closure (merge_env example_fmapProg_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ekey_cmp")), ast.App ast.Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v1"))]], ast.App ast.Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v2"))]]) [(ast.Pcon (some (Short (mlit "Less"))) [], ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "compare"))), ast.App ast.Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v1"))]], ast.App ast.Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "Greater"))) [], ast.Con (some (Short (mlit "Greater"))) [])]))
/- HOL4: example_fmapProg_env_5 = write «ekey_num_cmp» ekey_num_cmp_v example_fmapProg_env_4 -/
def example_fmapProg_env_5 : sem_env v :=
  write (mlit "ekey_num_cmp") ekey_num_cmp_v example_fmapProg_env_4
/- HOL4: ekey_num_list_cmp_v =
  Closure (merge_env example_fmapProg_env_5 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «list_compare»); Var (Short «ekey_num_cmp»)]; Var (Short «v1»)];
           Var (Short «v2»)])) -/
def ekey_num_list_cmp_v : v :=
  Closure (merge_env example_fmapProg_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "list_compare")), ast.Var (Short (mlit "ekey_num_cmp"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: example_fmapProg_env_6 = write «ekey_num_list_cmp» ekey_num_list_cmp_v example_fmapProg_env_5 -/
def example_fmapProg_env_6 : sem_env v :=
  write (mlit "ekey_num_list_cmp") ekey_num_list_cmp_v example_fmapProg_env_5
/- HOL4: example_fmapProg_env_7 = write «fempty» fempty_v example_fmapProg_env_6 -/
def example_fmapProg_env_7 : sem_env v :=
  write (mlit "fempty") fempty_v example_fmapProg_env_6
/- HOL4: example_fmapProg_env_8 = write «fempty_0» fempty_0_v example_fmapProg_env_7 -/
def example_fmapProg_env_8 : sem_env v :=
  write (mlit "fempty_0") fempty_0_v example_fmapProg_env_7
/- HOL4: example_fmapProg_env_9 = write «fempty_1» fempty_1_v example_fmapProg_env_8 -/
def example_fmapProg_env_9 : sem_env v :=
  write (mlit "fempty_1") fempty_1_v example_fmapProg_env_8
/- HOL4: example_fmapProg_env_10 = write «fempty_2» fempty_2_v example_fmapProg_env_9 -/
def example_fmapProg_env_10 : sem_env v :=
  write (mlit "fempty_2") fempty_2_v example_fmapProg_env_9
/- HOL4: example_fmapProg_env_11 = write «fempty_3» fempty_3_v example_fmapProg_env_10 -/
def example_fmapProg_env_11 : sem_env v :=
  write (mlit "fempty_3") fempty_3_v example_fmapProg_env_10
/- HOL4: example_fmapProg_env_12 = write «fempty_4» fempty_4_v example_fmapProg_env_11 -/
def example_fmapProg_env_12 : sem_env v :=
  write (mlit "fempty_4") fempty_4_v example_fmapProg_env_11
/- HOL4: example_fmapProg_env_13 = write «fempty_5» fempty_5_v example_fmapProg_env_12 -/
def example_fmapProg_env_13 : sem_env v :=
  write (mlit "fempty_5") fempty_5_v example_fmapProg_env_12
/- HOL4: build_ekey_map_v =
  Recclosure (merge_env example_fmapProg_env_13 init_env)
    [(«build_ekey_map»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Var (Short «fempty_4»));
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App Opapp
                [App Opapp
                   [App Opapp
                      [Var (Long «Map» (Short «insert»)); App Opapp [Var (Short «build_ekey_map»); Var (Short «v3»)]];
                    Var (Short «v2»)]; Var (Short «v1»)])])])] «build_ekey_map» -/
def build_ekey_map_v : v :=
  Recclosure (merge_env example_fmapProg_env_13 init_env) [((mlit "build_ekey_map"), (mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "fempty_4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.App ast.Opapp [ast.Var (Short (mlit "build_ekey_map")), ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])])] (mlit "build_ekey_map")
/- HOL4: example_fmapProg_env_14 = write «build_ekey_map» build_ekey_map_v example_fmapProg_env_13 -/
def example_fmapProg_env_14 : sem_env v :=
  write (mlit "build_ekey_map") build_ekey_map_v example_fmapProg_env_13
/- HOL4: lookup_default_v =
  Closure (merge_env example_fmapProg_env_14 init_env) «v4»
    (Fun «v3»
       (Fun «v2»
          (Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v4»)]; Var (Short «v3»)])
             [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]))) -/
def lookup_default_v : v :=
  Closure (merge_env example_fmapProg_env_14 init_env) (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "lookup"))), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Var (Short (mlit "v2"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))])))
/- HOL4: example_fmapProg_env_15 = write «lookup_default» lookup_default_v example_fmapProg_env_14 -/
def example_fmapProg_env_15 : sem_env v :=
  write (mlit "lookup_default") lookup_default_v example_fmapProg_env_14
/- HOL4: delete_keys_v =
  Recclosure (merge_env example_fmapProg_env_15 init_env)
    [(«delete_keys»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «delete_keys»);
                   App Opapp [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «delete_keys» -/
def delete_keys_v : v :=
  Recclosure (merge_env example_fmapProg_env_15 init_env) [((mlit "delete_keys"), (mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "delete_keys")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "delete"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))])]))] (mlit "delete_keys")
/- HOL4: example_fmapProg_env_16 = write «delete_keys» delete_keys_v example_fmapProg_env_15 -/
def example_fmapProg_env_16 : sem_env v :=
  write (mlit "delete_keys") delete_keys_v example_fmapProg_env_15
/- HOL4: merge_maps_v =
  Closure (merge_env example_fmapProg_env_16 init_env) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v1»)]; Var (Short «v2»)])) -/
def merge_maps_v : v :=
  Closure (merge_env example_fmapProg_env_16 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "union"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: example_fmapProg_env_17 = write «merge_maps» merge_maps_v example_fmapProg_env_16 -/
def example_fmapProg_env_17 : sem_env v :=
  write (mlit "merge_maps") merge_maps_v example_fmapProg_env_16
/- HOL4: insert_inner_v =
  Closure (merge_env example_fmapProg_env_17 init_env) «v3»
    (Fun «v4»
       (Fun «v2»
          (Fun «v5»
             (Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v3»)]; Var (Short «v4»)])
                [(Pcon (SOME (Short «None»)) [],
                  App Opapp
                    [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v3»)]; Var (Short «v4»)];
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «fempty»)]; Var (Short «v2»)];
                        Var (Short «v5»)]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  App Opapp
                    [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v3»)]; Var (Short «v4»)];
                     App Opapp
                       [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v1»)]; Var (Short «v2»)];
                        Var (Short «v5»)]])])))) -/
def insert_inner_v : v :=
  Closure (merge_env example_fmapProg_env_17 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v5") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "lookup"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.Var (Short (mlit "fempty"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]])]))))
/- HOL4: example_fmapProg_env_18 = write «insert_inner» insert_inner_v example_fmapProg_env_17 -/
def example_fmapProg_env_18 : sem_env v :=
  write (mlit "insert_inner") insert_inner_v example_fmapProg_env_17
/- HOL4: ∀ffi po.
    example_fmapProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_0_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_0_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_1_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_2_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_4 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_3_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_3_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_5 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_4_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_4_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    example_fmapProg_st_6 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 12; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := fempty_5_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def example_fmapProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 12, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := fempty_5_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_str_list_cmp_code : ast.exp
  temp_num_str_pair_cmp_code : ast.exp
  temp_num_str_cmp_code : ast.exp
  temp_merge_maps_code : ast.exp
  temp_lookup_default_code : ast.exp
  temp_insert_inner_code : ast.exp
  temp_fempty_code : ast.exp
  temp_fempty_5_code : ast.exp
  temp_fempty_4_code : ast.exp
  temp_fempty_3_code : ast.exp
  temp_fempty_2_code : ast.exp
  temp_fempty_1_code : ast.exp
  temp_fempty_0_code : ast.exp
  temp_ekey_num_list_cmp_code : ast.exp
  temp_ekey_num_cmp_code : ast.exp
  temp_ekey_cmp_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_fmapProg$@temp____str_list_cmp_code____ : exp -/
def temp_str_list_cmp_code : ast.exp := temporaryCode.temp_str_list_cmp_code
/- HOL4: example_fmapProg$@temp____num_str_pair_cmp_code____ : exp -/
def temp_num_str_pair_cmp_code : ast.exp := temporaryCode.temp_num_str_pair_cmp_code
/- HOL4: example_fmapProg$@temp____num_str_cmp_code____ : exp -/
def temp_num_str_cmp_code : ast.exp := temporaryCode.temp_num_str_cmp_code
/- HOL4: example_fmapProg$@temp____merge_maps_code____ : exp -/
def temp_merge_maps_code : ast.exp := temporaryCode.temp_merge_maps_code
/- HOL4: example_fmapProg$@temp____lookup_default_code____ : exp -/
def temp_lookup_default_code : ast.exp := temporaryCode.temp_lookup_default_code
/- HOL4: example_fmapProg$@temp____insert_inner_code____ : exp -/
def temp_insert_inner_code : ast.exp := temporaryCode.temp_insert_inner_code
/- HOL4: example_fmapProg$@temp____fempty_code____ : exp -/
def temp_fempty_code : ast.exp := temporaryCode.temp_fempty_code
/- HOL4: example_fmapProg$@temp____fempty_5_code____ : exp -/
def temp_fempty_5_code : ast.exp := temporaryCode.temp_fempty_5_code
/- HOL4: example_fmapProg$@temp____fempty_4_code____ : exp -/
def temp_fempty_4_code : ast.exp := temporaryCode.temp_fempty_4_code
/- HOL4: example_fmapProg$@temp____fempty_3_code____ : exp -/
def temp_fempty_3_code : ast.exp := temporaryCode.temp_fempty_3_code
/- HOL4: example_fmapProg$@temp____fempty_2_code____ : exp -/
def temp_fempty_2_code : ast.exp := temporaryCode.temp_fempty_2_code
/- HOL4: example_fmapProg$@temp____fempty_1_code____ : exp -/
def temp_fempty_1_code : ast.exp := temporaryCode.temp_fempty_1_code
/- HOL4: example_fmapProg$@temp____fempty_0_code____ : exp -/
def temp_fempty_0_code : ast.exp := temporaryCode.temp_fempty_0_code
/- HOL4: example_fmapProg$@temp____ekey_num_list_cmp_code____ : exp -/
def temp_ekey_num_list_cmp_code : ast.exp := temporaryCode.temp_ekey_num_list_cmp_code
/- HOL4: example_fmapProg$@temp____ekey_num_cmp_code____ : exp -/
def temp_ekey_num_cmp_code : ast.exp := temporaryCode.temp_ekey_num_cmp_code
/- HOL4: example_fmapProg$@temp____ekey_cmp_code____ : exp -/
def temp_ekey_cmp_code : ast.exp := temporaryCode.temp_ekey_cmp_code

section SpecificationTheorems
set_option autoImplicit false
open MapProg (FMAP_TYPE)

/- HOL4: ∀x x'.
    num_str_cmp x x' =
    case x of
      INL n1 => (case x' of INL n2 => num_cmp n1 n2 | INR v1 => Less)
    | INR n1' => case x' of INL v => Greater | INR n2 => compare n1' n2 -/
theorem num_str_cmp_eq : ∀ x x', num_str_cmp x x' =
    match x with
    | .inl n1 =>
      match x' with
      | .inl n2 => num_cmp n1 n2
      | .inr _ => HOL.Less
    | .inr n1' =>
      match x' with
      | .inl _ => HOL.Greater
      | .inr n2 => mlstring.compare n1' n2 := by
  intro x y
  cases x <;> cases y <;> rfl

/- HOL4: (SUM_TYPE NUM STRING_TYPE ⟶ SUM_TYPE NUM STRING_TYPE ⟶ ORDERING_TYPE) num_str_cmp num_str_cmp_v -/
theorem num_str_cmp_v_thm :
    Arrow (SUM_TYPE NUM STRING_TYPE) (Arrow (SUM_TYPE NUM STRING_TYPE) ORDERING_TYPE)
      num_str_cmp num_str_cmp_v := by
  apply closure
  intro x u hu
  apply Eval_Fun
  intro w y hw
  cases x <;> cases y
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact applyArg (f := HOL.num_cmp _) (applyArg (moduleEval IntProg.num_cmp_v_thm rfl)
      (variableEval hs rfl)) (variableEval ht rfl)
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact applyArg (f := mlstring.compare _) (applyArg (moduleEval cmpString rfl)
      (variableEval hs rfl)) (variableEval ht rfl)

/- HOL4: TotOrd num_str_cmp -/
theorem TotOrd_num_str_cmp : TotOrd num_str_cmp := by
  obtain ⟨en, gn, tn⟩ := misc.TotOrd_num_cmp
  obtain ⟨es, gs, ts⟩ := mlstring.TotOrd_compare
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [num_str_cmp, misc.sum_cmp, en, es]
  · intro x y
    cases x <;> cases y <;> simp [num_str_cmp, misc.sum_cmp, gn, gs]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [num_str_cmp, misc.sum_cmp] <;> first | apply tn | apply ts

/- HOL4: ∀x x'.
    num_str_pair_cmp x x' =
    case num_cmp (FST x) (FST x') of
      Less => Less
    | Equal => compare (SND x) (SND x')
    | Greater => Greater -/
theorem num_str_pair_cmp_eq : ∀ x x', num_str_pair_cmp x x' =
    match num_cmp x.1 x'.1 with
    | .LESS => HOL.Less
    | .EQUAL => mlstring.compare x.2 x'.2
    | .GREATER => HOL.Greater := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [num_str_pair_cmp, pair_cmp, pair_compare]
  <;> cases h : num_cmp a c <;> rfl

/- HOL4: (PAIR_TYPE NUM STRING_TYPE ⟶ PAIR_TYPE NUM STRING_TYPE ⟶ ORDERING_TYPE) num_str_pair_cmp num_str_pair_cmp_v -/
theorem num_str_pair_cmp_v_thm :
    Arrow (PAIR_TYPE NUM STRING_TYPE) (Arrow (PAIR_TYPE NUM STRING_TYPE) ORDERING_TYPE)
      num_str_pair_cmp num_str_pair_cmp_v := by
  apply closure
  rintro ⟨s,x⟩ u hu
  apply Eval_Fun
  rintro w ⟨t,y⟩ hw
  rw [num_str_pair_cmp,pair_cmp,pair_compare]
  apply Aux.M5PartA.matEval (applyArg (applyArg (moduleEval IntProg.num_cmp_v_thm rfl)
    (applyArg (variableEval (fstPair _ _) rfl) (variableEval hu rfl)))
    (applyArg (variableEval (fstPair _ _) rfl) (variableEval hw rfl)))
  intro v' hv st
  unfold ORDERING_TYPE at hv
  subst v'
  simp only
  generalize HOL.num_cmp s t = o
  cases o <;> refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  · exact conZero rfl rfl
  · exact applyArg (f := mlstring.compare _) (applyArg (moduleEval cmpString rfl)
      (applyArg (variableEval (sndPair _ _) rfl) (variableEval hu rfl)))
      (applyArg (variableEval (sndPair _ _) rfl) (variableEval hw rfl))
  · exact conZero rfl rfl

/- HOL4: TotOrd num_str_pair_cmp -/
theorem TotOrd_num_str_pair_cmp : TotOrd num_str_pair_cmp := by
  exact misc.TotOrd_pair_cmp _ _ ⟨misc.TotOrd_num_cmp, mlstring.TotOrd_compare⟩

/- HOL4: ((a ⟶ b ⟶ ORDERING_TYPE) ⟶ LIST_TYPE a ⟶ LIST_TYPE b ⟶ ORDERING_TYPE) list_cmp list_compare_v -/
theorem list_compare_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) ORDERING_TYPE))
      list_cmp list_compare_v := by
  apply arrow3
  intro cmp xs ys
  induction xs generalizing ys with
  | nil =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    apply funStep
    intro w hw
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases ys with
    | nil =>
      rw [LIST_TYPE] at hw
      subst w
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact conZero rfl rfl
    | cons =>
      obtain ⟨v₁,v₂,rfl,_,_⟩ := hw
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact conZero rfl rfl
  | cons x xs ih =>
    apply recur
    intro c hc
    apply funStep
    intro u hu
    apply funStep
    intro w hw
    obtain ⟨v₆,v₅,rfl,hx,hxs⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases ys with
    | nil =>
      rw [LIST_TYPE] at hw
      subst w
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact conZero rfl rfl
    | cons y ys =>
      obtain ⟨v₄,v₃,rfl,hy,hys⟩ := hw
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [list_cmp,list_compare]
      apply Aux.M5PartA.matEval (applyArg (call (hc x) rfl (variableEval hx rfl))
        (variableEval hy rfl))
      intro v' hv st
      unfold ORDERING_TYPE at hv
      subst v'
      generalize cmp x y = o
      cases o <;> refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
      · exact conZero rfl rfl
      · exact appStep (appStep (call (ih ys) rfl (variableEval hc rfl))
          (variableEval hxs rfl)) (variableEval hys rfl)
      · exact conZero rfl rfl

/- HOL4: ∀x x'. str_list_cmp x x' = list_cmp compare x x' -/
theorem str_list_cmp_eq : ∀ x x', str_list_cmp x x' = list_cmp mlstring.compare x x' := by
  exact fun _ _ => rfl

/- HOL4: (LIST_TYPE STRING_TYPE ⟶ LIST_TYPE STRING_TYPE ⟶ ORDERING_TYPE) str_list_cmp str_list_cmp_v -/
theorem str_list_cmp_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE STRING_TYPE) ORDERING_TYPE)
      str_list_cmp str_list_cmp_v := by
  apply closure
  intro xs u hu
  apply Eval_Fun
  intro w ys hw
  unfold str_list_cmp
  exact applyArg (applyArg (call (list_compare_v_thm _ _ mlstring.compare) rfl
    (moduleEval cmpString rfl)) (variableEval hu rfl)) (variableEval hw rfl)

/- HOL4: TotOrd str_list_cmp -/
theorem TotOrd_str_list_cmp : TotOrd str_list_cmp := by
  exact _root_.Aux.M7PartC.listOrder _ mlstring.TotOrd_compare

/- HOL4: (EXAMPLE_FMAPPROG_EKEY_TYPE ⟶ EXAMPLE_FMAPPROG_EKEY_TYPE ⟶ ORDERING_TYPE) ekey_cmp ekey_cmp_v -/
theorem ekey_cmp_v_thm :
    Arrow EXAMPLE_FMAPPROG_EKEY_TYPE (Arrow EXAMPLE_FMAPPROG_EKEY_TYPE ORDERING_TYPE)
      ekey_cmp ekey_cmp_v := by
  apply closure
  intro x u hu
  apply Eval_Fun
  intro w y hw
  cases x <;> cases y
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact applyArg (f := mlstring.compare _) (applyArg (moduleEval cmpString rfl)
      (variableEval hs rfl)) (variableEval ht rfl)
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,t₂,rfl,ht,ht₂⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact applyArg (f := HOL.num_cmp _) (applyArg (moduleEval IntProg.num_cmp_v_thm rfl)
      (variableEval hs rfl)) (variableEval ht rfl)
  · obtain ⟨s₁,rfl,hs⟩ := hu
    obtain ⟨t₁,t₂,rfl,ht,ht₂⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,s₂,rfl,hs,hs₂⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,s₂,rfl,hs,hs₂⟩ := hu
    obtain ⟨t₁,rfl,ht⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl rfl
  · obtain ⟨s₁,s₂,rfl,hs,hs₂⟩ := hu
    obtain ⟨t₁,t₂,rfl,ht,ht₂⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [ekey_cmp]
    apply Aux.M5PartA.matEval (applyArg (applyArg (moduleEval cmpString rfl)
      (variableEval hs rfl)) (variableEval ht rfl))
    intro v' hv st
    unfold ORDERING_TYPE at hv
    subst v'
    generalize mlstring.compare _ _ = o
    cases o <;> refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
    · exact conZero rfl rfl
    · exact applyArg (f := HOL.num_cmp _) (applyArg (moduleEval IntProg.num_cmp_v_thm rfl)
        (variableEval hs₂ rfl)) (variableEval ht₂ rfl)
    · exact conZero rfl rfl

/- HOL4: (∀x. P x) ⇔ (∀s. P (KName s)) ∧ (∀n. P (KIdx n)) ∧ (∀s n. P (KBoth s n)) -/
theorem ekey_forall (P : ekey → Prop) :
    (∀ x, P x) ↔ (∀ s, P (KName s)) ∧ (∀ n, P (KIdx n)) ∧ (∀ s n, P (KBoth s n)) := by
  constructor
  · exact fun h => ⟨fun s => h _, fun n => h _, fun s n => h _⟩
  · rintro ⟨names, indices, both⟩ k
    cases k
    · apply names
    · apply indices
    · apply both

/- HOL4: TotOrd ekey_cmp -/
theorem TotOrd_ekey_cmp : TotOrd ekey_cmp := by
  obtain ⟨en,gn,tn⟩ := misc.TotOrd_num_cmp
  obtain ⟨es,gs,ts⟩ := mlstring.TotOrd_compare
  have eg : ∀ a b c d, ekey_cmp (KBoth a b) (KBoth c d) =
      pair_cmp mlstring.compare num_cmp (a,b) (c,d) := by
    intro a b c d
    simp [ekey_cmp, pair_cmp, pair_compare]
    cases mlstring.compare a c <;> rfl
  obtain ⟨ep,gp,tp⟩ := misc.TotOrd_pair_cmp _ _ ⟨mlstring.TotOrd_compare, misc.TotOrd_num_cmp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> first | simp only [eg, ep, ekey.KBoth.injEq, Prod.mk.injEq]; done | simp [ekey_cmp, en, es]
  · intro x y
    cases x <;> cases y <;> first | rw [eg,eg]; apply gp | simp [ekey_cmp, gn, gs]
  · intro x y z
    cases x <;> cases y <;> cases z <;> try (rw [eg,eg,eg]; apply tp)
    all_goals simp [ekey_cmp] <;> first | apply tn | apply ts

/- HOL4: ∀x x'.
    ekey_num_cmp x x' =
    case ekey_cmp (FST x) (FST x') of
      Less => Less
    | Equal => num_cmp (SND x) (SND x')
    | Greater => Greater -/
theorem ekey_num_cmp_eq : ∀ x x', ekey_num_cmp x x' =
    match ekey_cmp x.1 x'.1 with
    | .LESS => HOL.Less
    | .EQUAL => num_cmp x.2 x'.2
    | .GREATER => HOL.Greater := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [ekey_num_cmp, pair_cmp, pair_compare]
  <;> cases h : ekey_cmp a c <;> rfl

/- HOL4: (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM ⟶ PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM ⟶ ORDERING_TYPE)
  ekey_num_cmp ekey_num_cmp_v -/
theorem ekey_num_cmp_v_thm :
    Arrow (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)
      (Arrow (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM) ORDERING_TYPE)
      ekey_num_cmp ekey_num_cmp_v := by
  apply closure
  rintro ⟨s,x⟩ u hu
  apply Eval_Fun
  rintro w ⟨t,y⟩ hw
  rw [ekey_num_cmp,pair_cmp,pair_compare]
  apply Aux.M5PartA.matEval (applyArg (applyArg (variableEval ekey_cmp_v_thm rfl)
    (applyArg (variableEval (fstPair _ _) rfl) (variableEval hu rfl)))
    (applyArg (variableEval (fstPair _ _) rfl) (variableEval hw rfl)))
  intro v' hv st
  unfold ORDERING_TYPE at hv
  subst v'
  simp only
  generalize ekey_cmp s t = o
  cases o <;> refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  · exact conZero rfl rfl
  · exact applyArg (f := HOL.num_cmp _) (applyArg (moduleEval IntProg.num_cmp_v_thm rfl)
      (applyArg (variableEval (sndPair _ _) rfl) (variableEval hu rfl)))
      (applyArg (variableEval (sndPair _ _) rfl) (variableEval hw rfl))
  · exact conZero rfl rfl

/- HOL4: TotOrd ekey_num_cmp -/
theorem TotOrd_ekey_num_cmp : TotOrd ekey_num_cmp := by
  exact misc.TotOrd_pair_cmp _ _ ⟨TotOrd_ekey_cmp, misc.TotOrd_num_cmp⟩

/- HOL4: ∀x x'. ekey_num_list_cmp x x' = list_cmp ekey_num_cmp x x' -/
theorem ekey_num_list_cmp_eq : ∀ x x', ekey_num_list_cmp x x' = list_cmp ekey_num_cmp x x' := by
  exact fun _ _ => rfl

/- HOL4: (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM) ⟶ LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM) ⟶
 ORDERING_TYPE) ekey_num_list_cmp ekey_num_list_cmp_v -/
theorem ekey_num_list_cmp_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) ORDERING_TYPE)
      ekey_num_list_cmp ekey_num_list_cmp_v := by
  apply closure
  intro xs u hu
  apply Eval_Fun
  intro w ys hw
  unfold ekey_num_list_cmp
  exact applyArg (applyArg (call (list_compare_v_thm _ _ ekey_num_cmp) rfl
    (variableEval ekey_num_cmp_v_thm rfl)) (variableEval hu rfl)) (variableEval hw rfl)

/- HOL4: TotOrd ekey_num_list_cmp -/
theorem TotOrd_ekey_num_list_cmp : TotOrd ekey_num_list_cmp := by
  exact _root_.Aux.M7PartC.listOrder _ TotOrd_ekey_num_cmp

/- HOL4: MAP_TYPE NUM b fempty fempty_v -/
theorem fempty_v_thm (b : β → v → Prop) : MAP_TYPE NUM b fempty fempty_v := by
  unfold fempty_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop), MAP_TYPE NUM b fempty w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [IntProg.int_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, IntProg.num_cmp_v_thm, by simp [fempty, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE STRING_TYPE b fempty_0 fempty_0_v -/
theorem fempty_0_v_thm (b : β → v → Prop) : MAP_TYPE STRING_TYPE b fempty_0 fempty_0_v := by
  unfold fempty_0_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE STRING_TYPE b fempty_0 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [StringProg.compare_1_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, cmpString, by simp [fempty_0, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE (SUM_TYPE NUM STRING_TYPE) b fempty_1 fempty_1_v -/
theorem fempty_1_v_thm (b : β → v → Prop) :
    MAP_TYPE (SUM_TYPE NUM STRING_TYPE) b fempty_1 fempty_1_v := by
  unfold fempty_1_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE (SUM_TYPE NUM STRING_TYPE) b fempty_1 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [num_str_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, num_str_cmp_v_thm, by simp [fempty_1, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE (PAIR_TYPE NUM STRING_TYPE) b fempty_2 fempty_2_v -/
theorem fempty_2_v_thm (b : β → v → Prop) :
    MAP_TYPE (PAIR_TYPE NUM STRING_TYPE) b fempty_2 fempty_2_v := by
  unfold fempty_2_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE (PAIR_TYPE NUM STRING_TYPE) b fempty_2 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [num_str_pair_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, num_str_pair_cmp_v_thm, by simp [fempty_2, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE (LIST_TYPE STRING_TYPE) b fempty_3 fempty_3_v -/
theorem fempty_3_v_thm (b : β → v → Prop) :
    MAP_TYPE (LIST_TYPE STRING_TYPE) b fempty_3 fempty_3_v := by
  unfold fempty_3_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE (LIST_TYPE STRING_TYPE) b fempty_3 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [str_list_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, str_list_cmp_v_thm, by simp [fempty_3, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE b fempty_4 fempty_4_v -/
theorem fempty_4_v_thm (b : β → v → Prop) :
    MAP_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE b fempty_4 fempty_4_v := by
  unfold fempty_4_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE b fempty_4 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [ekey_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, ekey_cmp_v_thm, by simp [fempty_4, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: MAP_TYPE (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) b fempty_5 fempty_5_v -/
theorem fempty_5_v_thm (b : β → v → Prop) :
    MAP_TYPE (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) b fempty_5 fempty_5_v := by
  unfold fempty_5_v
  refine (HOL.Aux.specPick fun w : v => ∀ (β : Type) (b : β → v → Prop),
      MAP_TYPE (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) b fempty_5 w).property ?_ β b
  refine ⟨Conv (some (TypeStamp (mlit "Map") 10 0))
      [ekey_num_list_cmp_v, Conv (some (TypeStamp (mlit "Tip") 9 0)) []], ?_⟩
  intro γ c
  exact ⟨_, _, rfl, ekey_num_list_cmp_v_thm, by simp [fempty_5, mlmap.empty, MapProg.BALANCED_MAP_TYPE]⟩

/- HOL4: (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM) ⟶ FMAP_TYPE ekey_cmp EXAMPLE_FMAPPROG_EKEY_TYPE NUM)
  build_ekey_map build_ekey_map_v -/
theorem build_ekey_map_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM))
      (FMAP_TYPE ekey_cmp EXAMPLE_FMAPPROG_EKEY_TYPE NUM) build_ekey_map build_ekey_map_v := by
  have ins := MapProg.IMP_FMAP_TYPE_FUPDATE EXAMPLE_FMAPPROG_EKEY_TYPE NUM ekey_cmp _
    (MapProg.mlmap_op_v_thms EXAMPLE_FMAPPROG_EKEY_TYPE NUM NUM).2.2.2.2
  intro xs
  induction xs with
  | nil =>
    apply recur
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval (MapProg.IMP_FMAP_TYPE_ops EXAMPLE_FMAPPROG_EKEY_TYPE NUM NUM
      ekey_cmp fempty_4_v fempty_4_v ⟨fempty_4_v_thm NUM,TotOrd_ekey_cmp⟩).1 rfl
  | cons p xs ih =>
    obtain ⟨k,n⟩ := p
    apply recur
    intro t ht
    obtain ⟨_,w,rfl,⟨z,u,rfl,hz,hu⟩,hw⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [build_ekey_map]
    exact applyArg (applyArg (applyArg (moduleEval ins rfl) (call ih rfl (variableEval hw rfl)))
      (variableEval hz rfl)) (variableEval hu rfl)

/- HOL4: (FMAP_TYPE num_str_cmp (SUM_TYPE NUM STRING_TYPE) NUM ⟶ SUM_TYPE NUM STRING_TYPE ⟶ NUM ⟶ NUM) lookup_default
  lookup_default_v -/
theorem lookup_default_v_thm :
    Arrow (FMAP_TYPE num_str_cmp (SUM_TYPE NUM STRING_TYPE) NUM)
      (Arrow (SUM_TYPE NUM STRING_TYPE) (Arrow NUM NUM)) lookup_default lookup_default_v := by
  have look := MapProg.IMP_FMAP_TYPE_FLOOKUP (SUM_TYPE NUM STRING_TYPE) NUM num_str_cmp _
    (MapProg.mlmap_op_v_thms NUM (SUM_TYPE NUM STRING_TYPE) NUM).1
  apply closure
  intro m t ht
  apply Eval_Fun
  intro u k hu
  apply Eval_Fun
  intro z n hz
  unfold lookup_default
  refine optionResult (applyArg (applyArg (moduleEval look rfl) (variableEval ht rfl))
    (variableEval hu rfl)) ?_
  intro w hw
  cases he : FLOOKUP m k with
  | none =>
    rw [he,OPTION_TYPE] at hw
    subst w
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    exact variableEval hz rfl
  | some y =>
    rw [he] at hw
    obtain ⟨j,rfl,hj⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    exact variableEval hj rfl

/- HOL4: (FMAP_TYPE str_list_cmp (LIST_TYPE STRING_TYPE) NUM ⟶ LIST_TYPE (LIST_TYPE STRING_TYPE) ⟶
 FMAP_TYPE str_list_cmp (LIST_TYPE STRING_TYPE) NUM) delete_keys delete_keys_v -/
theorem delete_keys_v_thm :
    Arrow (FMAP_TYPE str_list_cmp (LIST_TYPE STRING_TYPE) NUM)
      (Arrow (LIST_TYPE (LIST_TYPE STRING_TYPE)) (FMAP_TYPE str_list_cmp (LIST_TYPE STRING_TYPE) NUM))
      delete_keys delete_keys_v := by
  have del := MapProg.IMP_FMAP_TYPE_DOMSUB (LIST_TYPE STRING_TYPE) NUM str_list_cmp _
    (MapProg.mlmap_op_v_thms (LIST_TYPE STRING_TYPE) NUM NUM).2.2.2.1
  intro m
  let A := FMAP_TYPE str_list_cmp (LIST_TYPE STRING_TYPE) NUM
  apply allArgs (W := fun xs => Arr (LIST_TYPE (LIST_TYPE STRING_TYPE) xs) (A (delete_keys m xs)))
  intro xs
  induction xs generalizing m with
  | nil =>
    apply recur
    intro t ht
    apply funStep
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval ht rfl
  | cons k xs ih =>
    apply recur
    intro t ht
    apply funStep
    intro u hu
    obtain ⟨z,w,rfl,hz,hw⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [delete_keys]
    exact appStep (call (ih (fdomsub m k)) rfl (applyArg (applyArg (moduleEval del rfl)
      (variableEval ht rfl)) (variableEval hz rfl))) (variableEval hw rfl)

/- HOL4: (FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE ⟶
 FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE ⟶
 FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE) merge_maps merge_maps_v -/
theorem merge_maps_v_thm :
    Arrow (FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE)
      (Arrow (FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE)
        (FMAP_TYPE ekey_num_list_cmp (LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)) STRING_TYPE))
      merge_maps merge_maps_v := by
  let A := LIST_TYPE (PAIR_TYPE EXAMPLE_FMAPPROG_EKEY_TYPE NUM)
  have un := MapProg.IMP_FMAP_TYPE_FUNION A STRING_TYPE ekey_num_list_cmp _
    (MapProg.mlmap_op_v_thms A STRING_TYPE NUM).2.2.1
  apply closure
  intro m t ht
  apply Eval_Fun
  intro u n hu
  unfold merge_maps
  exact applyArg (applyArg (moduleEval un rfl) (variableEval ht rfl)) (variableEval hu rfl)

/- HOL4: (FMAP_TYPE compare STRING_TYPE (FMAP_TYPE num_cmp NUM STRING_TYPE) ⟶ STRING_TYPE ⟶ NUM ⟶ STRING_TYPE ⟶
 FMAP_TYPE compare STRING_TYPE (FMAP_TYPE num_cmp NUM STRING_TYPE)) insert_inner insert_inner_v -/
theorem insert_inner_v_thm :
    Arrow (FMAP_TYPE mlstring.compare STRING_TYPE (FMAP_TYPE num_cmp NUM STRING_TYPE))
      (Arrow STRING_TYPE (Arrow NUM (Arrow STRING_TYPE
        (FMAP_TYPE mlstring.compare STRING_TYPE (FMAP_TYPE num_cmp NUM STRING_TYPE)))))
      insert_inner insert_inner_v := by
  let A := FMAP_TYPE num_cmp NUM STRING_TYPE
  have look := MapProg.IMP_FMAP_TYPE_FLOOKUP STRING_TYPE A mlstring.compare _
    (MapProg.mlmap_op_v_thms A STRING_TYPE NUM).1
  have ins := MapProg.IMP_FMAP_TYPE_FUPDATE STRING_TYPE A mlstring.compare _
    (MapProg.mlmap_op_v_thms STRING_TYPE A NUM).2.2.2.2
  have put := MapProg.IMP_FMAP_TYPE_FUPDATE NUM STRING_TYPE num_cmp _
    (MapProg.mlmap_op_v_thms NUM STRING_TYPE NUM).2.2.2.2
  have empty := (MapProg.IMP_FMAP_TYPE_ops NUM STRING_TYPE NUM num_cmp fempty_v fempty_v
    ⟨fempty_v_thm STRING_TYPE,misc.TotOrd_num_cmp⟩).1
  apply closure
  intro m t ht
  apply Eval_Fun
  intro u outer hu
  apply Eval_Fun
  intro z k hz
  apply Eval_Fun
  intro i str hi
  unfold insert_inner
  refine optionResult (applyArg (applyArg (moduleEval look rfl) (variableEval ht rfl))
    (variableEval hu rfl)) ?_
  intro w hw
  cases he : FLOOKUP m outer with
  | none =>
    rw [he,OPTION_TYPE] at hw
    subst w
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    dsimp only
    exact applyArg (applyArg (applyArg (moduleEval ins rfl) (variableEval ht rfl))
      (variableEval hu rfl)) (applyArg (applyArg (applyArg (moduleEval put rfl)
        (variableEval empty rfl)) (variableEval hz rfl)) (variableEval hi rfl))
  | some y =>
    rw [he] at hw
    obtain ⟨j,rfl,hj⟩ := hw
    refine ⟨fun _ => rfl,_,_,fun _ => rfl,?_⟩
    dsimp only
    exact applyArg (applyArg (applyArg (moduleEval ins rfl) (variableEval ht rfl))
      (variableEval hu rfl)) (applyArg (applyArg (applyArg (moduleEval put rfl)
        (variableEval hj rfl)) (variableEval hz rfl)) (variableEval hi rfl))

end SpecificationTheorems

end example_fmapProg

