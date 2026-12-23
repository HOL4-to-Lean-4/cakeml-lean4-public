/-
  Auxiliary (part B of the saved certificates): types, constructor rules and matching lemmas for `MlPmatchDemo`.
-/
import CakeML.Aux.MCUPartB.Rules
import CakeML.Translator.MlPmatchDemo
import CakeML.Characteristic.CfLetAuto

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE ml_pmatch_demo
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem demoExpList : ml_pmatch_demo.Aux.ML_PMATCH_DEMO_EXP_TYPEList = LIST_TYPE ML_PMATCH_DEMO_EXP_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_EXP_TYPEList, LIST_TYPE]
  | cons x l ih => funext u; simp only [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_EXP_TYPEList, LIST_TYPE, ih]

theorem demoTypeList : ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList = LIST_TYPE ML_PMATCH_DEMO_TYPE_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList, LIST_TYPE]
  | cons x l ih => funext u; simp only [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList, LIST_TYPE, ih]

theorem strEqType : EqualityType STRING_TYPE := (EqualityType_NUM_BOOL (α := Fin 8) (β := Fin 8)).2.2.2.2.2.1

mutual
theorem demoTypeEq : ∀ x, EqualityType_at ML_PMATCH_DEMO_TYPE_TYPE x
  | .Tyvar s => by
    have hs := (EqualityType_eq_at STRING_TYPE).mp strEqType s
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [ML_PMATCH_DEMO_TYPE_TYPE] at hu
      obtain ⟨y, rfl, hy⟩ := hu
      simp [no_closures, hs.1 y hy]
    all_goals
      rintro u y w ⟨hu, hw⟩
      rw [ML_PMATCH_DEMO_TYPE_TYPE] at hu
      obtain ⟨y1, rfl, hy1⟩ := hu
      cases y <;> rw [ML_PMATCH_DEMO_TYPE_TYPE] at hw
    · obtain ⟨y2, rfl, hy2⟩ := hw
      simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩]
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp
    · obtain ⟨y2, rfl, hy2⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type, hs.2.2 _ _ _ ⟨hy1, hy2⟩]
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type]
  | .Tyapp s l => by
    have hs := (EqualityType_eq_at STRING_TYPE).mp strEqType s
    have hl := demoTypeEqs l
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [ML_PMATCH_DEMO_TYPE_TYPE] at hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      rw [ML_PMATCH_DEMO_TYPE_TYPE] at hu
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> rw [ML_PMATCH_DEMO_TYPE_TYPE] at hw
    · obtain ⟨y2, rfl, hy2⟩ := hw
      simp
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩]
    · obtain ⟨y2, rfl, hy2⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type]
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type, hs.2.2 _ _ _ ⟨hy1, hy2⟩,
        hl.2.2 _ _ _ ⟨hz1, hy3⟩]
theorem demoTypeEqs : ∀ x, EqualityType_at ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList x
  | [] => by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hu
      subst hu
      simp [no_closures]
    all_goals
      rintro u y w ⟨hu, hw⟩
      rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hu
      subst hu
      cases y <;> rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hw
    · subst hw; simp
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp
    · subst hw; simp [types_match, types_match_list, ctor_same_type, same_type]
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type]
  | t :: l => by
    have hs := demoTypeEq t
    have hl := demoTypeEqs l
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hu
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> rw [ml_pmatch_demo.Aux.ML_PMATCH_DEMO_TYPE_TYPEList] at hw
    · subst hw; simp
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩]
    · subst hw; simp [types_match, types_match_list, ctor_same_type, same_type]
    · obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw
      simp [types_match, types_match_list, ctor_same_type, same_type, hs.2.2 _ _ _ ⟨hy1, hy2⟩,
        hl.2.2 _ _ _ ⟨hz1, hy3⟩]
end

theorem demoTermEqAt : ∀ x, EqualityType_at ML_PMATCH_DEMO_TERM_TYPE x := by
  intro x
  induction x with
  | Vart s t =>
    have hs := (EqualityType_eq_at STRING_TYPE).mp strEqType s
    have hl := demoTypeEq t
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw <;>
        simp [types_match, types_match_list, ctor_same_type, same_type] <;>
        simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩, hs.2.2 _ _ _ ⟨hy1, hy2⟩, hl.2.2 _ _ _ ⟨hz1, hy3⟩]
  | Const s t =>
    have hs := (EqualityType_eq_at STRING_TYPE).mp strEqType s
    have hl := demoTypeEq t
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw <;>
        simp [types_match, types_match_list, ctor_same_type, same_type] <;>
        simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩, hs.2.2 _ _ _ ⟨hy1, hy2⟩, hl.2.2 _ _ _ ⟨hz1, hy3⟩]
  | Comb s t hs hl =>
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw <;>
        simp [types_match, types_match_list, ctor_same_type, same_type] <;>
        simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩, hs.2.2 _ _ _ ⟨hy1, hy2⟩, hl.2.2 _ _ _ ⟨hz1, hy3⟩]
  | Abs s t hs hl =>
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨y, z, rfl, hy, hz⟩ := hu
      simp [no_closures, hs.1 y hy, hl.1 z hz]
    all_goals
      rintro u y w ⟨hu, hw⟩
      obtain ⟨y1, z1, rfl, hy1, hz1⟩ := hu
      cases y <;> obtain ⟨y2, y3, rfl, hy2, hy3⟩ := hw <;>
        simp [types_match, types_match_list, ctor_same_type, same_type] <;>
        simp [hs.2.1 _ _ _ ⟨hy1, hy2⟩, hl.2.1 _ _ _ ⟨hz1, hy3⟩, hs.2.2 _ _ _ ⟨hy1, hy2⟩, hl.2.2 _ _ _ ⟨hz1, hy3⟩]

theorem demoTermEq : EqualityType ML_PMATCH_DEMO_TERM_TYPE := (EqualityType_eq_at _).mpr demoTermEqAt

/-! rules -/
section
variable {α β : Type} {env : sem_env v} {a b c d e : ast.exp}

theorem redE {A : α → v → Prop} {l r : tree α} {x : α}
    (h : getName env.c (Short (mlit "Red")) = some (3, TypeStamp (mlit "Red") 3 1))
    (ha : Eval env a (ML_PMATCH_DEMO_TREE_TYPE A l)) (hb : Eval env b (A x))
    (hc : Eval env c (ML_PMATCH_DEMO_TREE_TYPE A r)) :
    Eval env (ast.Con (some (Short (mlit "Red"))) [a, b, c]) (ML_PMATCH_DEMO_TREE_TYPE A (.Red l x r)) :=
  con3 h ha hb hc fun u v w hu hv hw => ⟨u, v, w, rfl, hu, hv, hw⟩

theorem blackE {A : α → v → Prop} {l r : tree α} {x : α}
    (h : getName env.c (Short (mlit "Black")) = some (3, TypeStamp (mlit "Black") 3 2))
    (ha : Eval env a (ML_PMATCH_DEMO_TREE_TYPE A l)) (hb : Eval env b (A x))
    (hc : Eval env c (ML_PMATCH_DEMO_TREE_TYPE A r)) :
    Eval env (ast.Con (some (Short (mlit "Black"))) [a, b, c]) (ML_PMATCH_DEMO_TREE_TYPE A (.Black l x r)) :=
  con3 h ha hb hc fun u v w hu hv hw => ⟨u, v, w, rfl, hu, hv, hw⟩

theorem combE {s t : term}
    (h : getName env.c (Short (mlit "Comb")) = some (2, TypeStamp (mlit "Comb") 6 2))
    (ha : Eval env a (ML_PMATCH_DEMO_TERM_TYPE s)) (hb : Eval env b (ML_PMATCH_DEMO_TERM_TYPE t)) :
    Eval env (ast.Con (some (Short (mlit "Comb"))) [a, b]) (ML_PMATCH_DEMO_TERM_TYPE (.Comb s t)) :=
  con2 h ha hb fun u v hu hv => ⟨u, v, rfl, hu, hv⟩

theorem absTermE {s t : term}
    (h : getName env.c (Short (mlit "Abs")) = some (2, TypeStamp (mlit "Abs") 6 3))
    (ha : Eval env a (ML_PMATCH_DEMO_TERM_TYPE s)) (hb : Eval env b (ML_PMATCH_DEMO_TERM_TYPE t)) :
    Eval env (ast.Con (some (Short (mlit "Abs"))) [a, b]) (ML_PMATCH_DEMO_TERM_TYPE (.Abs s t)) :=
  con2 h ha hb fun u v hu hv => ⟨u, v, rfl, hu, hv⟩

/-- a pair of variables evaluates to the pair of their values -/
theorem pairV {n m : «namespace».id mlstring mlstring} {x y : v} (h : getName env.v n = some x)
    (g : getName env.v m = some y) :
    Eval env (ast.Con none [ast.Var n, ast.Var m]) (fun u => u = Conv none [x, y]) := by
  refine Eval_Con_NONE env _ [(fun u => u = x, ast.Var n), (fun u => u = y, ast.Var m)]
    ⟨⟨varE h rfl, varE g rfl, trivial⟩, ?_⟩
  rintro (_ | ⟨u, _ | ⟨w, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
  rw [hv.1, hv.2]

theorem matPair {n m : «namespace».id mlstring mlstring} {x y : v} {ps : List (pat × ast.exp)}
    {bs : List (varN × v)} {d : ast.exp} {Q : v → Prop} (h : getName env.v n = some x)
    (g : getName env.v m = some y) (h1 : pick env.c (Conv none [x, y]) ps = some (bs, d))
    (h2 : ml_translator.Eval (Aux.M7PartE.bindAll bs env) d Q) : ml_translator.Eval env (ast.Mat (ast.Con none [ast.Var n, ast.Var m]) ps) Q :=
  matE (pairV h g) fun _ hu => ⟨bs, d, by rw [hu]; exact h1, h2⟩

/-- a case expression with one pattern and a default -/
theorem pick2_ok {c : «namespace» mlstring mlstring (Nat × stamp)} {w : v} {p : pat} {n : mlstring}
    {bs : List (varN × v)} (hn : nodup (pat_bindings p) = true) (h : pm c p w [] = .ok bs) :
    pick c w [(p, d), (ast.Pvar n, e)] = some (bs, d) := by
  rw [pick, hn, h]; rfl

theorem pick2_no {c : «namespace» mlstring mlstring (Nat × stamp)} {w : v} {p : pat} {n : mlstring}
    (hn : nodup (pat_bindings p) = true) (h : pm c p w [] = .no) :
    pick c w [(p, d), (ast.Pvar n, e)] = some ([(n, w)], e) := by
  rw [pick, hn, h]; rfl
end

end Aux.MCUPartB
