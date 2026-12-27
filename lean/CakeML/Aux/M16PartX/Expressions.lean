import CakeML.Aux.M16PartX.Operations

noncomputable section
open Classical HOL semanticPrimitives ml_translator std_prelude hol_baseProg
open AstProg explorerProg from_labProg
namespace Aux.M16PartX
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem BVI_EXP_v_aux_1_eq (l : List bvi.exp) :
    BVI_EXP_v_aux_1 l = LIST_v BVI_EXP_v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [BVI_EXP_v_aux_1, LIST_v, ih]
    rfl

theorem BVL_EXP_v_aux_1_eq (l : List bvl.exp) :
    BVL_EXP_v_aux_1 l = LIST_v BVL_EXP_v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [BVL_EXP_v_aux_1, LIST_v, ih]
    rfl

theorem CLOSLANG_EXP_v_aux_1_eq (l : List closLang.exp) :
    CLOSLANG_EXP_v_aux_1 l = LIST_v CLOSLANG_EXP_v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [CLOSLANG_EXP_v_aux_1, LIST_v, ih]
    rfl

theorem BVI_EXP_v_aux_2_eq (o : Option bvi.exp) :
    BVI_EXP_v_aux_2 o = OPTION_v BVI_EXP_v o := by
  cases o <;> rfl

theorem CLOSLANG_EXP_v_aux_2_eq (l : List (Nat × closLang.exp)) :
    CLOSLANG_EXP_v_aux_2 l = LIST_v (PAIR_v NUM_v CLOSLANG_EXP_v) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨_, _⟩ := a
    rw [CLOSLANG_EXP_v_aux_2, LIST_v, ih]
    rfl

def fields_BVI_EXP_v : Nat → bvi.exp → List v → Prop
  | 0, y, ys => ∃ n, y = .Var n ∧ ys = [NUM_v n]
  | 1, y, ys => ∃ e e0 e1, y = .If e e0 e1 ∧ ys = [BVI_EXP_v e, BVI_EXP_v e0, BVI_EXP_v e1]
  | 2, y, ys => ∃ l e, y = .Let l e ∧ ys = [BVI_EXP_v_aux_1 l, BVI_EXP_v e]
  | 3, y, ys => ∃ e, y = .Raise e ∧ ys = [BVI_EXP_v e]
  | 4, y, ys => ∃ e, y = .Tick e ∧ ys = [BVI_EXP_v e]
  | 5, y, ys => ∃ n o0 l o, y = .Call n o0 l o ∧ ys = [NUM_v n, OPTION_v NUM_v o0, BVI_EXP_v_aux_1 l, BVI_EXP_v_aux_2 o]
  | 6, y, ys => ∃ n n0, y = .Force n n0 ∧ ys = [NUM_v n, NUM_v n0]
  | 7, y, ys => ∃ o l, y = .Op o l ∧ ys = [CLOSLANG_OP_v o, BVI_EXP_v_aux_1 l]
  | 8, y, ys => ∃ n1 n0 n l e, y = .LetCall n1 n0 n l e ∧ ys = [NUM_v n1, NUM_v n0, NUM_v n, BVI_EXP_v_aux_1 l, BVI_EXP_v e]
  | 9, y, ys => ∃ l, y = .Return l ∧ ys = [BVI_EXP_v_aux_1 l]
  | _, _, _ => False

theorem describes_BVI_EXP_v : Describes BVI_EXP_v 99 fields_BVI_EXP_v := by
  intro y
  cases y <;> rw [BVI_EXP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_BVI_EXP_v]
  all_goals first | exact ⟨_,rfl, rfl⟩ | exact ⟨_,_,_,rfl, rfl⟩ | exact ⟨_,_,rfl, rfl⟩ | exact ⟨_,_,_,_,rfl, rfl⟩ | exact ⟨_,_,_,_,_,rfl, rfl⟩

theorem valid_BVI_EXP_v (x : bvi.exp) : Valid BVI_EXP_v BVI_EXP_TYPE x := by
  induction x using (_root_.measure (sizeOf : bvi.exp → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | Var n =>
      have h0 := validNum n
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, h0.graph]
      · simp [BVI_EXP_v, cleanConv, h0.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | If e e0 e1 =>
      have h0 := ih e (by simp_wf <;> omega)
      have h1 := ih e0 (by simp_wf <;> omega)
      have h2 := ih e1 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [BVI_EXP_v, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
    | Let l e =>
      have h0 := validList (f := BVI_EXP_v) (r := BVI_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      have h1 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, BVI_EXP_v_aux_1_eq, h0.graph, h1.graph]
      · simp [BVI_EXP_v, BVI_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVI_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching]
    | Raise e =>
      have h0 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, h0.graph]
      · simp [BVI_EXP_v, cleanConv, h0.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | Tick e =>
      have h0 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, h0.graph]
      · simp [BVI_EXP_v, cleanConv, h0.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | Call n o0 l o =>
      have h0 := validNum n
      have h1 := validOption o0 (fun z0 _ => validNum z0)
      have h2 := validList (f := BVI_EXP_v) (r := BVI_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      have h3 := validOption (f := BVI_EXP_v) (r := BVI_EXP_TYPE) o (fun a ha => ih a (by subst o; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, BVI_EXP_v_aux_1_eq, BVI_EXP_v_aux_2_eq, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [BVI_EXP_v, BVI_EXP_v_aux_1_eq, BVI_EXP_v_aux_2_eq, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVI_EXP_v_aux_1_eq, BVI_EXP_v_aux_2_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | Force n n0 =>
      have h0 := validNum n
      have h1 := validNum n0
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, h0.graph, h1.graph]
      · simp [BVI_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Op o l =>
      have h0 := valid_CLOSLANG_OP_v o
      have h1 := validList (f := BVI_EXP_v) (r := BVI_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, BVI_EXP_v_aux_1_eq, h0.graph, h1.graph]
      · simp [BVI_EXP_v, BVI_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVI_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching]
    | LetCall n1 n0 n l e =>
      have h0 := validNum n1
      have h1 := validNum n0
      have h2 := validNum n
      have h3 := validList (f := BVI_EXP_v) (r := BVI_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      have h4 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, BVI_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, ← and_assoc]
      · simp [BVI_EXP_v, BVI_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVI_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching]
    | Return l =>
      have h0 := validList (f := BVI_EXP_v) (r := BVI_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVI_EXP_TYPE, BVI_EXP_v, BVI_EXP_v_aux_1_eq, h0.graph]
      · simp [BVI_EXP_v, BVI_EXP_v_aux_1_eq, cleanConv, h0.clean]
      · rw [BVI_EXP_v]
        apply compareFields describes_BVI_EXP_v
        intro y ys hy
        rw [fields_BVI_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, BVI_EXP_v_aux_1_eq, h0.inj, h0.matching]

def fields_BVL_EXP_v : Nat → bvl.exp → List v → Prop
  | 0, y, ys => ∃ n, y = .Var n ∧ ys = [NUM_v n]
  | 1, y, ys => ∃ e e0 e1, y = .If e e0 e1 ∧ ys = [BVL_EXP_v e, BVL_EXP_v e0, BVL_EXP_v e1]
  | 2, y, ys => ∃ l e, y = .Let l e ∧ ys = [BVL_EXP_v_aux_1 l, BVL_EXP_v e]
  | 3, y, ys => ∃ e, y = .Raise e ∧ ys = [BVL_EXP_v e]
  | 4, y, ys => ∃ e e0, y = .Handle e e0 ∧ ys = [BVL_EXP_v e, BVL_EXP_v e0]
  | 5, y, ys => ∃ e, y = .Tick e ∧ ys = [BVL_EXP_v e]
  | 6, y, ys => ∃ n o l, y = .Call n o l ∧ ys = [NUM_v n, OPTION_v NUM_v o, BVL_EXP_v_aux_1 l]
  | 7, y, ys => ∃ n n0, y = .Force n n0 ∧ ys = [NUM_v n, NUM_v n0]
  | 8, y, ys => ∃ o l, y = .Op o l ∧ ys = [CLOSLANG_OP_v o, BVL_EXP_v_aux_1 l]
  | _, _, _ => False

theorem describes_BVL_EXP_v : Describes BVL_EXP_v 98 fields_BVL_EXP_v := by
  intro y
  cases y <;> rw [BVL_EXP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_BVL_EXP_v]
  all_goals first | exact ⟨_,rfl, rfl⟩ | exact ⟨_,_,_,rfl, rfl⟩ | exact ⟨_,_,rfl, rfl⟩

theorem valid_BVL_EXP_v (x : bvl.exp) : Valid BVL_EXP_v BVL_EXP_TYPE x := by
  induction x using (_root_.measure (sizeOf : bvl.exp → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | Var n =>
      have h0 := validNum n
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph]
      · simp [BVL_EXP_v, cleanConv, h0.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | If e e0 e1 =>
      have h0 := ih e (by simp_wf <;> omega)
      have h1 := ih e0 (by simp_wf <;> omega)
      have h2 := ih e1 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [BVL_EXP_v, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
    | Let l e =>
      have h0 := validList (f := BVL_EXP_v) (r := BVL_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      have h1 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, BVL_EXP_v_aux_1_eq, h0.graph, h1.graph]
      · simp [BVL_EXP_v, BVL_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVL_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching]
    | Raise e =>
      have h0 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph]
      · simp [BVL_EXP_v, cleanConv, h0.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | Handle e e0 =>
      have h0 := ih e (by simp_wf <;> omega)
      have h1 := ih e0 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph, h1.graph]
      · simp [BVL_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Tick e =>
      have h0 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph]
      · simp [BVL_EXP_v, cleanConv, h0.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching]
    | Call n o l =>
      have h0 := validNum n
      have h1 := validOption o (fun z0 _ => validNum z0)
      have h2 := validList (f := BVL_EXP_v) (r := BVL_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, BVL_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [BVL_EXP_v, BVL_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVL_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
    | Force n n0 =>
      have h0 := validNum n
      have h1 := validNum n0
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, h0.graph, h1.graph]
      · simp [BVL_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Op o l =>
      have h0 := valid_CLOSLANG_OP_v o
      have h1 := validList (f := BVL_EXP_v) (r := BVL_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [BVL_EXP_TYPE, BVL_EXP_v, BVL_EXP_v_aux_1_eq, h0.graph, h1.graph]
      · simp [BVL_EXP_v, BVL_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean]
      · rw [BVL_EXP_v]
        apply compareFields describes_BVL_EXP_v
        intro y ys hy
        rw [fields_BVL_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, BVL_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching]

theorem valid_BACKEND_COMMON_TRA_v (x : backend_common.tra) : Valid BACKEND_COMMON_TRA_v BACKEND_COMMON_TRA_TYPE x := by
  induction x using (_root_.measure (sizeOf : backend_common.tra → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | SourceLoc n n0 n1 n2 =>
      have h0 := validNum n
      have h1 := validNum n0
      have h2 := validNum n1
      have h3 := validNum n2
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [BACKEND_COMMON_TRA_TYPE, BACKEND_COMMON_TRA_v, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [BACKEND_COMMON_TRA_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · cases y <;> simp only [BACKEND_COMMON_TRA_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | Cons t n =>
      have h0 := ih t (by simp_wf <;> omega)
      have h1 := validNum n
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [BACKEND_COMMON_TRA_TYPE, BACKEND_COMMON_TRA_v, h0.graph, h1.graph]
      · simp [BACKEND_COMMON_TRA_v, cleanConv, h0.clean, h1.clean]
      · cases y <;> simp only [BACKEND_COMMON_TRA_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Union t t0 =>
      have h0 := ih t (by simp_wf <;> omega)
      have h1 := ih t0 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [BACKEND_COMMON_TRA_TYPE, BACKEND_COMMON_TRA_v, h0.graph, h1.graph]
      · simp [BACKEND_COMMON_TRA_v, cleanConv, h0.clean, h1.clean]
      · cases y <;> simp only [BACKEND_COMMON_TRA_v] <;> apply tagged <;> intro ht <;> try contradiction
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | _ =>
      refine ⟨fun w => ?_, ?_, fun y => ?_⟩
      · simp [BACKEND_COMMON_TRA_TYPE, BACKEND_COMMON_TRA_v]
      · simp [BACKEND_COMMON_TRA_v, cleanConv]
      · cases y <;> simp [BACKEND_COMMON_TRA_v, types_match, ctor_same_type, same_type, types_match_list]

def fields_CLOSLANG_EXP_v : Nat → closLang.exp → List v → Prop
  | 0, y, ys => ∃ t n, y = .Var t n ∧ ys = [BACKEND_COMMON_TRA_v t, NUM_v n]
  | 1, y, ys => ∃ t e e0 e1, y = .If t e e0 e1 ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e, CLOSLANG_EXP_v e0, CLOSLANG_EXP_v e1]
  | 2, y, ys => ∃ t l e, y = .Let t l e ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v_aux_1 l, CLOSLANG_EXP_v e]
  | 3, y, ys => ∃ t e, y = .Raise t e ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e]
  | 4, y, ys => ∃ t e e0, y = .Handle t e e0 ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e, CLOSLANG_EXP_v e0]
  | 5, y, ys => ∃ t e, y = .Tick t e ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_EXP_v e]
  | 6, y, ys => ∃ t n0 n l, y = .Call t n0 n l ∧ ys = [BACKEND_COMMON_TRA_v t, NUM_v n0, NUM_v n, CLOSLANG_EXP_v_aux_1 l]
  | 7, y, ys => ∃ t o e l, y = .App t o e l ∧ ys = [BACKEND_COMMON_TRA_v t, OPTION_v NUM_v o, CLOSLANG_EXP_v e, CLOSLANG_EXP_v_aux_1 l]
  | 8, y, ys => ∃ m o0 o n e, y = .Fn m o0 o n e ∧ ys = [STRING_v m, OPTION_v NUM_v o0, OPTION_v (LIST_v NUM_v) o, NUM_v n, CLOSLANG_EXP_v e]
  | 9, y, ys => ∃ l0 o0 o l e, y = .Letrec l0 o0 o l e ∧ ys = [LIST_v STRING_v l0, OPTION_v NUM_v o0, OPTION_v (LIST_v NUM_v) o, CLOSLANG_EXP_v_aux_2 l, CLOSLANG_EXP_v e]
  | 10, y, ys => ∃ t o l, y = .Op t o l ∧ ys = [BACKEND_COMMON_TRA_v t, CLOSLANG_OP_v o, CLOSLANG_EXP_v_aux_1 l]
  | _, _, _ => False

theorem describes_CLOSLANG_EXP_v : Describes CLOSLANG_EXP_v 100 fields_CLOSLANG_EXP_v := by
  intro y
  cases y <;> rw [CLOSLANG_EXP_v] <;> refine ⟨_, _, _, rfl, ?_⟩
  all_goals rw [fields_CLOSLANG_EXP_v]
  all_goals first | exact ⟨_,_,rfl, rfl⟩ | exact ⟨_,_,_,_,rfl, rfl⟩ | exact ⟨_,_,_,rfl, rfl⟩ | exact ⟨_,_,_,_,_,rfl, rfl⟩

theorem valid_CLOSLANG_EXP_v (x : closLang.exp) : Valid CLOSLANG_EXP_v CLOSLANG_EXP_TYPE x := by
  induction x using (_root_.measure (sizeOf : closLang.exp → Nat)).wf.induction with
  | h x ih =>
    cases x with
    | Var t n =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := validNum n
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | If t e e0 e1 =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := ih e (by simp_wf <;> omega)
      have h2 := ih e0 (by simp_wf <;> omega)
      have h3 := ih e1 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | Let t l e =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := validList (f := CLOSLANG_EXP_v) (r := CLOSLANG_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      have h2 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, CLOSLANG_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
    | Raise t e =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Handle t e e0 =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := ih e (by simp_wf <;> omega)
      have h2 := ih e0 (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]
    | Tick t e =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching]
    | Call t n0 n l =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := validNum n0
      have h2 := validNum n
      have h3 := validList (f := CLOSLANG_EXP_v) (r := CLOSLANG_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, CLOSLANG_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | App t o e l =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := validOption o (fun z0 _ => validNum z0)
      have h2 := ih e (by simp_wf <;> omega)
      have h3 := validList (f := CLOSLANG_EXP_v) (r := CLOSLANG_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, h3.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, CLOSLANG_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching]
    | Fn m o0 o n e =>
      have h0 := validString m
      have h1 := validOption o0 (fun z0 _ => validNum z0)
      have h2 := validOption o (fun z0 _ => validList z0 (fun z1 _ => validNum z1))
      have h3 := validNum n
      have h4 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching]
    | Letrec l0 o0 o l e =>
      have h0 := validList l0 (fun z0 _ => validString z0)
      have h1 := validOption o0 (fun z0 _ => validNum z0)
      have h2 := validOption o (fun z0 _ => validList z0 (fun z1 _ => validNum z1))
      have h3 := validList (f := PAIR_v NUM_v CLOSLANG_EXP_v) (r := PAIR_TYPE NUM CLOSLANG_EXP_TYPE) l (by
          rintro ⟨k, a⟩ ha
          exact validPair (validNum k) (ih a (by have h := List.sizeOf_lt_of_mem ha; simp at h; simp_wf <;> omega)))
      have h4 := ih e (by simp_wf <;> omega)
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_2_eq, h0.graph, h1.graph, h2.graph, h3.graph, h4.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_2_eq, cleanConv, h0.clean, h1.clean, h2.clean, h3.clean, h4.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, CLOSLANG_EXP_v_aux_2_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching, h3.inj, h3.matching, h4.inj, h4.matching]
    | Op t o l =>
      have h0 := valid_BACKEND_COMMON_TRA_v t
      have h1 := valid_CLOSLANG_OP_v o
      have h2 := validList (f := CLOSLANG_EXP_v) (r := CLOSLANG_EXP_TYPE) l (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; simp_wf <;> omega))
      refine ⟨fun w => ?_, ?_, ?_⟩
      · simp [CLOSLANG_EXP_TYPE, CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, h0.graph, h1.graph, h2.graph, ← and_assoc]
      · simp [CLOSLANG_EXP_v, CLOSLANG_EXP_v_aux_1_eq, cleanConv, h0.clean, h1.clean, h2.clean]
      · rw [CLOSLANG_EXP_v]
        apply compareFields describes_CLOSLANG_EXP_v
        intro y ys hy
        rw [fields_CLOSLANG_EXP_v] at hy
        obtain ⟨_,_,_,rfl, rfl⟩ := hy
        simp [types_match_list, CLOSLANG_EXP_v_aux_1_eq, h0.inj, h0.matching, h1.inj, h1.matching, h2.inj, h2.matching]

end Aux.M16PartX
