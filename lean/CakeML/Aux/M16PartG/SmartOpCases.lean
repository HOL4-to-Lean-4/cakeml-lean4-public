import CakeML.Compiler.Backend.BvlConst

namespace Aux.M16PartG
open HOL Classical bvl_const
open closLang (IntOp int_op BlockOp ElemAt)

-- Normalize the backend's simultaneous matches to the nested option cases
-- used by the translator. Restrict these rules to the backend matchers.
@[simp] theorem simpleCases (x : Option Int) (f : Int → bvl.exp) (d : Option Int → bvl.exp) :
    SmartOp2_pmatch.match_1 (fun _ => bvl.exp) x f d =
      match x with
      | none => d none
      | some i => f i := by
  cases x <;> rfl

@[simp] theorem constCases (x : Option (closLang.op × bvl.exp × Int))
    (f : closLang.op → bvl.exp → Int → bvl.exp)
    (d : Option (closLang.op × bvl.exp × Int) → bvl.exp) :
    SmartOp2_pmatch.match_3 (fun _ => bvl.exp) x f d =
      match x with
      | none => d none
      | some p => f p.1 p.2.1 p.2.2 := by
  cases x <;> rfl

@[simp] theorem constPairCases (x y : Option (closLang.op × bvl.exp × Int))
    (f : closLang.op → bvl.exp → Int → closLang.op → bvl.exp → Int → bvl.exp)
    (d : Option (closLang.op × bvl.exp × Int) → Option (closLang.op × bvl.exp × Int) → bvl.exp) :
    SmartOp2.match_3 (fun _ _ => bvl.exp) x y f d =
      match x with
      | none => d none y
      | some p =>
        match y with
        | none => d (some p) none
        | some q => f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
  cases x <;> cases y <;> rfl

@[simp] theorem intPairCases (x y : Option Int)
    (f : Int → Int → bvl.exp) (d : Option Int → Option Int → bvl.exp) :
    SmartOp2.match_9 (fun _ _ => bvl.exp) x y f d =
      match x with
      | none => d none y
      | some i =>
        match y with
        | none => d (some i) none
        | some j => f i j := by
  cases x <;> cases y <;> rfl

@[simp] theorem equalCases (x y : Option Int) (f : Int → Int → bvl.exp)
    (g : Int → Option Int → bvl.exp) (h : Option Int → Int → bvl.exp)
    (d : Option Int → Option Int → bvl.exp) :
    SmartOp2.match_11 (fun _ _ => bvl.exp) x y f g h d =
      match x with
      | none => match y with
        | none => d none none
        | some j => h none j
      | some i => match y with
        | none => g i none
        | some j => f i j := by
  cases x <;> cases y <;> rfl

@[simp] theorem opCases (op : closLang.op) (a b c d e f : Unit → bvl.exp) (g : closLang.op → bvl.exp) :
    SmartOp2.match_6 (fun _ => bvl.exp) op a b c d e f g =
      match op with
      | IntOp i => match i with
        | .Div => a ()
        | .Mod => b ()
        | .Less => c ()
        | .LessEq => d ()
        | .Greater => e ()
        | .GreaterEq => f ()
        | _ => g op
      | _ => g op := by
  cases op <;> try rfl
  rename_i i
  cases i <;> rfl

@[simp] theorem checkedIndex (i : Int) (d x : bvl.exp) :
    (if i < 0 then d else bvl.Op (BlockOp (ElemAt (Num i))) [x]) =
      if i < 0 then d else bvl.Op (BlockOp (ElemAt i.toNat)) [x] := by
  split
  · rfl
  · have e : if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int) := by
      unfold Num
      apply Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = ↑n else i = -↑n)
      exact ⟨i.toNat, by rw [if_pos (by omega)]; omega⟩
    rw [if_pos (by omega)] at e
    rw [show Num i = i.toNat by omega]

@[simp] theorem simpleZero :
    dest_simple (bvl.Op (IntOp (.Const 0)) []) = some 0 := rfl

def addConst (e : bvl.exp) (n : Int) :=
  if n = 0 then e else bvl.Op (IntOp .Add) [e, bvl.Op (IntOp (.Const n)) []]

-- Keep the zero test and the integer literal in the same form.
@[simp] theorem addConst_neg (e : bvl.exp) (n : Int) :
    (if n = 0 then e else bvl.Op (IntOp .Add) [e, bvl.Op (IntOp (.Const (-n))) []]) =
      addConst e (-n) := by
  simp [addConst]

end Aux.M16PartG
