import CakeML.Semantics.SemanticPrimitives

open HOL mlstring ast «namespace» ffi semanticPrimitives
open Classical
namespace Aux
set_option maxHeartbeats 2000000

theorem existsIff (p : Prop) : ∃ q, p ↔ q := ⟨p,Iff.rfl⟩

local macro (name := noCase) "noCase" : tactic =>
  `(tactic| (change (none : Option _) = some _ ↔ _; simp <;> grind))

local macro (name := finishCase) "finishCase" : tactic =>
  `(tactic| (
    dsimp only [do_app]
    repeat' split
    all_goals simp_all [I, int_of_num, and_assoc, exists_and_left, exists_and_right, existsIff] <;> grind))

theorem caseArith {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0 o1} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Arith o0 o1) vs = some (st',r) ↔
    ∃ a ty x, (Arith o0 o1) = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = some x ∧
      (match x with
       | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
       | Sum.inr res => some ((s, t), Rval res)) = some (st', r) := by
  simp only [reduceCtorEq, true_and, op.Arith.injEq, and_assoc]
  finishCase

theorem caseUnsafeIndexArith {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (UnsafeIndexArith o0) vs = some (st',r) ↔
    ∃ a2 x, (UnsafeIndexArith o0) = UnsafeIndexArith a2 ∧ do_unsafe_index_arith s a2 vs = some x ∧
      (match x with
       | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
       | Sum.inr res => some ((s, t), Rval res)) = some (st', r) := by
  simp only [reduceCtorEq, true_and, op.UnsafeIndexArith.injEq, and_assoc]
  finishCase

theorem caseUnsafeIndexTest {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (UnsafeIndexTest o0) vs = some (st',r) ↔
    ∃ tst res, (UnsafeIndexTest o0) = UnsafeIndexTest tst ∧ do_unsafe_index_test s tst vs = some res ∧ (s, t) = st' ∧
      Rval (Boolv res) = r := by
  simp only [reduceCtorEq, true_and, op.UnsafeIndexTest.injEq, and_assoc]
  finishCase

theorem caseFromTo {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0 o1} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (FromTo o0 o1) vs = some (st',r) ↔
    ∃ ty1 ty2 x10 l, (FromTo o0 o1) = FromTo ty1 ty2 ∧ vs = x10 :: l ∧
      (¬check_type ty1 x10 ∨
        ∃ x, l = [] ∧ do_conversion x10 ty1 ty2 = some x ∧
          (match x with
           | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
           | Sum.inr res => some ((s, t), Rval res)) = some (st', r)) ∧
      check_type ty1 x10 := by
  simp only [reduceCtorEq, true_and, op.FromTo.injEq, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseEquality {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Equality) vs = some (st',r) ↔
    ∃ v1 v2 b, (Equality) = Equality ∧ vs = [v1, v2] ∧ do_eq v1 v2 = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem casePolyCompare {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (PolyCompare) vs = some (st',r) ↔
    ∃ v1' v2' n, (PolyCompare) = PolyCompare ∧ vs = [v1', v2'] ∧ do_compare v1' v2' = Cmp_val n ∧ (s, t) = st' ∧
      Rval (Litv (IntLit n)) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseTest {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0 o1} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Test o0 o1) vs = some (st',r) ↔
    ∃ tst' test_ty v1'' v2'' b, (Test o0 o1) = Test tst' test_ty ∧ vs = [v1'', v2''] ∧
      do_test tst' test_ty v1'' v2'' = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = r := by
  simp only [reduceCtorEq, true_and, op.Test.injEq, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseOpassign {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Opassign) vs = some (st',r) ↔
    ∃ b lnum x s', (Opassign) = Opassign ∧ vs = [Loc b lnum, x] ∧ store_assign lnum (Refv x) s = some s' ∧
      (s', t) = st' ∧ r = Rval (Conv none []) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseOpref {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Opref) vs = some (st',r) ↔
    ∃ x s' n, (Opref) = Opref ∧ vs = [x] ∧ store_alloc (Refv x) s = (s', n) ∧ (s', t) = st' ∧
      Rval (Loc True n) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseOpderef {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Opderef) vs = some (st',r) ↔
    ∃ b' n x, (Opderef) = Opderef ∧ vs = [Loc b' n] ∧ store_lookup n s = some (Refv x) ∧ (s, t) = st' ∧ Rval x = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8alloc {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8alloc) vs = some (st',r) ↔
    ∃ v190 w n', (Aw8alloc) = Aw8alloc ∧ vs = Litv (IntLit n') :: Litv (Word8 w) :: v190 ∧
      (¬(n' < 0) ∨ v190 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (n' < 0 ∨
        ∃ s' lnum, v190 = [] ∧ store_alloc (W8array (REPLICATE (Num (ABS n')) w)) s = (s', lnum) ∧
          (s', t) = st' ∧ Rval (Loc True lnum) = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8sub {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8sub) vs = some (st',r) ↔
    ∃ v302 lnum' v310 i, (Aw8sub) = Aw8sub ∧ vs = Loc v302 lnum' :: Litv (IntLit i) :: v310 ∧
      (¬(i < 0) ∨ ∃ ws, v310 = [] ∧ store_lookup lnum' s = some (W8array ws) ∧ (s, t) = st' ∧
        r = Rerr (Rraise sub_exn_v)) ∧
      (i < 0 ∨
        ∃ ws, v310 = [] ∧ store_lookup lnum' s = some (W8array ws) ∧
          (¬(Num (ABS i) ≥ LENGTH ws) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i) ≥ LENGTH ws ∨ (s, t) = st' ∧ Rval (Litv (Word8 (EL (Num (ABS i)) ws))) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8length {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8length) vs = some (st',r) ↔
    ∃ v382 n'' ws, (Aw8length) = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' s = some (W8array ws) ∧
      (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH ws : Int))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8ScanEq {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8ScanEq) vs = some (st',r) ↔
    ∃ v430 lnum3 w' «end» start ws,
      (Aw8ScanEq) = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w'), Loc v430 lnum3] ∧
      store_lookup lnum3 s = some (W8array ws) ∧
      ((¬(0 ≤ start) ∨ ¬(start ≤ (LENGTH ws : Int)) ∨ ¬(0 ≤ «end») ∨ ¬(«end» ≤ (LENGTH ws : Int))) ∨
        (¬(Num «end» ≤ Num start) ∨ (s, t) = st' ∧ Rval (Litv (IntLit ((Num «end» : Nat) : Int))) = r) ∧
        (Num «end» ≤ Num start ∨
          (s, t) = st' ∧
          Rval (Litv (IntLit ((Num start +
            LENGTH (SPLITP (fun x => x = w') (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))) = r)) ∧
      (0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) ∨
        (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8ScanNeq {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8ScanNeq) vs = some (st',r) ↔
    ∃ v598 lnum4 w'' end' start' ws,
      (Aw8ScanNeq) = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit end'), Litv (Word8 w''), Loc v598 lnum4] ∧
      store_lookup lnum4 s = some (W8array ws) ∧
      ((¬(0 ≤ start') ∨ ¬(start' ≤ (LENGTH ws : Int)) ∨ ¬(0 ≤ end') ∨ ¬(end' ≤ (LENGTH ws : Int))) ∨
        (¬(Num end' ≤ Num start') ∨ (s, t) = st' ∧ Rval (Litv (IntLit ((Num end' : Nat) : Int))) = r) ∧
        (Num end' ≤ Num start' ∨
          (s, t) = st' ∧
          Rval (Litv (IntLit ((Num start' +
            LENGTH (SPLITP (fun x => x ≠ w'') (DROP (Num start') (TAKE (Num end') ws))).1 : Nat) : Int))) = r)) ∧
      (0 ≤ start' ∧ start' ≤ (LENGTH ws : Int) ∧ 0 ≤ end' ∧ end' ≤ (LENGTH ws : Int) ∨
        (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8update {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8update) vs = some (st',r) ↔
    ∃ v754 lnum5 v766 w3 i2,
      (Aw8update) = Aw8update ∧ vs = Loc v754 lnum5 :: Litv (IntLit i2) :: Litv (Word8 w3) :: v766 ∧
      (¬(i2 < 0) ∨
        ∃ ws, v766 = [] ∧ store_lookup lnum5 s = some (W8array ws) ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i2 < 0 ∨
        ∃ ws, v766 = [] ∧ store_lookup lnum5 s = some (W8array ws) ∧
          (¬(Num (ABS i2) ≥ LENGTH ws) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i2) ≥ LENGTH ws ∨
            ∃ s', store_assign lnum5 (W8array (LUPDATE w3 (Num (ABS i2)) ws)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none []))) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8subBit {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8subBit) vs = some (st',r) ↔
    ∃ v878 lnum7 i4 ws,
      (Aw8subBit) = Aw8subBit ∧ vs = [Loc v878 lnum7, Litv (IntLit i4)] ∧ store_lookup lnum7 s = some (W8array ws) ∧
      ((¬(0 ≤ i4) ∨ ¬(i4 < ((8 * LENGTH ws : Nat) : Int))) ∨
        (s, t) = st' ∧ Rval (Boolv (fcp_index (EL (Num i4 / 8) ws) (Num i4 % 8))) = r) ∧
      (0 ≤ i4 ∧ i4 < ((8 * LENGTH ws : Nat) : Int) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8updateBit {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8updateBit) vs = some (st',r) ↔
    ∃ v958 lnum8 v965 x2 l,
      (Aw8updateBit) = Aw8updateBit ∧ vs = Loc v958 lnum8 :: v965 :: x2 :: l ∧ (x2 = Boolv True ∨ x2 = Boolv False) ∧
      (x2 ≠ Boolv True ∧ x2 ≠ Boolv False ∨
        ∃ i5 ws, v965 = Litv (IntLit i5) ∧ l = [] ∧ store_lookup lnum8 s = some (W8array ws) ∧
          ((¬(0 ≤ i5) ∨ ¬(i5 < ((8 * LENGTH ws : Nat) : Int))) ∨
            ∃ s',
              store_assign lnum8
                (W8array (LUPDATE (FCP_UPDATE (Num i5 % 8) (x2 = Boolv True) (EL (Num i5 / 8) ws)) (Num i5 / 8) ws))
                s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none [])) ∧
          (0 ≤ i5 ∧ i5 < ((8 * LENGTH ws : Nat) : Int) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyStrStr {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyStrStr) vs = some (st',r) ↔
    ∃ len off str,
      (CopyStrStr) = CopyStrStr ∧ vs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] ∧ (s, t) = st' ∧
      (copy_array (explode str, off) len none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs, copy_array (explode str, off) len none = some cs ∧ Rval (Litv (StrLit (implode cs))) = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyStrAw8 {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyStrAw8) vs = some (st',r) ↔
    ∃ v1190 dst dstoff len' off' str' ws,
      (CopyStrAw8) = CopyStrAw8 ∧
      vs = [Litv (StrLit str'), Litv (IntLit off'), Litv (IntLit len'), Loc v1190 dst, Litv (IntLit dstoff)] ∧
      store_lookup dst s = some (W8array ws) ∧
      (copy_array (explode str', off') len' (some (ws_to_chars ws, dstoff)) = none ∧ (s, t) = st' ∧
        r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs s',
          copy_array (explode str', off') len' (some (ws_to_chars ws, dstoff)) = some cs ∧
          store_assign dst (W8array (chars_to_ws cs)) s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none [])) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rcases tail with _ | ⟨x4,tail⟩ <;> try noCase
  cases x4 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyAw8Str {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyAw8Str) vs = some (st',r) ↔
    ∃ v1390 src len'' off'' ws,
      (CopyAw8Str) = CopyAw8Str ∧ vs = [Loc v1390 src, Litv (IntLit off''), Litv (IntLit len'')] ∧
      store_lookup src s = some (W8array ws) ∧ (s, t) = st' ∧
      (copy_array (ws, off'') len'' none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws', copy_array (ws, off'') len'' none = some ws' ∧ Rval (Litv (StrLit (implode (ws_to_chars ws')))) = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyAw8Aw8 {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyAw8Aw8) vs = some (st',r) ↔
    ∃ v1514 src' v1554 dst' dstoff' len3 off3 ws ds,
      (CopyAw8Aw8) = CopyAw8Aw8 ∧
      vs = [Loc v1514 src', Litv (IntLit off3), Litv (IntLit len3), Loc v1554 dst', Litv (IntLit dstoff')] ∧
      store_lookup src' s = some (W8array ws) ∧ store_lookup dst' s = some (W8array ds) ∧
      (copy_array (ws, off3) len3 (some (ds, dstoff')) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws' s',
          copy_array (ws, off3) len3 (some (ds, dstoff')) = some ws' ∧ store_assign dst' (W8array ws') s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none [])) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rcases tail with _ | ⟨x4,tail⟩ <;> try noCase
  cases x4 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyVecVec {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyVecVec) vs = some (st',r) ↔
    ∃ len4 off4 vs',
      (CopyVecVec) = CopyVecVec ∧ vs = [Vectorv vs', Litv (IntLit off4), Litv (IntLit len4)] ∧ (s, t) = st' ∧
      (copy_array (vs', off4) len4 none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs, copy_array (vs', off4) len4 none = some cs ∧ Rval (Vectorv cs) = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyVecArr {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyVecArr) vs = some (st',r) ↔
    ∃ v1850 dst'' dstoff'' len5 off5 vs' ws,
      (CopyVecArr) = CopyVecArr ∧
      vs = [Vectorv vs', Litv (IntLit off5), Litv (IntLit len5), Loc v1850 dst'', Litv (IntLit dstoff'')] ∧
      store_lookup dst'' s = some (Varray ws) ∧
      (copy_array (vs', off5) len5 (some (ws, dstoff'')) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs s',
          copy_array (vs', off5) len5 (some (ws, dstoff'')) = some cs ∧ store_assign dst'' (Varray cs) s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none [])) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rcases tail with _ | ⟨x4,tail⟩ <;> try noCase
  cases x4 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyArrVec {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyArrVec) vs = some (st',r) ↔
    ∃ v2038 src'' len6 off6 ws,
      (CopyArrVec) = CopyArrVec ∧ vs = [Loc v2038 src'', Litv (IntLit off6), Litv (IntLit len6)] ∧
      store_lookup src'' s = some (Varray ws) ∧ (s, t) = st' ∧
      (copy_array (ws, off6) len6 none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws', copy_array (ws, off6) len6 none = some ws' ∧ Rval (Vectorv ws') = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseCopyArrArr {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (CopyArrArr) vs = some (st',r) ↔
    ∃ v2162 src3 v2202 dst3 dstoff3 len7 off7 ws ds,
      (CopyArrArr) = CopyArrArr ∧
      vs = [Loc v2162 src3, Litv (IntLit off7), Litv (IntLit len7), Loc v2202 dst3, Litv (IntLit dstoff3)] ∧
      store_lookup src3 s = some (Varray ws) ∧ store_lookup dst3 s = some (Varray ds) ∧
      (copy_array (ws, off7) len7 (some (ds, dstoff3)) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws' s',
          copy_array (ws, off7) len7 (some (ds, dstoff3)) = some ws' ∧ store_assign dst3 (Varray ws') s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none [])) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rcases tail with _ | ⟨x4,tail⟩ <;> try noCase
  cases x4 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseXorAw8Str_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (XorAw8Str_unsafe) vs = some (st',r) ↔
    ∃ v2362 dst4 str_arg bs new_bs s',
      (XorAw8Str_unsafe) = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst4, Litv (StrLit str_arg)] ∧
      store_lookup dst4 s = some (W8array bs) ∧ xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = some new_bs ∧
      store_assign dst4 (W8array new_bs) s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none []) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseImplode {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Implode) vs = some (st',r) ↔
    ∃ x4 ls, (Implode) = Implode ∧ vs = [x4] ∧ v_to_char_list x4 = some ls ∧ (s, t) = st' ∧
      Rval (Litv (StrLit (implode ls))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseExplode {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Explode) vs = some (st',r) ↔
    ∃ str, (Explode) = Explode ∧ vs = [Litv (StrLit str)] ∧ (s, t) = st' ∧
      Rval (list_to_v (MAP (fun c => Litv (.Char c)) (explode str))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrsub {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Strsub) vs = some (st',r) ↔
    ∃ v2433 v2438 i8,
      (Strsub) = Strsub ∧ vs = v2433 :: Litv (IntLit i8) :: v2438 ∧
      (¬(i8 < 0) ∨
        ∃ str'', v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i8 < 0 ∨
        ∃ str'', v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧
          (¬(Num (ABS i8) ≥ strlen str'') ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i8) ≥ strlen str'' ∨
            (s, t) = st' ∧ Rval (Litv (.Char (EL (Num (ABS i8)) (explode str'')))) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrlen {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Strlen) vs = some (st',r) ↔
    ∃ str6, (Strlen) = Strlen ∧ vs = [Litv (StrLit str6)] ∧ (s, t) = st' ∧
      Rval (Litv (IntLit (strlen str6 : Int))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrScanEq {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (StrScanEq) vs = some (st',r) ↔
    ∃ v2586 str4 c end2 start2,
      (StrScanEq) = StrScanEq ∧
      vs = Litv (IntLit start2) :: Litv (IntLit end2) :: Litv (.Char c) :: Litv (StrLit str4) :: v2586 ∧
      ((¬(0 ≤ start2) ∨ ¬(start2 ≤ (strlen str4 : Int)) ∨ ¬(0 ≤ end2) ∨ ¬(end2 ≤ (strlen str4 : Int))) ∨
        v2586 = [] ∧ (s, t) = st' ∧
        Rval (Litv (IntLit ((scan_eq (Num start2) (Num end2) c str4 : Nat) : Int))) = r) ∧
      (0 ≤ start2 ∧ start2 ≤ (strlen str4 : Int) ∧ 0 ≤ end2 ∧ end2 ≤ (strlen str4 : Int) ∨
        v2586 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrScanNeq {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (StrScanNeq) vs = some (st',r) ↔
    ∃ v2766 str5 c' end3 start3,
      (StrScanNeq) = StrScanNeq ∧
      vs = Litv (IntLit start3) :: Litv (IntLit end3) :: Litv (.Char c') :: Litv (StrLit str5) :: v2766 ∧
      ((¬(0 ≤ start3) ∨ ¬(start3 ≤ (strlen str5 : Int)) ∨ ¬(0 ≤ end3) ∨ ¬(end3 ≤ (strlen str5 : Int))) ∨
        v2766 = [] ∧ (s, t) = st' ∧
        Rval (Litv (IntLit ((scan_neq (Num start3) (Num end3) c' str5 : Nat) : Int))) = r) ∧
      (0 ≤ start3 ∧ start3 ≤ (strlen str5 : Int) ∧ 0 ≤ end3 ∧ end3 ≤ (strlen str5 : Int) ∨
        v2766 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x3,tail⟩ <;> try noCase
  cases x3 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrcat {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Strcat) vs = some (st',r) ↔
    ∃ x5 vs' str, (Strcat) = Strcat ∧ vs = [x5] ∧ v_to_list x5 = some vs' ∧ vs_to_string vs' = some str ∧
      (s, t) = st' ∧ Rval (Litv (StrLit str)) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseVfromList {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (VfromList) vs = some (st',r) ↔
    ∃ x6 vs', (VfromList) = VfromList ∧ vs = [x6] ∧ v_to_list x6 = some vs' ∧ (s, t) = st' ∧ Rval (Vectorv vs') = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseVsub {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Vsub) vs = some (st',r) ↔
    ∃ v2949 v2954 i11,
      (Vsub) = Vsub ∧ vs = v2949 :: Litv (IntLit i11) :: v2954 ∧
      (¬(i11 < 0) ∨ ∃ vs3, v2949 = Vectorv vs3 ∧ v2954 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i11 < 0 ∨
        ∃ vs3, v2949 = Vectorv vs3 ∧ v2954 = [] ∧
          (¬(Num (ABS i11) ≥ LENGTH vs3) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i11) ≥ LENGTH vs3 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i11)) vs3) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseVlength {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Vlength) vs = some (st',r) ↔
    ∃ vs4, (Vlength) = Vlength ∧ vs = [Vectorv vs4] ∧ (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH vs4 : Int))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAalloc {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aalloc) vs = some (st',r) ↔
    ∃ x7 v3070 n3,
      (Aalloc) = Aalloc ∧ vs = Litv (IntLit n3) :: x7 :: v3070 ∧
      (¬(n3 < 0) ∨ v3070 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (n3 < 0 ∨
        ∃ s' lnum, v3070 = [] ∧ store_alloc (Varray (REPLICATE (Num (ABS n3)) x7)) s = (s', lnum) ∧
          (s', t) = st' ∧ Rval (Loc True lnum) = r) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAallocEmpty {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (AallocEmpty) vs = some (st',r) ↔
    ∃ s' lnum, (AallocEmpty) = AallocEmpty ∧ vs = [Conv none []] ∧ store_alloc (Varray []) s = (s', lnum) ∧
      (s', t) = st' ∧ Rval (Loc True lnum) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i stamp fields
  cases stamp <;> try noCase
  cases fields <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAallocFixed {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (AallocFixed) vs = some (st',r) ↔
    ∃ s' lnum, (AallocFixed) = AallocFixed ∧ store_alloc (Varray vs) s = (s', lnum) ∧ (s', t) = st' ∧
      Rval (Loc True lnum) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  finishCase

theorem caseAsub {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Asub) vs = some (st',r) ↔
    ∃ v3184 lnum11 v3192 i12,
      (Asub) = Asub ∧ vs = Loc v3184 lnum11 :: Litv (IntLit i12) :: v3192 ∧
      (¬(i12 < 0) ∨
        ∃ vs0, v3192 = [] ∧ store_lookup lnum11 s = some (Varray vs0) ∧ (s, t) = st' ∧
          r = Rerr (Rraise sub_exn_v)) ∧
      (i12 < 0 ∨
        ∃ vs0, v3192 = [] ∧ store_lookup lnum11 s = some (Varray vs0) ∧
          (¬(Num (ABS i12) ≥ LENGTH vs0) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i12) ≥ LENGTH vs0 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i12)) vs0) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAlength {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Alength) vs = some (st',r) ↔
    ∃ v3264 n4 ws, (Alength) = Alength ∧ vs = [Loc v3264 n4] ∧ store_lookup n4 s = some (Varray ws) ∧
      (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH ws : Int))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAupdate {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aupdate) vs = some (st',r) ↔
    ∃ v3300 lnum13 x8 v3312 i14,
      (Aupdate) = Aupdate ∧ vs = Loc v3300 lnum13 :: Litv (IntLit i14) :: x8 :: v3312 ∧
      (¬(i14 < 0) ∨
        ∃ vs0, v3312 = [] ∧ store_lookup lnum13 s = some (Varray vs0) ∧ (s, t) = st' ∧
          r = Rerr (Rraise sub_exn_v)) ∧
      (i14 < 0 ∨
        ∃ vs0, v3312 = [] ∧ store_lookup lnum13 s = some (Varray vs0) ∧
          (¬(Num (ABS i14) ≥ LENGTH vs0) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i14) ≥ LENGTH vs0 ∨
            ∃ s', store_assign lnum13 (Varray (LUPDATE x8 (Num (ABS i14)) vs0)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none []))) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseStrsub_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Strsub_unsafe) vs = some (st',r) ↔
    ∃ v3364 i9 str3,
      (Strsub_unsafe) = Strsub_unsafe ∧ vs = Litv (StrLit str3) :: Litv (IntLit i9) :: v3364 ∧
      ((¬(0 ≤ i9) ∨ ¬(Num i9 < strlen str3)) ∨
        v3364 = [] ∧ (s, t) = st' ∧ Rval (Litv (.Char (EL (Num i9) (explode str3)))) = r) ∧ 0 ≤ i9 ∧
      Num i9 < strlen str3 := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseVsub_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Vsub_unsafe) vs = some (st',r) ↔
    ∃ v3456 i10 vs'',
      (Vsub_unsafe) = Vsub_unsafe ∧ vs = Vectorv vs'' :: Litv (IntLit i10) :: v3456 ∧
      ((¬(0 ≤ i10) ∨ ¬(Num i10 < LENGTH vs'')) ∨ v3456 = [] ∧ (s, t) = st' ∧ Rval (EL (Num i10) vs'') = r) ∧
      0 ≤ i10 ∧ Num i10 < LENGTH vs'' := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAsub_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Asub_unsafe) vs = some (st',r) ↔
    ∃ v3556 lnum12 v3564 i13,
      (Asub_unsafe) = Asub_unsafe ∧ vs = Loc v3556 lnum12 :: Litv (IntLit i13) :: v3564 ∧ ¬(i13 < 0) ∧
      (i13 < 0 ∨
        ∃ vs0, v3564 = [] ∧ store_lookup lnum12 s = some (Varray vs0) ∧ ¬(Num (ABS i13) ≥ LENGTH vs0) ∧
          (Num (ABS i13) ≥ LENGTH vs0 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i13)) vs0) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAupdate_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aupdate_unsafe) vs = some (st',r) ↔
    ∃ v3636 lnum14 x9 v3648 i15,
      (Aupdate_unsafe) = Aupdate_unsafe ∧ vs = Loc v3636 lnum14 :: Litv (IntLit i15) :: x9 :: v3648 ∧ ¬(i15 < 0) ∧
      (i15 < 0 ∨
        ∃ vs0, v3648 = [] ∧ store_lookup lnum14 s = some (Varray vs0) ∧ ¬(Num (ABS i15) ≥ LENGTH vs0) ∧
          (Num (ABS i15) ≥ LENGTH vs0 ∨
            ∃ s', store_assign lnum14 (Varray (LUPDATE x9 (Num (ABS i15)) vs0)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none []))) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8sub_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8sub_unsafe) vs = some (st',r) ↔
    ∃ v3720 lnum2 v3728 i1,
      (Aw8sub_unsafe) = Aw8sub_unsafe ∧ vs = Loc v3720 lnum2 :: Litv (IntLit i1) :: v3728 ∧ ¬(i1 < 0) ∧
      (i1 < 0 ∨
        ∃ ws, v3728 = [] ∧ store_lookup lnum2 s = some (W8array ws) ∧ ¬(Num (ABS i1) ≥ LENGTH ws) ∧
          (Num (ABS i1) ≥ LENGTH ws ∨ (s, t) = st' ∧ Rval (Litv (Word8 (EL (Num (ABS i1)) ws))) = r)) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8update_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8update_unsafe) vs = some (st',r) ↔
    ∃ v3800 lnum6 v3812 w4 i3,
      (Aw8update_unsafe) = Aw8update_unsafe ∧ vs = Loc v3800 lnum6 :: Litv (IntLit i3) :: Litv (Word8 w4) :: v3812 ∧ ¬(i3 < 0) ∧
      (i3 < 0 ∨
        ∃ ws, v3812 = [] ∧ store_lookup lnum6 s = some (W8array ws) ∧ ¬(Num (ABS i3) ≥ LENGTH ws) ∧
          (Num (ABS i3) ≥ LENGTH ws ∨
            ∃ s', store_assign lnum6 (W8array (LUPDATE w4 (Num (ABS i3)) ws)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none []))) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases x2 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8subBit_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8subBit_unsafe) vs = some (st',r) ↔
    ∃ v3924 lnum9 i6 ws,
      (Aw8subBit_unsafe) = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum9, Litv (IntLit i6)] ∧ store_lookup lnum9 s = some (W8array ws) ∧
      0 ≤ i6 ∧ i6 < ((8 * LENGTH ws : Nat) : Int) ∧ (s, t) = st' ∧
      Rval (Boolv (fcp_index (EL (Num i6 / 8) ws) (Num i6 % 8))) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseAw8updateBit_unsafe {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Aw8updateBit_unsafe) vs = some (st',r) ↔
    ∃ v4004 lnum10 x3 i7 ws s',
      (Aw8updateBit_unsafe) = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum10, Litv (IntLit i7), x3] ∧
      store_lookup lnum10 s = some (W8array ws) ∧ 0 ≤ i7 ∧ i7 < ((8 * LENGTH ws : Nat) : Int) ∧
      (x3 = Boolv True ∨ x3 = Boolv False) ∧
      store_assign lnum10
        (W8array (LUPDATE (FCP_UPDATE (Num i7 % 8) (x3 = Boolv True) (EL (Num i7 / 8) ws)) (Num i7 / 8) ws)) s =
        some s' ∧ (s', t) = st' ∧ r = Rval (Conv none []) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x2,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseThunkOp {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (ThunkOp o0) vs = some (st',r) ↔
    ∃ th_op, (ThunkOp o0) = ThunkOp th_op ∧ semanticPrimitives.thunk_op (s, t) th_op vs = some (st', r) := by
  simp only [reduceCtorEq, true_and, op.ThunkOp.injEq, and_assoc]
  finishCase

theorem caseListAppend {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (ListAppend) vs = some (st',r) ↔
    ∃ x1 x2 xs ys, (ListAppend) = ListAppend ∧ vs = [x1, x2] ∧ v_to_list x1 = some xs ∧ v_to_list x2 = some ys ∧
      (s, t) = st' ∧ Rval (list_to_v (xs ++ ys)) = r := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseConfigGC {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (ConfigGC) vs = some (st',r) ↔
    ∃ j i16, (ConfigGC) = ConfigGC ∧ vs = [Litv (IntLit i16), Litv (IntLit j)] ∧ (s, t) = st' ∧ r = Rval (Conv none []) := by
  simp only [reduceCtorEq, true_and, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseFFI {α : Type} (s : List (store_v v)) (t : ffi_state α) {o0} (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (FFI o0) vs = some (st',r) ↔
    ∃ n5 v4196 lnum15 conf ws,
      (FFI o0) = FFI n5 ∧ vs = [Litv (StrLit conf), Loc v4196 lnum15] ∧ store_lookup lnum15 s = some (W8array ws) ∧
      (match call_FFI t (ExtCall n5) (MAP (n2w ∘ ORD) (explode conf)) ws with
       | FFI_return t' ws' =>
         (match store_assign lnum15 (W8array ws') s with
          | none => (none : Option ((List (store_v v) × ffi_state α) × result v v))
          | some s' => some ((s', t'), Rval (Conv none [])))
       | FFI_final oc => some ((s, t), Rerr (Rabort (Rffi_error oc)))) = some (st', r) := by
  simp only [reduceCtorEq, true_and, op.FFI.injEq, and_assoc]
  rcases vs with _ | ⟨x0,tail⟩ <;> try noCase
  cases x0 <;> try noCase
  rename_i literal
  cases literal <;> try noCase
  rcases tail with _ | ⟨x1,tail⟩ <;> try noCase
  cases x1 <;> try noCase
  cases tail <;> try noCase
  finishCase

theorem caseEnv_id {α : Type} (s : List (store_v v)) (t : ffi_state α) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s,t) (Env_id) vs = some (st',r) ↔
    ∃ v4247, (Env_id) = Env_id ∧ vs = [v4247] ∧
      ((∃ gen' id', v4247 = Conv none [gen', id'] ∧ (s, t) = st' ∧ Rval (Conv none [gen', id']) = r) ∨
        ∃ env gen i, v4247 = Env env (gen, i) ∧ (s, t) = st' ∧
          Rval (Conv none [nat_to_v gen, nat_to_v i]) = r) := by
  simp only [true_and]
  rcases vs with _ | ⟨x,tail⟩ <;> try noCase
  cases x <;> try noCase
  · rename_i stamp fields
    cases stamp <;> try noCase
    rcases fields with _ | ⟨a, fields⟩ <;> try noCase
    rcases fields with _ | ⟨b, fields⟩ <;> try noCase
    cases fields <;> try noCase
    cases tail <;> try noCase
    finishCase
  · rename_i e id
    obtain ⟨g,i⟩ := id
    cases tail <;> try noCase
    finishCase

end Aux
