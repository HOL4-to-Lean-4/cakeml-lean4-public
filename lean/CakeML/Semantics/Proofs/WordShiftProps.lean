import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Evaluate

noncomputable section
open Classical
namespace wordShiftProps



open HOL ast semanticPrimitives typeSystem evaluate

/- HOL4: type_op (Arith (Shift sh) (WordT sz)) ts t ⇔
  ts = [t_of (WordT sz); t_of (WordT sz)] ∧ t = t_of (WordT sz) -/
theorem type_op_shift :
    ∀ sh sz ts t,
    type_op (Arith (Shift sh) (WordT sz)) ts t ↔
      ts = [t_of (WordT sz), t_of (WordT sz)] ∧ t = t_of (WordT sz) := by
  intro sh sz ts t
  have H : supported_arith (.Shift sh) (.WordT sz) = some 2 := by cases sh <;> simp [supported_arith, MEM]
  simp [type_op, H]
  match ts with
  | [] | [_] | [_,_] | _::_::_::_ => simp [EVERY,LENGTH] <;> grind

/- HOL4: do_app st (Arith (Shift sh) (WordT W8))
    [Litv (Word8 w); Litv (Word8 n)] =
  SOME (st, Rval (Litv (Word8 (shift8_lookup sh w (w2n n))))) -/
theorem do_app_word8_shift {φ : Type} :
    ∀ st sh w n,
    do_app (φ := φ) st (Arith (Shift sh) (WordT W8))
        [Litv (Word8 w), Litv (Word8 n)] =
      some (st, Rval (Litv (Word8 (shift8_lookup sh w (w2n n))))) := by
  intro st sh w n
  have h : EVERY (check_type (WordT W8)) [Litv (Word8 w), Litv (Word8 n)] := by
    simp [EVERY, check_type]
  change (if EVERY (check_type (WordT W8)) [Litv (Word8 w), Litv (Word8 n)] then
    some (st, Rval (Litv (Word8 (shift8_lookup sh w (w2n n))))) else none) = _
  exact if_pos h

/- HOL4: do_app st (Arith (Shift sh) (WordT W64))
    [Litv (Word64 w); Litv (Word64 n)] =
  SOME (st, Rval (Litv (Word64 (shift64_lookup sh w (w2n n))))) -/
theorem do_app_word64_shift {φ : Type} :
    ∀ st sh w n,
    do_app (φ := φ) st (Arith (Shift sh) (WordT W64))
        [Litv (Word64 w), Litv (Word64 n)] =
      some (st, Rval (Litv (Word64 (shift64_lookup sh w (w2n n))))) := by
  intro st sh w n
  have h : EVERY (check_type (WordT W64)) [Litv (Word64 w), Litv (Word64 n)] := by
    simp [EVERY, check_type]
  change (if EVERY (check_type (WordT W64)) [Litv (Word64 w), Litv (Word64 n)] then
    some (st, Rval (Litv (Word64 (shift64_lookup sh w (w2n n))))) else none) = _
  exact if_pos h

/- HOL4: evaluate st env
    [App (Arith (Shift sh) (WordT W8))
      [Lit (Word8 w);
       App (Arith Add (WordT W8)) [Lit (Word8 n); Lit (Word8 m)]]] =
  (st, Rval [Litv (Word8 (shift8_lookup sh w (w2n (n + m))))]) -/
theorem evaluate_word8_shift_add {φ : Type} :
    ∀ (st : state φ) env sh w n m,
    evaluate st env
        [App (Arith (Shift sh) (WordT W8))
          [Lit (Word8 w),
           App (Arith ast.Add (WordT W8)) [Lit (Word8 n), Lit (Word8 m)]]] =
      (st, Rval [Litv (Word8 (shift8_lookup sh w (w2n (n + m))))]) := by
  intro st env sh w n m
  have add : do_app (φ := φ) (st.refs,st.ffi) (Arith ast.Add (WordT W8))
      [Litv (Word8 n), Litv (Word8 m)] =
      some ((st.refs,st.ffi),Rval (Litv (Word8 (n+m)))) := by
    change (if EVERY (check_type (WordT W8)) [Litv (Word8 n),Litv (Word8 m)] then
      some ((st.refs,st.ffi),Rval (Litv (Word8 (n+m)))) else none) = _
    exact if_pos (by simp [EVERY,check_type])
  have rev {α : Type} (x y : α) : REVERSE [x,y] = [y,x] := rfl
  have lit (x : lit) : evaluate st env [Lit x] = (st,Rval [Litv x]) := by rw [evaluate]
  have two (e : exp) (x : ast.lit) (v : semanticPrimitives.v)
      (h : evaluate st env [e] = (st,Rval [v])) :
      evaluate st env [e,Lit x] = (st,Rval [v,Litv x]) := by
    rw [evaluate]
    split <;> rename_i he <;> simp [fix_clock,h] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [lit]; rfl
  have app (op : arith) (x : ast.lit) (e : exp) (v z : semanticPrimitives.v)
      (h : evaluate st env [e] = (st,Rval [v]))
      (ha : do_app (φ := φ) (st.refs,st.ffi) (Arith op (WordT W8)) [Litv x,v] =
        some ((st.refs,st.ffi),Rval z)) :
      evaluate st env [App (Arith op (WordT W8)) [Lit x,e]] = (st,Rval [z]) := by
    rw [evaluate]
    split <;> rename_i he <;> simp [rev,two e x v h,fix_clock] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [rev,ha,list_result]
  exact app _ _ _ _ _ (app _ _ _ _ _ (lit _) add) (do_app_word8_shift _ _ _ _)

/- HOL4: evaluate st env
    [App (Arith (Shift sh) (WordT W64))
      [Lit (Word64 w);
       App (Arith Add (WordT W64)) [Lit (Word64 n); Lit (Word64 m)]]] =
  (st, Rval [Litv (Word64 (shift64_lookup sh w (w2n (n + m))))]) -/
theorem evaluate_word64_shift_add {φ : Type} :
    ∀ (st : state φ) env sh w n m,
    evaluate st env
        [App (Arith (Shift sh) (WordT W64))
          [Lit (Word64 w),
           App (Arith ast.Add (WordT W64)) [Lit (Word64 n), Lit (Word64 m)]]] =
      (st, Rval [Litv (Word64 (shift64_lookup sh w (w2n (n + m))))]) := by
  intro st env sh w n m
  have add : do_app (φ := φ) (st.refs,st.ffi) (Arith ast.Add (WordT W64))
      [Litv (Word64 n), Litv (Word64 m)] =
      some ((st.refs,st.ffi),Rval (Litv (Word64 (n+m)))) := by
    change (if EVERY (check_type (WordT W64)) [Litv (Word64 n),Litv (Word64 m)] then
      some ((st.refs,st.ffi),Rval (Litv (Word64 (n+m)))) else none) = _
    exact if_pos (by simp [EVERY,check_type])
  have rev {α : Type} (x y : α) : REVERSE [x,y] = [y,x] := rfl
  have lit (x : lit) : evaluate st env [Lit x] = (st,Rval [Litv x]) := by rw [evaluate]
  have two (e : exp) (x : ast.lit) (v : semanticPrimitives.v)
      (h : evaluate st env [e] = (st,Rval [v])) :
      evaluate st env [e,Lit x] = (st,Rval [v,Litv x]) := by
    rw [evaluate]
    split <;> rename_i he <;> simp [fix_clock,h] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [lit]; rfl
  have app (op : arith) (x : ast.lit) (e : exp) (v z : semanticPrimitives.v)
      (h : evaluate st env [e] = (st,Rval [v]))
      (ha : do_app (φ := φ) (st.refs,st.ffi) (Arith op (WordT W64)) [Litv x,v] =
        some ((st.refs,st.ffi),Rval z)) :
      evaluate st env [App (Arith op (WordT W64)) [Lit x,e]] = (st,Rval [z]) := by
    rw [evaluate]
    split <;> rename_i he <;> simp [rev,two e x v h,fix_clock] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [rev,ha,list_result]
  exact app _ _ _ _ _ (app _ _ _ _ _ (lit _) add) (do_app_word64_shift _ _ _ _)

/- HOL4: (¬type_op (Arith (Shift sh) IntT) ts t) ∧
  do_app st (Arith (Shift sh) (WordT W8)) [Litv (Word8 w)] = NONE ∧
  do_app st (Arith (Shift sh) (WordT W8))
    [Litv (Word8 w); Litv (Word64 n)] = NONE ∧
  do_app st (Arith (Shift sh) (WordT W64))
    [Litv (Word64 n); Litv (IntLit i)] = NONE -/
theorem shift_type_errors {φ : Type} :
    ∀ sh ts t st w n i,
    (¬type_op (Arith (Shift sh) IntT) ts t) ∧
      do_app (φ := φ) st (Arith (Shift sh) (WordT W8)) [Litv (Word8 w)] = none ∧
      do_app (φ := φ) st (Arith (Shift sh) (WordT W8))
        [Litv (Word8 w), Litv (Word64 n)] = none ∧
      do_app (φ := φ) st (Arith (Shift sh) (WordT W64))
        [Litv (Word64 n), Litv (IntLit i)] = none := by
  intro sh ts t st w n i
  constructor
  · cases sh <;> simp [type_op, supported_arith, MEM]
  · refine ⟨?_,?_,?_⟩
    · change (if EVERY (check_type (WordT W8)) [Litv (Word8 w)] then none else none) = _
      split <;> rfl
    · change (if EVERY (check_type (WordT W8)) [Litv (Word8 w), Litv (Word64 n)] then _ else none) = _
      apply if_neg; simp [EVERY, check_type]
    · change (if EVERY (check_type (WordT W64)) [Litv (Word64 n), Litv (IntLit i)] then _ else none) = _
      apply if_neg; simp [EVERY, check_type]

/- HOL4: MAP (λsh. shift8_lookup sh 129w 0) [Lsl; Lsr; Asr; Ror] =
    [129w; 129w; 129w; 129w] ∧
  MAP (λsh. shift8_lookup sh 129w 1) [Lsl; Lsr; Asr; Ror] =
    [2w; 64w; 192w; 192w] ∧
  MAP (λsh. shift8_lookup sh 129w 8) [Lsl; Lsr; Asr; Ror] =
    [0w; 0w; 255w; 129w] ∧
  MAP (λsh. shift8_lookup sh 129w (w2n (255w:word8)))
    [Lsl; Lsr; Asr; Ror] = [0w; 0w; 255w; 3w] ∧
  MAP (λsh. shift64_lookup sh 0x8000000000000001w 0)
    [Lsl; Lsr; Asr; Ror] =
    [0x8000000000000001w; 0x8000000000000001w;
     0x8000000000000001w; 0x8000000000000001w] ∧
  MAP (λsh. shift64_lookup sh 0x8000000000000001w 1)
    [Lsl; Lsr; Asr; Ror] =
    [2w; 0x4000000000000000w; 0xC000000000000000w; 0xC000000000000000w] ∧
  MAP (λsh. shift64_lookup sh 0x8000000000000001w 64)
    [Lsl; Lsr; Asr; Ror] =
    [0w; 0w; 0xFFFFFFFFFFFFFFFFw; 0x8000000000000001w] ∧
  MAP (λsh. shift64_lookup sh 0x8000000000000001w
    (w2n (0xFFFFFFFFFFFFFFFFw:word64)))
    [Lsl; Lsr; Asr; Ror] = [0w; 0w; 0xFFFFFFFFFFFFFFFFw; 3w] -/
theorem shift_boundaries :
    MAP (fun sh => shift8_lookup sh 129 0) [Lsl, Lsr, Asr, Ror] =
        [129, 129, 129, 129] ∧
      MAP (fun sh => shift8_lookup sh 129 1) [Lsl, Lsr, Asr, Ror] =
        [2, 64, 192, 192] ∧
      MAP (fun sh => shift8_lookup sh 129 8) [Lsl, Lsr, Asr, Ror] =
        [0, 0, 255, 129] ∧
      MAP (fun sh => shift8_lookup sh 129 (w2n (255 : word8)))
        [Lsl, Lsr, Asr, Ror] = [0, 0, 255, 3] ∧
      MAP (fun sh => shift64_lookup sh 0x8000000000000001 0)
        [Lsl, Lsr, Asr, Ror] =
        [0x8000000000000001, 0x8000000000000001,
         0x8000000000000001, 0x8000000000000001] ∧
      MAP (fun sh => shift64_lookup sh 0x8000000000000001 1)
        [Lsl, Lsr, Asr, Ror] =
        [2, 0x4000000000000000, 0xC000000000000000, 0xC000000000000000] ∧
      MAP (fun sh => shift64_lookup sh 0x8000000000000001 64)
        [Lsl, Lsr, Asr, Ror] =
        [0, 0, 0xFFFFFFFFFFFFFFFF, 0x8000000000000001] ∧
      MAP (fun sh => shift64_lookup sh 0x8000000000000001
        (w2n (0xFFFFFFFFFFFFFFFF : word64)))
        [Lsl, Lsr, Asr, Ror] = [0, 0, 0xFFFFFFFFFFFFFFFF, 3] := by
  have b8 (d : Nat) (hd : d = 8) :
      let x : BitVec d := 129
      let shifts := fun (k : Nat) => [x <<< k, x >>> k, BitVec.sshiftRight x k, BitVec.rotateRight x k]
      shifts 0 = [129,129,129,129] ∧
      shifts 1 = [2,64,192,192] ∧
      shifts 8 = [0,0,255,129] ∧
      shifts ((255 : BitVec d).toNat) = [0,0,255,3] := by
    subst d
    decide
  have b64 (d : Nat) (hd : d = 64) :
      let x : BitVec d := 0x8000000000000001
      let shifts := fun (k : Nat) => [x <<< k, x >>> k, BitVec.sshiftRight x k, BitVec.rotateRight x k]
      shifts 0 = [0x8000000000000001,0x8000000000000001,0x8000000000000001,0x8000000000000001] ∧
      shifts 1 = [2,0x4000000000000000,0xC000000000000000,0xC000000000000000] ∧
      shifts 64 = [0,0,0xFFFFFFFFFFFFFFFF,0x8000000000000001] ∧
      shifts ((0xFFFFFFFFFFFFFFFF : BitVec d).toNat) = [0,0,0xFFFFFFFFFFFFFFFF,3] := by
    subst d
    dsimp only
    rw [BitVec.shiftLeft_eq_zero (show 64 ≤ (0xFFFFFFFFFFFFFFFF : BitVec 64).toNat by decide)]
    decide
  obtain ⟨a,b,c,d⟩ := b8 _ Aux.dimindex_8
  exact ⟨a,b,c,d,b64 _ Aux.dimindex_64⟩

end wordShiftProps
