import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.Specification
import CakeML.Prelude.Transfer
import CakeML.Aux.M10PartC.BvlEval
import CakeML.Aux.M10PartC.ClockIO
import CakeML.Aux.M10PartC.BvlValues
import CakeML.Aux.M10PartC.BvlErrors

open Classical
noncomputable section
namespace Aux.M10PartC
open HOL bvl bvlSem
open semanticPrimitives (result Rval Rerr Rabort Rtype_error Rffi_error)
set_option maxHeartbeats 4000000
theorem evalPreserve {κ φ : Type} (R : state κ φ → state κ φ → Prop)
    (re : ∀ s, R s s)
    (tr : ∀ s t u, R s t → R t u → R s u)
    (ck : ∀ s t n, R s {t with clock := n} ↔ R s t)
    (ck' : ∀ s t n, R {s with clock := n} t ↔ R s t)
    (app : ∀ op vs s x t, do_app op vs s = Rval (x,t) → R s t)
    (p : List exp × List v × state κ φ) : R p.2.2 (evaluate p).2 := by
  have fix (s : state κ φ) (p : result (List v) v × state κ φ) :
      R s (fix_clock s p).2 ↔ R s p.2 := ck _ _ _
  induction p using evaluate.induct
  all_goals rw [evaluate]
  all_goals try simp_all only [dec_clock,ck,ck',fix,re]
  all_goals (repeat' split) <;> try simp_all only [dec_clock,ck,ck',fix,re]
  all_goals try (simp only [fix_clock] at *; grind)
  all_goals
    exfalso
    solve_by_elim
open closLang (FFI)
theorem appError {κ φ : Type} :
    ∀ op vs (s : state κ φ) e,
      do_app op vs s = Rerr e → e = Rabort Rtype_error ∨ ∃ i x, op = FFI i ∧ e = Rabort (Rffi_error x) := by
  intro op vs s e h
  cases op <;> simp only [do_app, do_install, bvlSem.Error] at h
  all_goals
    repeat' first
      | contradiction
      | (cases h <;> first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl,rfl⟩)
      | split at h
end Aux.M10PartC

namespace bvlProps
open HOL bvl bvlSem
set_option maxHeartbeats 4000000

/- HOL4: Definition inc_clock_def:
  inc_clock ck s = s with clock := s.clock + ck -/
def inc_clock {κ φ : Type} (ck : Nat) (s : state κ φ) := { s with clock := s.clock+ck }
/- HOL4: Definition get_vars_def:
  (get_vars [] env = SOME []) /\
  (get_vars (n::ns) env =
     if n < LENGTH env then
       (case get_vars ns env of
        | NONE => NONE
        | SOME vs => SOME (EL n env :: vs))
     else NONE) -/
def get_vars {α : Type} [Nonempty α] : List Nat → List α → Option (List α)
  | [],_ => some []
  | n::ns,env => if n < env.length then (get_vars ns env).map (EL n env :: ·) else none
/- HOL4: Definition isVar_def:
  (isVar ((Var n):bvl$exp) = T) /\ (isVar _ = F) -/
def isVar : exp → Prop
  | .Var _ => True
  | _ => False
/- HOL4: Definition destVar_def:
  (destVar ((Var n):bvl$exp) = n) -/
def destVar_unspec (e : exp) : Nat :=
  (HOL.Aux.specPick (fun f : exp → Nat => ∀ n, f (.Var n) = n)).val e
/- HOL4: Definition destVar_def:
  (destVar ((Var n):bvl$exp) = n) -/
def destVar : exp → Nat
  | .Var n => n
  | x => destVar_unspec x
mutual
/- HOL4: Definition bVarBound_def[simp]:
  (bVarBound n [] <=> T) /\
  (bVarBound n ((x:bvl$exp)::y::xs) <=>
     bVarBound n [x] /\ bVarBound n (y::xs)) /\
  (bVarBound n [Var v] <=> v < n) /\
  (bVarBound n [If x1 x2 x3] <=>
     bVarBound n [x1] /\ bVarBound n [x2] /\ bVarBound n [x3]) /\
  (bVarBound n [Let xs x2] <=>
     bVarBound n xs /\ bVarBound (n + LENGTH xs) [x2]) /\
  (bVarBound n [Raise x1] <=> bVarBound n [x1]) /\
  (bVarBound n [Tick x1] <=>  bVarBound n [x1]) /\
  (bVarBound n [Op op xs] <=> bVarBound n xs) /\
  (bVarBound n [Force loc v] <=> v < n) /\
  (bVarBound n [Handle x1 x2] <=>
     bVarBound n [x1] /\ bVarBound (n + 1) [x2]) /\
  (bVarBound n [Call ticks dest xs] <=> bVarBound n xs) -/
def bVarBound (n : Nat) : List exp → Prop
  | [] => True
  | x::xs => Aux.bound n x ∧ bVarBound n xs
/- HOL4: bVarBound n [x] -/
def Aux.bound (n : Nat) : exp → Prop
  | .Var v | .Force _ v => v < n
  | .If x y z => Aux.bound n x ∧ Aux.bound n y ∧ Aux.bound n z
  | .Let xs x => bVarBound n xs ∧ Aux.bound (n+xs.length) x
  | .Raise x | .Tick x => Aux.bound n x
  | .Handle x y => Aux.bound n x ∧ Aux.bound (n+1) y
  | .Op _ xs | .Call _ _ xs => bVarBound n xs
end
mutual
/- HOL4: Definition bEvery_def[simp]:
  (bEvery P [] <=> T) /\
  (bEvery P ((x:bvl$exp)::y::xs) <=>
     bEvery P [x] /\ bEvery P (y::xs)) /\
  (bEvery P [Var v] <=> P (Var v)) /\
  (bEvery P [If x1 x2 x3] <=> P (If x1 x2 x3) /\
     bEvery P [x1] /\ bEvery P [x2] /\ bEvery P [x3]) /\
  (bEvery P [Let xs x2] <=> P (Let xs x2) /\
     bEvery P xs /\ bEvery P [x2]) /\
  (bEvery P [Raise x1] <=> P (Raise x1) /\ bEvery P [x1]) /\
  (bEvery P [Tick x1] <=> P (Tick x1) /\ bEvery P [x1]) /\
  (bEvery P [Force m n] <=> P (Force m n)) /\
  (bEvery P [Op op xs] <=> P (Op op xs) /\ bEvery P xs) /\
  (bEvery P [Handle x1 x2] <=> P (Handle x1 x2) /\
     bEvery P [x1] /\ bEvery P [x2]) /\
  (bEvery P [Call ticks dest xs] <=> P (Call ticks dest xs) /\ bEvery P xs) -/
def bEvery (P : exp → Prop) : List exp → Prop
  | [] => True
  | x::xs => Aux.all P x ∧ bEvery P xs
/- HOL4: bEvery P [x] -/
def Aux.all (P : exp → Prop) (x : exp) : Prop :=
  P x ∧ match x with
  | .Var .. | .Force .. => True
  | .If a b c => Aux.all P a ∧ Aux.all P b ∧ Aux.all P c
  | .Let xs y => bEvery P xs ∧ Aux.all P y
  | .Raise y | .Tick y => Aux.all P y
  | .Handle a b => Aux.all P a ∧ Aux.all P b
  | .Op _ xs | .Call _ _ xs => bEvery P xs
end
mutual
/- HOL4: Definition get_code_labels_def:
  (get_code_labels (bvl$Var _) = {}) ∧
  (get_code_labels (If e1 e2 e3) = get_code_labels e1 ∪ get_code_labels e2 ∪ get_code_labels e3) ∧
  (get_code_labels (Let es e) = BIGUNION (set (MAP get_code_labels es)) ∪ get_code_labels e) ∧
  (get_code_labels (Raise e) = get_code_labels e) ∧
  (get_code_labels (Handle e1 e2) = get_code_labels e1 ∪ get_code_labels e2) ∧
  (get_code_labels (Tick e) = get_code_labels e) ∧
  (get_code_labels (Force loc v) = {loc}) ∧
  (get_code_labels (Call _ d es) = (case d of NONE => {} | SOME n => {n}) ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (Op op es) = closLang$assign_get_code_label op ∪ BIGUNION (set (MAP get_code_labels es))) -/
def get_code_labels : exp → set Nat
  | .Var _ => EMPTY
  | .If x y z => UNION (UNION (get_code_labels x) (get_code_labels y)) (get_code_labels z)
  | .Let xs x => UNION (Aux.labels xs) (get_code_labels x)
  | .Raise x | .Tick x => get_code_labels x
  | .Handle x y => UNION (get_code_labels x) (get_code_labels y)
  | .Force l _ => INSERT l EMPTY
  | .Call _ d xs => UNION (match d with | none => EMPTY | some n => INSERT n EMPTY) (Aux.labels xs)
  | .Op o xs => UNION (closLang.assign_get_code_label o) (Aux.labels xs)
/- HOL4: BIGUNION (set (MAP get_code_labels es)) -/
def Aux.labels : List exp → set Nat
  | [] => EMPTY
  | x::xs => UNION (get_code_labels x) (Aux.labels xs)
end

open closLang hiding exp Var If Let Raise Handle Tick Call Op
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error
  Rffi_error cmp_result Cmp_val Cmp_type_error copy_array xor_bytes)
open ffi (FFI_return FFI_final call_FFI ExtCall)
open ast (NotEvaluated Evaluated)
local infixl:65 " ∪ₛ " => HOL.UNION
local infix:50 " ⊆ₛ " => HOL.SUBSET

/- HOL4: ^s with code := s.code = s -/
theorem with_same_code {κ φ : Type} :
    ∀ s : state κ φ, { s with code := s.code } = s := by
  intros; rfl

/- HOL4: (st:('a,'b) bvlSem$state) with clock := st.clock = st -/
theorem with_same_clock {κ φ : Type} :
    ∀ st : state κ φ, { st with clock := st.clock } = st := by
  intros; rfl

/- HOL4: bvlSem$dec_clock n (s with code := c) = dec_clock n s with code := c -/
theorem dec_clock_with_code {κ φ : Type} :
    ∀ n (s : state κ φ) c, dec_clock n { s with code := c } = { dec_clock n s with code := c } := by
  intros; rfl

/- HOL4: ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  (const_part_CASE x f f0 f1 f2 = v ⇔
   (∃n l. x = Con n l ∧ f n l = v) ∨ (∃i. x = Int i ∧ f0 i = v) ∨ (∃m. x = Str m ∧ f1 m = v) ∨ ∃c. x = W64 c ∧ f2 c = v) ∧
  ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) ∧
  (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
  (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) ∧
  (v_CASE x f f0 f1 f2 f3 = v ⇔
   (∃i. x = Number i ∧ f i = v) ∨ (∃c. x = Word64 c ∧ f0 c = v) ∨ (∃n l. x = Block n l ∧ f1 n l = v) ∨
   (∃n. x = CodePtr n ∧ f2 n = v) ∨ ∃b n. x = RefPtr b n ∧ f3 b n = v) ∧
  (ref_CASE x f f0 f1 f2 = v ⇔
   (∃l. x = ValueArray l ∧ f l = v) ∨ (∃b l. x = ByteArray b l ∧ f0 b l = v) ∨ (∃t a. x = Thunk t a ∧ f1 t a = v) ∨
   ∃n b l a l0. x = MutBlock n b l a l0 ∧ f2 n b l a l0 = v) ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (sum_CASE x f f1 = v ⇔ (∃x'. x = INL x' ∧ f x' = v) ∨ ∃y. x = INR y ∧ f1 y = v) ∧
  (op_CASE x f f0 f1 f2 f3 f4 f5 v f6 = v' ⇔
   (∃n. x = Label n ∧ f n = v') ∨ (∃m. x = FFI m ∧ f0 m = v') ∨ (∃i. x = IntOp i ∧ f1 i = v') ∨
   (∃w. x = WordOp w ∧ f2 w = v') ∨ (∃b. x = BlockOp b ∧ f3 b = v') ∨ (∃g. x = GlobOp g ∧ f4 g = v') ∨
   (∃m. x = MemOp m ∧ f5 m = v') ∨ x = Install ∧ v = v' ∨ ∃t. x = ThunkOp t ∧ f6 t = v') ∧
  (mem_op_CASE x v v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5 v17 v18 v19 = v' ⇔
   x = Ref ∧ v = v' ∨ x = Update ∧ v0 = v' ∨ x = El ∧ v1 = v' ∨ x = Length ∧ v2 = v' ∨ x = LengthByte ∧ v3 = v' ∨
   (∃b. x = RefByte b ∧ f b = v') ∨ x = RefArray ∧ v4 = v' ∨ (∃b. x = ScanByte b ∧ f0 b = v') ∨
   x = DerefByte ∧ v5 = v' ∨ x = UpdateByte ∧ v6 = v' ∨ x = DerefBit ∧ v7 = v' ∨ x = UpdateBit ∧ v8 = v' ∨
   x = ConcatByteVec ∧ v9 = v' ∨ (∃b. x = CopyWord b ∧ f1 b = v') ∨ (∃b. x = CopyByte b ∧ f2 b = v') ∨
   x = FromListByte ∧ v10 = v' ∨ x = ToListByte ∧ v11 = v' ∨ x = LengthByteVec ∧ v12 = v' ∨
   x = DerefByteVec ∧ v13 = v' ∨ (∃b o'. x = StringCmp b o' ∧ f3 b o' = v') ∨ x = XorByte ∧ v14 = v' ∨
   x = BoundsCheckArray ∧ v15 = v' ∨ x = BoundsCheckBit ∧ v16 = v' ∨ (∃b. x = BoundsCheckByte b ∧ f4 b = v') ∨
   (∃n n0. x = MutCons n n0 ∧ f5 n n0 = v') ∨ x = UpdateCons ∧ v17 = v' ∨ x = FinaliseCons ∧ v18 = v' ∨
   x = ConfigGC ∧ v19 = v') ∧
  (int_op_CASE x f v v0 v1 v2 v3 v4 v5 v6 v7 f0 f1 = v' ⇔
   (∃i. x = Const i ∧ f i = v') ∨ x = Add ∧ v = v' ∨ x = Sub ∧ v0 = v' ∨ x = Mult ∧ v1 = v' ∨ x = Div ∧ v2 = v' ∨
   x = Mod ∧ v3 = v' ∨ x = Less ∧ v4 = v' ∨ x = LessEq ∧ v5 = v' ∨ x = Greater ∧ v6 = v' ∨ x = GreaterEq ∧ v7 = v' ∨
   (∃b. x = IsSmallnum b ∧ f0 b = v') ∨ ∃s. x = Smallnum s ∧ f1 s = v') ∧
  (word_op_CASE x f f0 f1 f2 v v0 f3 f4 f5 f6 f7 = v' ⇔
   (∃w o'. x = WordOpw w o' ∧ f w o' = v') ∨ (∃w s n. x = WordShift w s n ∧ f0 w s n = v') ∨
   (∃w s. x = WordShiftVar w s ∧ f1 w s = v') ∨ (∃w t. x = WordTest w t ∧ f2 w t = v') ∨ x = WordFromInt ∧ v = v' ∨
   x = WordToInt ∧ v0 = v' ∨ (∃b. x = WordFromWord b ∧ f3 b = v') ∨ (∃f'. x = FP_cmp f' ∧ f4 f' = v') ∨
   (∃f'. x = FP_uop f' ∧ f5 f' = v') ∨ (∃f'. x = FP_bop f' ∧ f6 f' = v') ∨ ∃f'. x = FP_top f' ∧ f7 f' = v') ∧
  (block_op_CASE x f f0 f1 f2 f3 v f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9 = v' ⇔
   (∃n. x = Cons n ∧ f n = v') ∨ (∃n. x = ElemAt n ∧ f0 n = v') ∨ (∃n n0. x = TagLenEq n n0 ∧ f1 n n0 = v') ∨
   (∃n. x = LenEq n ∧ f2 n = v') ∨ (∃n. x = TagEq n ∧ f3 n = v') ∨ x = LengthBlock ∧ v = v' ∨
   (∃t. x = BoolTest t ∧ f4 t = v') ∨ x = BoolNot ∧ v0 = v' ∨ x = BoundsCheckBlock ∧ v1 = v' ∨
   (∃n. x = ConsExtend n ∧ f5 n = v') ∨ (∃n. x = FromList n ∧ f6 n = v') ∨ x = ListAppend ∧ v2 = v' ∨
   (∃c. x = Constant c ∧ f7 c = v') ∨ x = Equal ∧ v3 = v' ∨ x = PolyCompare ∧ v4 = v' ∨ x = PtrEqual ∧ v5 = v' ∨
   (∃c. x = EqualConst c ∧ f8 c = v') ∨ ∃l. x = Build l ∧ f9 l = v') ∧
  (glob_op_CASE x f f0 v v0 v1 = v' ⇔
   (∃n. x = Global n ∧ f n = v') ∨ (∃n. x = SetGlobal n ∧ f0 n = v') ∨ x = AllocGlobal ∧ v = v' ∨
   x = GlobalsPtr ∧ v0 = v' ∨ x = SetGlobalsPtr ∧ v1 = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ φ : Type} :
    ∀ (x0 : Prop) (t1α : α) (t2α : α) (vα : α) (p : α × β)
      (vγ : γ) (x2 : cmp_result) (v'α : α) (x3 : closLang.const_part) (x4 : ast.word_size)
      (v0α : α) (v1α : α) (x5 : result α β) (x6 : error_result α) (vβ : β)
      (x7 : bvlSem.v) (x8 : ref α) (x9 : Option α) (v'β : β) (x10 : List α)
      (x11 : Sum α β) (x12 : closLang.op) (x13 : closLang.mem_op) (v2α : α) (v3α : α)
      (v4α : α) (v5α : α) (v6α : α) (v7α : α) (v8α : α)
      (v9α : α) (v10α : α) (v11α : α) (v12α : α) (v13α : α)
      (v14α : α) (v15α : α) (v16α : α) (v17α : α) (v18α : α)
      (v19α : α) (x14 : closLang.int_op) (x15 : closLang.word_op) (x16 : closLang.block_op) (x17 : closLang.glob_op)
      (x18 : ffi.ffi_result φ)
      f_pair (f_int : Int → α) f_con f0_int f1_str f2_w64 (f_value : α → γ) (f0_err : error_result β → γ) (f_raise : α → β) (f0_abort : semanticPrimitives.abort → β)
      f0_word f1_block f2_code f3_ptr f_array f0_bytes f1_thunk f2_mut f_cons f1_right
      f_nat f0_ffi f1_intop f2_wordop f3_blockop f4_globop f5_memop f6_thunkop f_bool f0_bool
      f1_bool f2_bool f3_cmp f4_bool f5_mut f1_small f_wordopw f0_shift f1_shiftvar f2_test
      f3_bool f4_fpc f5_fpu f6_fpb f7_fpt f0_nat f1_tag f2_nat f3_nat f4_test
      f5_nat f6_nat f7_const f8_part f9_build (f_return : ffi.ffi_state φ → List word8 → α) (f0_final : ffi.final_event → α),
    ((if x0 then t1α else t2α) = vα ↔ (x0 ↔ True) ∧ t1α = vα ∨ (x0 ↔ False) ∧ t2α = vα) ∧
    (pair_CASE p f_pair = vγ ↔ ∃ x y, p = (x,y) ∧ f_pair x y = vγ) ∧
    ((match x2 with | Cmp_val i => f_int i | Cmp_type_error => vα) = v'α ↔ (∃ i, x2 = Cmp_val i ∧ f_int i = v'α) ∨ x2 = Cmp_type_error ∧ vα = v'α) ∧
    (const_part_CASE x3 f_con f0_int f1_str f2_w64 = vα ↔
      (∃ n l, x3 = Con n l ∧ f_con n l = vα) ∨ (∃ i, x3 = closLang.const_part.Int i ∧ f0_int i = vα) ∨ (∃ m, x3 = Str m ∧ f1_str m = vα) ∨ ∃ c, x3 = closLang.const_part.W64 c ∧ f2_w64 c = vα) ∧
    ((match x4 with | ast.W8 => v0α | ast.W64 => v1α) = vα ↔ x4 = ast.W8 ∧ v0α = vα ∨ x4 = ast.W64 ∧ v1α = vα) ∧
    ((match x5 with | Rval a => f_value a | Rerr e => f0_err e) = vγ ↔ (∃ a, x5 = Rval a ∧ f_value a = vγ) ∨ ∃ e, x5 = Rerr e ∧ f0_err e = vγ) ∧
    ((match x6 with | Rraise a => f_raise a | Rabort a => f0_abort a) = vβ ↔ (∃ a, x6 = Rraise a ∧ f_raise a = vβ) ∨ ∃ a, x6 = Rabort a ∧ f0_abort a = vβ) ∧
    (v_CASE x7 f_int f0_word f1_block f2_code f3_ptr = vα ↔
      (∃ i, x7 = Number i ∧ f_int i = vα) ∨ (∃ c, x7 = Word64 c ∧ f0_word c = vα) ∨ (∃ n l, x7 = Block n l ∧ f1_block n l = vα) ∨
      (∃ n, x7 = CodePtr n ∧ f2_code n = vα) ∨ ∃ b n, x7 = RefPtr b n ∧ f3_ptr b n = vα) ∧
    (ref_CASE x8 f_array f0_bytes f1_thunk f2_mut = vβ ↔
      (∃ l, x8 = ValueArray l ∧ f_array l = vβ) ∨ (∃ b l, x8 = ByteArray b l ∧ f0_bytes b l = vβ) ∨ (∃ t a, x8 = bvlSem.Thunk t a ∧ f1_thunk t a = vβ) ∨
      ∃ n b l a l0, x8 = MutBlock n b l a l0 ∧ f2_mut n b l a l0 = vβ) ∧
    (option_CASE x9 vβ f_raise = v'β ↔ x9 = none ∧ vβ = v'β ∨ ∃ a, x9 = some a ∧ f_raise a = v'β) ∧
    (list_CASE x10 vβ f_cons = v'β ↔ x10 = [] ∧ vβ = v'β ∨ ∃ a l, x10 = a::l ∧ f_cons a l = v'β) ∧
    (sum_CASE x11 f_value f1_right = vγ ↔ (∃ x', x11 = Sum.inl x' ∧ f_value x' = vγ) ∨ ∃ y, x11 = Sum.inr y ∧ f1_right y = vγ) ∧
    (op_CASE x12 f_nat f0_ffi f1_intop f2_wordop f3_blockop f4_globop f5_memop vα f6_thunkop = v'α ↔
      (∃ n, x12 = Label n ∧ f_nat n = v'α) ∨ (∃ m, x12 = FFI m ∧ f0_ffi m = v'α) ∨ (∃ i, x12 = IntOp i ∧ f1_intop i = v'α) ∨
      (∃ w, x12 = WordOp w ∧ f2_wordop w = v'α) ∨ (∃ b, x12 = BlockOp b ∧ f3_blockop b = v'α) ∨ (∃ g, x12 = GlobOp g ∧ f4_globop g = v'α) ∨
      (∃ m, x12 = MemOp m ∧ f5_memop m = v'α) ∨ x12 = Install ∧ vα = v'α ∨ ∃ t, x12 = ThunkOp t ∧ f6_thunkop t = v'α) ∧
    (mem_op_CASE x13 vα v0α v1α v2α v3α f_bool v4α f0_bool v5α v6α v7α v8α v9α f1_bool f2_bool v10α v11α v12α v13α f3_cmp v14α v15α v16α f4_bool f5_mut v17α v18α v19α = v'α ↔
      x13 = Ref ∧ vα = v'α ∨ x13 = Update ∧ v0α = v'α ∨ x13 = El ∧ v1α = v'α ∨ x13 = Length ∧ v2α = v'α ∨ x13 = LengthByte ∧ v3α = v'α ∨
      (∃ b, x13 = RefByte b ∧ f_bool b = v'α) ∨ x13 = RefArray ∧ v4α = v'α ∨ (∃ b, x13 = ScanByte b ∧ f0_bool b = v'α) ∨
      x13 = DerefByte ∧ v5α = v'α ∨ x13 = UpdateByte ∧ v6α = v'α ∨ x13 = DerefBit ∧ v7α = v'α ∨ x13 = UpdateBit ∧ v8α = v'α ∨
      x13 = ConcatByteVec ∧ v9α = v'α ∨ (∃ b, x13 = CopyWord b ∧ f1_bool b = v'α) ∨ (∃ b, x13 = CopyByte b ∧ f2_bool b = v'α) ∨
      x13 = FromListByte ∧ v10α = v'α ∨ x13 = ToListByte ∧ v11α = v'α ∨ x13 = LengthByteVec ∧ v12α = v'α ∨
      x13 = DerefByteVec ∧ v13α = v'α ∨ (∃ b o', x13 = StringCmp b o' ∧ f3_cmp b o' = v'α) ∨ x13 = XorByte ∧ v14α = v'α ∨
      x13 = BoundsCheckArray ∧ v15α = v'α ∨ x13 = BoundsCheckBit ∧ v16α = v'α ∨ (∃ b, x13 = BoundsCheckByte b ∧ f4_bool b = v'α) ∨
      (∃ n n0, x13 = MutCons n n0 ∧ f5_mut n n0 = v'α) ∨ x13 = UpdateCons ∧ v17α = v'α ∨ x13 = FinaliseCons ∧ v18α = v'α ∨
      x13 = ConfigGC ∧ v19α = v'α) ∧
    (int_op_CASE x14 f_int vα v0α v1α v2α v3α v4α v5α v6α v7α f0_bool f1_small = v'α ↔
      (∃ i, x14 = Const i ∧ f_int i = v'α) ∨ x14 = closLang.int_op.Add ∧ vα = v'α ∨ x14 = closLang.int_op.Sub ∧ v0α = v'α ∨ x14 = Mult ∧ v1α = v'α ∨ x14 = closLang.int_op.Div ∧ v2α = v'α ∨
      x14 = closLang.int_op.Mod ∧ v3α = v'α ∨ x14 = closLang.Less ∧ v4α = v'α ∨ x14 = LessEq ∧ v5α = v'α ∨ x14 = closLang.Greater ∧ v6α = v'α ∨ x14 = GreaterEq ∧ v7α = v'α ∨
      (∃ b, x14 = IsSmallnum b ∧ f0_bool b = v'α) ∨ ∃ s, x14 = Smallnum s ∧ f1_small s = v'α) ∧
    (word_op_CASE x15 f_wordopw f0_shift f1_shiftvar f2_test vα v0α f3_bool f4_fpc f5_fpu f6_fpb f7_fpt = v'α ↔
      (∃ w o', x15 = WordOpw w o' ∧ f_wordopw w o' = v'α) ∨ (∃ w s n, x15 = WordShift w s n ∧ f0_shift w s n = v'α) ∨
      (∃ w s, x15 = WordShiftVar w s ∧ f1_shiftvar w s = v'α) ∨ (∃ w t, x15 = WordTest w t ∧ f2_test w t = v'α) ∨ x15 = WordFromInt ∧ vα = v'α ∨
      x15 = WordToInt ∧ v0α = v'α ∨ (∃ b, x15 = WordFromWord b ∧ f3_bool b = v'α) ∨ (∃ f', x15 = FP_cmp f' ∧ f4_fpc f' = v'α) ∨
      (∃ f', x15 = FP_uop f' ∧ f5_fpu f' = v'α) ∨ (∃ f', x15 = FP_bop f' ∧ f6_fpb f' = v'α) ∨ ∃ f', x15 = FP_top f' ∧ f7_fpt f' = v'α) ∧
    (block_op_CASE x16 f_nat f0_nat f1_tag f2_nat f3_nat vα f4_test v0α v1α f5_nat f6_nat v2α f7_const v3α v4α v5α f8_part f9_build = v'α ↔
      (∃ n, x16 = Cons n ∧ f_nat n = v'α) ∨ (∃ n, x16 = ElemAt n ∧ f0_nat n = v'α) ∨ (∃ n n0, x16 = TagLenEq n n0 ∧ f1_tag n n0 = v'α) ∨
      (∃ n, x16 = LenEq n ∧ f2_nat n = v'α) ∨ (∃ n, x16 = TagEq n ∧ f3_nat n = v'α) ∨ x16 = LengthBlock ∧ vα = v'α ∨
      (∃ t, x16 = BoolTest t ∧ f4_test t = v'α) ∨ x16 = BoolNot ∧ v0α = v'α ∨ x16 = BoundsCheckBlock ∧ v1α = v'α ∨
      (∃ n, x16 = ConsExtend n ∧ f5_nat n = v'α) ∨ (∃ n, x16 = FromList n ∧ f6_nat n = v'α) ∨ x16 = ListAppend ∧ v2α = v'α ∨
      (∃ c, x16 = Constant c ∧ f7_const c = v'α) ∨ x16 = closLang.Equal ∧ v3α = v'α ∨ x16 = PolyCompare ∧ v4α = v'α ∨ x16 = PtrEqual ∧ v5α = v'α ∨
      (∃ c, x16 = EqualConst c ∧ f8_part c = v'α) ∨ ∃ l, x16 = Build l ∧ f9_build l = v'α) ∧
    (glob_op_CASE x17 f_nat f0_nat vα v0α v1α = v'α ↔
      (∃ n, x17 = Global n ∧ f_nat n = v'α) ∨ (∃ n, x17 = SetGlobal n ∧ f0_nat n = v'α) ∨ x17 = AllocGlobal ∧ vα = v'α ∨
      x17 = GlobalsPtr ∧ v0α = v'α ∨ x17 = SetGlobalsPtr ∧ v1α = v'α) ∧
    ((match x18 with | FFI_return a b => f_return a b | FFI_final a => f0_final a) = vα ↔ (∃ f' l, x18 = FFI_return f' l ∧ f_return f' l = vα) ∨ ∃ f', x18 = FFI_final f' ∧ f0_final f' = vα) := by
  intro x0 _ _ _ p _ x2 _ x3 x4 _ _ x5 x6 _ x7 x8 x9 _ x10 x11 x12 x13
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x14 x15 x16 x17 x18
  intros
  repeat' apply And.intro
  · by_cases h : x0 <;> simp [h]
  · cases p <;> simp [pair_CASE, and_assoc, -eq_iff_iff]
  · cases x2 <;> simp
  · cases x3 <;> simp [const_part_CASE, and_assoc, -eq_iff_iff]
  · cases x4 <;> simp
  · cases x5 <;> simp
  · cases x6 <;> simp
  · cases x7 <;> simp [v_CASE, and_assoc, -eq_iff_iff]
  · cases x8 <;> simp [ref_CASE, and_assoc, -eq_iff_iff]
  · cases x9 <;> simp [option_CASE, -eq_iff_iff]
  · cases x10 <;> simp [list_CASE, and_assoc, -eq_iff_iff]
  · cases x11 <;> simp [sum_CASE, -eq_iff_iff]
  · cases x12 <;> simp [op_CASE, and_assoc, -eq_iff_iff]
  · cases x13 <;> simp [mem_op_CASE, and_assoc, -eq_iff_iff]
  · cases x14 <;> simp [int_op_CASE, -eq_iff_iff]
  · cases x15 <;> simp [word_op_CASE, and_assoc, -eq_iff_iff]
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨x, hx⟩
      rename_i a
      cases a; cases x; exact hx
  · cases x16 <;> simp [block_op_CASE, and_assoc, -eq_iff_iff]
  · cases x17 <;> simp [glob_op_CASE, -eq_iff_iff]
  · cases x18 <;> simp [and_assoc]

/- HOL4: do_app op vs s = res
    <=>
    vs = [] /\ do_app op [] s = res \/
    ?v vs1. vs = v::vs1 /\ do_app op (v::vs1) s = res -/
theorem do_app_split_list {κ φ : Type} :
    ∀ op vs (s : state κ φ) res,
      do_app op vs s = res
      ↔
      vs = [] ∧ do_app op [] s = res ∨
      ∃ v vs1, vs = v::vs1 ∧ do_app op (v::vs1) s = res := by
  intro op vs s res
  cases vs <;> simp [and_assoc]

/- HOL4: !f v z. (let (x,y) = z in f x y) = v ⇔ ∃x1 x2. z = (x1,x2) ∧ (f x1 x2 = v) -/
theorem pair_lam_lem {α β γ : Type} :
    ∀ (f : α → β → γ) v z, (let (x,y) := z; f x y) = v ↔ ∃ x1 x2, z = (x1,x2) ∧ f x1 x2 = v := by
  intro f v z
  cases z; simp [and_assoc]

/- HOL4: do_app op vs s = Rval (v,s') ⇔
  vs = [] ∧
  ((∃n'⁶'. op = Label n'⁶' ∧ n'⁶' ∈ domain s.code ∧ CodePtr n'⁶' = v ∧ s = s') ∨
   (∃v60. op = IntOp v60 ∧ do_int_app v60 [] = SOME v ∧ s = s') ∨
   (∃wordop. op = WordOp wordop ∧ do_word_app wordop [] = SOME v ∧ s = s') ∨
   (∃v62.
      op = BlockOp v62 ∧
      ((∃tag. v62 = Cons tag ∧ Block tag [] = v ∧ s = s') ∨
       ∃parts rs. v62 = Build parts ∧ do_build_const parts s.refs = (v,rs) ∧ s with refs := rs = s')) ∨
   (∃n. op = GlobOp (Global n) ∧ get_global n s.globals = SOME (SOME v) ∧ s = s') ∨
   op = MemOp Ref ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
   s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray []⟩ = s' ∨
   op = Install ∧ do_install [] s = Rval (v,s')) ∨
  ∃v' vs1.
    vs = v'::vs1 ∧
    ((v' = Boolv T ∨ v' = Boolv F) ∨
     (∃n'⁷' v86 cptr v104 ptr'¹¹' l l' ffi' ws'.
        op = FFI n'⁷' ∧ v' = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'¹¹'] ∧
        FLOOKUP s.refs cptr = SOME (ByteArray T l) ∧ FLOOKUP s.refs ptr'¹¹' = SOME (ByteArray F l') ∧
        call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_return ffi' ws' ∧ Unit = v ∧
        s with <|refs := s.refs⟨ptr'¹¹' ↦ ByteArray F ws'⟩; ffi := ffi'|> = s') ∨
     (∃v60.
        op = IntOp v60 ∧
        (vs1 = [] ∧ do_int_app v60 [v'] = SOME v ∧ s = s' ∨
         ∃v120 v121.
           vs1 = v120::v121 ∧
           (v121 = [] ∧ do_int_app v60 [v'; v120] = SOME v ∧ s = s' ∨
            ∃witness v127.
              v121 = witness::v127 ∧
              ((∃j. v120 = Number j ∧
                    ((∃i'¹⁰'.
                        v' = Number i'¹⁰' ∧
                        ((∃v176.
                            v60 = Const v176 ∧
                            do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                         v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                         v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧
                         s = s' ∨
                         (∃v177.
                            v60 = IsSmallnum v177 ∧
                            do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                         ∃smallop.
                           v60 = Smallnum smallop ∧
                           ((∃len v'.
                               v127 = [] ∧ smallnum_witness_length s.refs witness = SOME len ∧
                               bounded_smallnum_app (SOME len) smallop i'¹⁰' j = SOME v' ∧
                               ((∃n. v' = INL n ∧ Number n = v ∧ s = s') ∨ ∃b. v' = INR b ∧ Boolv b = v ∧ s = s')) ∨
                            ∃v183 v184.
                              v127 = v183::v184 ∧
                              do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = SOME v ∧
                              s = s'))) ∨
                     (∃v164. v' = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = SOME v ∧ s = s') ∨
                     (∃v165 v166.
                        v' = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = SOME v ∧
                        s = s') ∨
                     (∃v167.
                        v' = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = SOME v ∧ s = s') ∨
                     ∃v168 v169.
                       v' = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = SOME v ∧
                       s = s')) ∨
               (∃v143. v120 = Word64 v143 ∧ do_int_app v60 (v'::Word64 v143::witness::v127) = SOME v ∧ s = s') ∨
               (∃v144 v145.
                  v120 = Block v144 v145 ∧ do_int_app v60 (v'::Block v144 v145::witness::v127) = SOME v ∧ s = s') ∨
               (∃v146. v120 = CodePtr v146 ∧ do_int_app v60 (v'::CodePtr v146::witness::v127) = SOME v ∧ s = s') ∨
               ∃v147 v148.
                 v120 = RefPtr v147 v148 ∧ do_int_app v60 (v'::RefPtr v147 v148::witness::v127) = SOME v ∧ s = s')))) ∨
     (∃wordop. op = WordOp wordop ∧ do_word_app wordop (v'::vs1) = SOME v ∧ s = s') ∨
     (∃v62.
        op = BlockOp v62 ∧
        ((∃tag. v62 = Cons tag ∧ Block tag (v'::vs1) = v ∧ s = s') ∨
         (∃n''.
            v62 = ElemAt n'' ∧ vs1 = [] ∧
            ((∃tag'³' xs'³'. v' = Block tag'³' xs'³' ∧ n'' < LENGTH xs'³' ∧ xs'³'❲n''❳ = v ∧ s = s') ∨
             ∃v229 ptr' xs.
               v' = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = SOME (ValueArray xs) ∧ n'' < LENGTH xs ∧ xs❲n''❳ = v ∧
               s = s')) ∨
         (∃n'⁵' l' tag'⁹' xs'⁷'.
            v62 = TagLenEq n'⁵' l' ∧ v' = Block tag'⁹' xs'⁷' ∧ vs1 = [] ∧
            Boolv (tag'⁹' = n'⁵' ∧ LENGTH xs'⁷' = l') = v ∧ s = s') ∨
         (∃l tag'⁸' xs'⁶'. v62 = LenEq l ∧ v' = Block tag'⁸' xs'⁶' ∧ vs1 = [] ∧ Boolv (LENGTH xs'⁶' = l) = v ∧ s = s') ∨
         (∃n'⁴' tag'⁷' xs'⁵'. v62 = TagEq n'⁴' ∧ v' = Block tag'⁷' xs'⁵' ∧ vs1 = [] ∧ Boolv (tag'⁷' = n'⁴') = v ∧ s = s') ∨
         (∃tag'⁴' xs'⁴'. v62 = LengthBlock ∧ v' = Block tag'⁴' xs'⁴' ∧ vs1 = [] ∧ Number (&LENGTH xs'⁴') = v ∧ s = s') ∨
         (∃tag ys i.
            v62 = BoundsCheckBlock ∧ v' = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < &LENGTH ys) = v ∧ s = s') ∨
         (∃tag' v361 xs' xs len lower.
            v62 = ConsExtend tag' ∧ v' = Block v361 xs' ∧
            vs1 = Number lower::Number len::Number (&LENGTH xs + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
            ¬(lower + len > &LENGTH xs') ∧ &LENGTH xs + len ≠ 0 ∧
            Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
         (∃n'³' vs. v62 = FromList n'³' ∧ vs1 = [] ∧ v_to_list v' = SOME vs ∧ Block n'³' vs = v ∧ s = s') ∨
         (∃x2 xs ys.
            v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list v' = SOME xs ∧ v_to_list x2 = SOME ys ∧ list_to_v (xs ++ ys) = v ∧
            s = s') ∨
         (∃x2'' n. v62 = Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs v' x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
         (∃x2' n. v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs v' x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
         (∃x2'³' n.
            v62 = PtrEqual ∧ vs1 = [x2'³'] ∧ do_cmp s.refs v' x2'³' = Cmp_val n ∧
            Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
            s with ptr_eq_oracle := s.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s.ptr_eq_oracle 0)⦈ = s') ∨
         ∃v207.
           v62 = EqualConst v207 ∧ vs1 = [] ∧
           ((∃i j. v207 = Int i ∧ v' = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
            (∃i'' v22 p l.
               v207 = Str i'' ∧ v' = RefPtr v22 p ∧ FLOOKUP s.refs p = SOME (ByteArray T l) ∧
               Boolv (l = MAP (n2w ∘ ORD) (explode i'')) = v ∧ s = s') ∨
            ∃i' j. v207 = W64 i' ∧ v' = Word64 j ∧ Boolv (i' = j) = v ∧ s = s'))) ∨
     (∃v63.
        op = GlobOp v63 ∧ vs1 = [] ∧
        ((∃v529 i.
            v63 = Global v529 ∧ v' = Number i ∧ ¬(i < 0) ∧
            get_global (Num i + num_added_globals) s.globals = SOME (SOME v) ∧ s = s') ∨
         (∃n' v2.
            v63 = SetGlobal n' ∧ get_global n' s.globals = SOME v2 ∧ Unit = v ∧
            s with globals := s.globals❲n' ↦ SOME v'❳ = s') ∨
         ∃i'.
           v63 = AllocGlobal ∧ v' = Number i' ∧ ¬(i' < 0) ∧ Unit = v ∧
           s with globals := s.globals ++ REPLICATE (Num i') NONE = s')) ∨
     (∃v64.
        op = MemOp v64 ∧
        (v64 = Ref ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
         s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (v'::vs1)⟩ = s' ∨
         (∃v593 ptr'¹⁰' x i'⁹' xs.
            v64 = Update ∧ v' = RefPtr v593 ptr'¹⁰' ∧ vs1 = [Number i'⁹'; x] ∧
            FLOOKUP s.refs ptr'¹⁰' = SOME (ValueArray xs) ∧ 0 ≤ i'⁹' ∧ i'⁹' < &LENGTH xs ∧ Unit = v ∧
            s with refs := s.refs⟨ptr'¹⁰' ↦ ValueArray xs❲Num i'⁹' ↦ x❳⟩ = s') ∨
         (∃i''.
            v64 = El ∧ vs1 = [Number i''] ∧
            ((∃tag'' xs''. v' = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < LENGTH xs'') ∧ xs''❲Num i''❳ = v ∧ s = s') ∨
             ∃v659 ptr xs.
               v' = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = SOME (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < &LENGTH xs ∧
               xs❲Num i''❳ = v ∧ s = s')) ∨
         (∃v677 ptr'' xs.
            v64 = Length ∧ v' = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = SOME (ValueArray xs) ∧
            Number (&LENGTH xs) = v ∧ s = s') ∨
         (∃v699 ptr'³' v13 xs.
            v64 = LengthByte ∧ v' = RefPtr v699 ptr'³' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'³' = SOME (ByteArray v13 xs) ∧
            Number (&LENGTH xs) = v ∧ s = s') ∨
         (∃i'³' w.
            v64 = RefByte F ∧ vs1 = [Number (&w2n w)] ∧ v' = Number i'³' ∧ 0 ≤ i'³' ∧
            RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
            s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray F (REPLICATE (Num i'³') w)⟩ = s') ∨
         (∃v'' i'⁴'.
            v64 = RefArray ∧ vs1 = [v''] ∧ v' = Number i'⁴' ∧ 0 ≤ i'⁴' ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
            s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (REPLICATE (Num i'⁴') v'')⟩ = s') ∨
         (∃neq v799 ptr'⁴' b' end start v13 ws.
            v64 = ScanByte neq ∧ vs1 = [Number end; Number b'; RefPtr v799 ptr'⁴'] ∧ v' = Number start ∧
            FLOOKUP s.refs ptr'⁴' = SOME (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧
            end ≤ &LENGTH ws ∧ 0 ≤ b' ∧ b' < 256 ∧
            (Num end ≤ Num start ∧ Number (&Num end) = v ∧ s = s' ∨
             ¬(Num end ≤ Num start) ∧
             Number
               (&(Num start + LENGTH (FST (SPLITP (λw. w = i2w b' ⇔ ¬neq) (DROP (Num start) (TAKE (Num end) ws)))))) = v ∧
             s = s')) ∨
         (∃v863 ptr'⁵' i'⁵' v13 ws.
            v64 = DerefByte ∧ v' = RefPtr v863 ptr'⁵' ∧ vs1 = [Number i'⁵'] ∧
            FLOOKUP s.refs ptr'⁵' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &LENGTH ws ∧
            Number (&w2n ws❲Num i'⁵'❳) = v ∧ s = s') ∨
         (∃v903 ptr'⁶' i'⁶' f bs w.
            v64 = UpdateByte ∧ v' = RefPtr v903 ptr'⁶' ∧ vs1 = [Number i'⁶'; Number (&w2n w)] ∧
            FLOOKUP s.refs ptr'⁶' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &LENGTH bs ∧ Unit = v ∧
            s with refs := s.refs⟨ptr'⁶' ↦ ByteArray f bs❲Num i'⁶' ↦ w❳⟩ = s') ∨
         (∃v961 ptr'⁷' i'⁷' v13 ws.
            v64 = DerefBit ∧ v' = RefPtr v961 ptr'⁷' ∧ vs1 = [Number i'⁷'] ∧
            FLOOKUP s.refs ptr'⁷' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
            Boolv (ws❲Num i'⁷' DIV 8❳ ' (Num i'⁷' MOD 8)) = v ∧ s = s') ∨
         (∃v1001 ptr'⁸' v'' i'⁸' f bs.
            v64 = UpdateBit ∧ v' = RefPtr v1001 ptr'⁸' ∧ vs1 = [Number i'⁸'; v''] ∧
            FLOOKUP s.refs ptr'⁸' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁸' ∧ i'⁸' < &(8 * LENGTH bs) ∧
            (v'' = Boolv T ∨ v'' = Boolv F) ∧ Unit = v ∧
            s with
            refs :=
              s.refs⟨ptr'⁸' ↦ ByteArray f bs❲Num i'⁸' DIV 8 ↦ (Num i'⁸' MOD 8 :+ v'' = Boolv T) bs❲Num i'⁸' DIV 8❳❳⟩ =
            s') ∨
         (∃wss.
            v64 = ConcatByteVec ∧ vs1 = [] ∧
            (some wss. ∃ps.
               v_to_list v' = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
            SOME wss ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
            s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (FLAT wss)⟩ = s') ∨
         (∃v570.
            v64 = CopyWord v570 ∧
            ((∃len'' srcoff'.
                v570 ∧ vs1 = [Number srcoff'; Number len''] ∧
                ((∃tag'⁶' ws' ds.
                    v' = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s') ∨
                 ∃v1093 src' ws ds.
                   v' = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = SOME (ValueArray ws) ∧
                   copy_array (ws,srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s')) ∨
             ∃v1107 dst dstoff len' srcoff.
               ¬v570 ∧ vs1 = [Number srcoff; Number len'; RefPtr v1107 dst; Number dstoff] ∧
               ((∃tag'⁵' ws ds ds'.
                   v' = Block tag'⁵' ws ∧ FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                   copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                   s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s') ∨
                ∃v1171 src ws ds ds'.
                  v' = RefPtr v1171 src ∧ FLOOKUP s.refs src = SOME (ValueArray ws) ∧
                  FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                  copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                  s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s'))) ∨
         (∃v571.
            v64 = CopyByte v571 ∧
            ((∃v1189 src'' len'⁴' srcoff'³' v13 ws ds.
                v571 ∧ v' = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'³'; Number len'⁴'] ∧
                FLOOKUP s.refs src'' = SOME (ByteArray v13 ws) ∧ copy_array (ws,srcoff'³') len'⁴' NONE = SOME ds ∧
                RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
                s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T ds⟩ = s') ∨
             ∃v1189 src'' v1243 dst' dstoff' len'³' srcoff'' v17 ws fl ds ds'.
               ¬v571 ∧ v' = RefPtr v1189 src'' ∧
               vs1 = [Number srcoff''; Number len'³'; RefPtr v1243 dst'; Number dstoff'] ∧
               FLOOKUP s.refs src'' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = SOME (ByteArray fl ds) ∧
               copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = SOME ds' ∧ Unit = v ∧
               s with refs := s.refs⟨dst' ↦ ByteArray fl ds'⟩ = s')) ∨
         (∃ns.
            v64 = FromListByte ∧ vs1 = [] ∧
            (some ns. v_to_list v' = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = SOME ns ∧
            RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
            s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (MAP n2w ns)⟩ = s') ∨
         (∃v1319 ptr'⁹' f bs.
            v64 = ToListByte ∧ v' = RefPtr v1319 ptr'⁹' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'⁹' = SOME (ByteArray f bs) ∧
            list_to_v (MAP (λb. Number (&w2n b)) bs) = v ∧ s = s') ∨
         (∃b'³' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2.
            v64 = StringCmp b'³' cmp ∧ v' = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
            FLOOKUP s.refs s1 = SOME (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = SOME (ByteArray v39 ws2) ∧
            Boolv (str_cmp b'³' cmp (implode (MAP (CHR ∘ w2n) ws1)) (implode (MAP (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
         (∃v1381 dst'' v1399 src'³' v17 ws fl ds ds1.
            v64 = XorByte ∧ v' = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'³'] ∧
            FLOOKUP s.refs src'³' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = SOME (ByteArray fl ds) ∧
            xor_bytes ws ds = SOME ds1 ∧ Unit = v ∧ s with refs := s.refs⟨dst'' ↦ ByteArray fl ds1⟩ = s') ∨
         (∃v26 ptr i ws.
            v64 = BoundsCheckArray ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
            FLOOKUP s.refs ptr = SOME (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < &LENGTH ws) = v ∧ s = s') ∨
         (∃v26 ptr i v13 ws.
            v64 = BoundsCheckBit ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
            FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < &(8 * LENGTH ws)) = v ∧ s = s') ∨
         (∃v574 v26 ptr i v13 ws.
            v64 = BoundsCheckByte v574 ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
            FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧
            Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ &LENGTH ws) ∧ (v574 ∨ i < &LENGTH ws)) = v ∧ s = s') ∨
         ∃v1420 v1434. v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ v' = Number v1434 ∧ Unit = v ∧ s = s')) ∨
     op = Install ∧ do_install (v'::vs1) s = Rval (v,s') ∨
     ∃v65.
       op = ThunkOp v65 ∧
       (case v65 of
          AllocThunk m =>
            if bad_thunk_update m v' s.refs then
              case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
            else
              (case vs1 of
                 [] =>
                   Rval
                     (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                      s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m v'⟩)
               | v26::v27 => Rerr (Rabort Rtype_error))
        | UpdateThunk m' =>
          list_CASE vs1 (Rerr (Rabort Rtype_error))
            (λv'' v31.
               v_CASE v' (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                 (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                 (λv44.
                    if v44 then
                      (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                    else if bad_thunk_update m' v'' s.refs then
                      (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                    else
                      (λptr.
                         case v31 of
                           [] =>
                             (case FLOOKUP s.refs ptr of
                                NONE => Rerr (Rabort Rtype_error)
                              | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                              | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                              | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                              | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v''⟩)
                              | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                         | v48::v49 => Rerr (Rabort Rtype_error))))
        | ForceThunk => Rerr (Rabort Rtype_error)) = Rval (v,s')) ∧
    (v' ≠ Boolv T ∧ v' ≠ Boolv F ∨
     (v' ≠ Boolv F ∨
      (∃n'⁷' v86 cptr v104 ptr'¹¹' l l' ffi' ws'.
         op = FFI n'⁷' ∧ Boolv F = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'¹¹'] ∧
         FLOOKUP s.refs cptr = SOME (ByteArray T l) ∧ FLOOKUP s.refs ptr'¹¹' = SOME (ByteArray F l') ∧
         call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_return ffi' ws' ∧ Unit = v ∧
         s with <|refs := s.refs⟨ptr'¹¹' ↦ ByteArray F ws'⟩; ffi := ffi'|> = s') ∨
      (∃v60.
         op = IntOp v60 ∧
         (vs1 = [] ∧ do_int_app v60 [Boolv F] = SOME v ∧ s = s' ∨
          ∃v120 v121.
            vs1 = v120::v121 ∧
            (v121 = [] ∧ do_int_app v60 [Boolv F; v120] = SOME v ∧ s = s' ∨
             ∃witness v127.
               v121 = witness::v127 ∧
               ((∃j. v120 = Number j ∧
                     ((∃i'¹⁰'.
                         Boolv F = Number i'¹⁰' ∧
                         ((∃v176.
                             v60 = Const v176 ∧
                             do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                          v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                          v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧
                          s = s' ∨
                          (∃v177.
                             v60 = IsSmallnum v177 ∧
                             do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                          ∃smallop.
                            v60 = Smallnum smallop ∧
                            ((∃len v'.
                                v127 = [] ∧ smallnum_witness_length s.refs witness = SOME len ∧
                                bounded_smallnum_app (SOME len) smallop i'¹⁰' j = SOME v' ∧
                                ((∃n. v' = INL n ∧ Number n = v ∧ s = s') ∨ ∃b. v' = INR b ∧ Boolv b = v ∧ s = s')) ∨
                             ∃v183 v184.
                               v127 = v183::v184 ∧
                               do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = SOME v ∧
                               s = s'))) ∨
                      (∃v164.
                         Boolv F = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = SOME v ∧ s = s') ∨
                      (∃v165 v166.
                         Boolv F = Block v165 v166 ∧
                         do_int_app v60 (Block v165 v166::Number j::witness::v127) = SOME v ∧ s = s') ∨
                      (∃v167.
                         Boolv F = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = SOME v ∧
                         s = s') ∨
                      ∃v168 v169.
                        Boolv F = RefPtr v168 v169 ∧
                        do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = SOME v ∧ s = s')) ∨
                (∃v143. v120 = Word64 v143 ∧ do_int_app v60 (Boolv F::Word64 v143::witness::v127) = SOME v ∧ s = s') ∨
                (∃v144 v145.
                   v120 = Block v144 v145 ∧ do_int_app v60 (Boolv F::Block v144 v145::witness::v127) = SOME v ∧ s = s') ∨
                (∃v146. v120 = CodePtr v146 ∧ do_int_app v60 (Boolv F::CodePtr v146::witness::v127) = SOME v ∧ s = s') ∨
                ∃v147 v148.
                  v120 = RefPtr v147 v148 ∧ do_int_app v60 (Boolv F::RefPtr v147 v148::witness::v127) = SOME v ∧ s = s')))) ∨
      (∃wordop. op = WordOp wordop ∧ do_word_app wordop (Boolv F::vs1) = SOME v ∧ s = s') ∨
      (∃v62.
         op = BlockOp v62 ∧
         ((∃tag. v62 = Cons tag ∧ Block tag (Boolv F::vs1) = v ∧ s = s') ∨
          (∃n''.
             v62 = ElemAt n'' ∧ vs1 = [] ∧
             ((∃tag'³' xs'³'. Boolv F = Block tag'³' xs'³' ∧ n'' < LENGTH xs'³' ∧ xs'³'❲n''❳ = v ∧ s = s') ∨
              ∃v229 ptr' xs.
                Boolv F = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = SOME (ValueArray xs) ∧ n'' < LENGTH xs ∧
                xs❲n''❳ = v ∧ s = s')) ∨
          (∃n'⁵' l' tag'⁹' xs'⁷'.
             v62 = TagLenEq n'⁵' l' ∧ Boolv F = Block tag'⁹' xs'⁷' ∧ vs1 = [] ∧
             Boolv (tag'⁹' = n'⁵' ∧ LENGTH xs'⁷' = l') = v ∧ s = s') ∨
          (∃l tag'⁸' xs'⁶'.
             v62 = LenEq l ∧ Boolv F = Block tag'⁸' xs'⁶' ∧ vs1 = [] ∧ Boolv (LENGTH xs'⁶' = l) = v ∧ s = s') ∨
          (∃n'⁴' tag'⁷' xs'⁵'.
             v62 = TagEq n'⁴' ∧ Boolv F = Block tag'⁷' xs'⁵' ∧ vs1 = [] ∧ Boolv (tag'⁷' = n'⁴') = v ∧ s = s') ∨
          (∃tag'⁴' xs'⁴'.
             v62 = LengthBlock ∧ Boolv F = Block tag'⁴' xs'⁴' ∧ vs1 = [] ∧ Number (&LENGTH xs'⁴') = v ∧ s = s') ∨
          (∃test v2 l.
             v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv T ∨ v2 = Boolv F) ∧
             (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ l = [] ∧ Boolv (Boolv F = v2) = v ∧ s = s')) ∨
          v62 = BoolNot ∧ vs1 = [] ∧ Boolv T = v ∧ s = s' ∨
          (∃tag ys i.
             v62 = BoundsCheckBlock ∧ Boolv F = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < &LENGTH ys) = v ∧
             s = s') ∨
          (∃tag' v361 xs' xs len lower.
             v62 = ConsExtend tag' ∧ Boolv F = Block v361 xs' ∧
             vs1 = Number lower::Number len::Number (&LENGTH xs + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
             ¬(lower + len > &LENGTH xs') ∧ &LENGTH xs + len ≠ 0 ∧
             Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
          (∃n'³' vs. v62 = FromList n'³' ∧ vs1 = [] ∧ v_to_list (Boolv F) = SOME vs ∧ Block n'³' vs = v ∧ s = s') ∨
          (∃x2 xs ys.
             v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list (Boolv F) = SOME xs ∧ v_to_list x2 = SOME ys ∧
             list_to_v (xs ++ ys) = v ∧ s = s') ∨
          (∃x2'' n. v62 = Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs (Boolv F) x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
          (∃x2' n. v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs (Boolv F) x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
          (∃x2'³' n.
             v62 = PtrEqual ∧ vs1 = [x2'³'] ∧ do_cmp s.refs (Boolv F) x2'³' = Cmp_val n ∧
             Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
             s with ptr_eq_oracle := s.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s.ptr_eq_oracle 0)⦈ = s') ∨
          ∃v207.
            v62 = EqualConst v207 ∧ vs1 = [] ∧
            ((∃i j. v207 = Int i ∧ Boolv F = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
             (∃i'' v22 p l.
                v207 = Str i'' ∧ Boolv F = RefPtr v22 p ∧ FLOOKUP s.refs p = SOME (ByteArray T l) ∧
                Boolv (l = MAP (n2w ∘ ORD) (explode i'')) = v ∧ s = s') ∨
             ∃i' j. v207 = W64 i' ∧ Boolv F = Word64 j ∧ Boolv (i' = j) = v ∧ s = s'))) ∨
      (∃v63.
         op = GlobOp v63 ∧ vs1 = [] ∧
         ((∃v529 i.
             v63 = Global v529 ∧ Boolv F = Number i ∧ ¬(i < 0) ∧
             get_global (Num i + num_added_globals) s.globals = SOME (SOME v) ∧ s = s') ∨
          (∃n' v2.
             v63 = SetGlobal n' ∧ get_global n' s.globals = SOME v2 ∧ Unit = v ∧
             s with globals := s.globals❲n' ↦ SOME (Boolv F)❳ = s') ∨
          ∃i'.
            v63 = AllocGlobal ∧ Boolv F = Number i' ∧ ¬(i' < 0) ∧ Unit = v ∧
            s with globals := s.globals ++ REPLICATE (Num i') NONE = s')) ∨
      (∃v64.
         op = MemOp v64 ∧
         (v64 = Ref ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
          s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (Boolv F::vs1)⟩ = s' ∨
          (∃v593 ptr'¹⁰' x i'⁹' xs.
             v64 = Update ∧ Boolv F = RefPtr v593 ptr'¹⁰' ∧ vs1 = [Number i'⁹'; x] ∧
             FLOOKUP s.refs ptr'¹⁰' = SOME (ValueArray xs) ∧ 0 ≤ i'⁹' ∧ i'⁹' < &LENGTH xs ∧ Unit = v ∧
             s with refs := s.refs⟨ptr'¹⁰' ↦ ValueArray xs❲Num i'⁹' ↦ x❳⟩ = s') ∨
          (∃i''.
             v64 = El ∧ vs1 = [Number i''] ∧
             ((∃tag'' xs''. Boolv F = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < LENGTH xs'') ∧ xs''❲Num i''❳ = v ∧ s = s') ∨
              ∃v659 ptr xs.
                Boolv F = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = SOME (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < &LENGTH xs ∧
                xs❲Num i''❳ = v ∧ s = s')) ∨
          (∃v677 ptr'' xs.
             v64 = Length ∧ Boolv F = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = SOME (ValueArray xs) ∧
             Number (&LENGTH xs) = v ∧ s = s') ∨
          (∃v699 ptr'³' v13 xs.
             v64 = LengthByte ∧ Boolv F = RefPtr v699 ptr'³' ∧ vs1 = [] ∧
             FLOOKUP s.refs ptr'³' = SOME (ByteArray v13 xs) ∧ Number (&LENGTH xs) = v ∧ s = s') ∨
          (∃i'³' w.
             v64 = RefByte F ∧ vs1 = [Number (&w2n w)] ∧ Boolv F = Number i'³' ∧ 0 ≤ i'³' ∧
             RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
             s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray F (REPLICATE (Num i'³') w)⟩ = s') ∨
          (∃v'' i'⁴'.
             v64 = RefArray ∧ vs1 = [v''] ∧ Boolv F = Number i'⁴' ∧ 0 ≤ i'⁴' ∧
             RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
             s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (REPLICATE (Num i'⁴') v'')⟩ = s') ∨
          (∃neq v799 ptr'⁴' b' end start v13 ws.
             v64 = ScanByte neq ∧ vs1 = [Number end; Number b'; RefPtr v799 ptr'⁴'] ∧ Boolv F = Number start ∧
             FLOOKUP s.refs ptr'⁴' = SOME (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧
             end ≤ &LENGTH ws ∧ 0 ≤ b' ∧ b' < 256 ∧
             (Num end ≤ Num start ∧ Number (&Num end) = v ∧ s = s' ∨
              ¬(Num end ≤ Num start) ∧
              Number
                (&(Num start + LENGTH (FST (SPLITP (λw. w = i2w b' ⇔ ¬neq) (DROP (Num start) (TAKE (Num end) ws)))))) =
              v ∧ s = s')) ∨
          (∃v863 ptr'⁵' i'⁵' v13 ws.
             v64 = DerefByte ∧ Boolv F = RefPtr v863 ptr'⁵' ∧ vs1 = [Number i'⁵'] ∧
             FLOOKUP s.refs ptr'⁵' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &LENGTH ws ∧
             Number (&w2n ws❲Num i'⁵'❳) = v ∧ s = s') ∨
          (∃v903 ptr'⁶' i'⁶' f bs w.
             v64 = UpdateByte ∧ Boolv F = RefPtr v903 ptr'⁶' ∧ vs1 = [Number i'⁶'; Number (&w2n w)] ∧
             FLOOKUP s.refs ptr'⁶' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &LENGTH bs ∧ Unit = v ∧
             s with refs := s.refs⟨ptr'⁶' ↦ ByteArray f bs❲Num i'⁶' ↦ w❳⟩ = s') ∨
          (∃v961 ptr'⁷' i'⁷' v13 ws.
             v64 = DerefBit ∧ Boolv F = RefPtr v961 ptr'⁷' ∧ vs1 = [Number i'⁷'] ∧
             FLOOKUP s.refs ptr'⁷' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
             Boolv (ws❲Num i'⁷' DIV 8❳ ' (Num i'⁷' MOD 8)) = v ∧ s = s') ∨
          (∃v1001 ptr'⁸' v'' i'⁸' f bs.
             v64 = UpdateBit ∧ Boolv F = RefPtr v1001 ptr'⁸' ∧ vs1 = [Number i'⁸'; v''] ∧
             FLOOKUP s.refs ptr'⁸' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁸' ∧ i'⁸' < &(8 * LENGTH bs) ∧
             (v'' = Boolv T ∨ v'' = Boolv F) ∧ Unit = v ∧
             s with
             refs :=
               s.refs⟨ptr'⁸' ↦ ByteArray f bs❲Num i'⁸' DIV 8 ↦ (Num i'⁸' MOD 8 :+ v'' = Boolv T) bs❲Num i'⁸' DIV 8❳❳⟩ =
             s') ∨
          (∃wss.
             v64 = ConcatByteVec ∧ vs1 = [] ∧
             (some wss. ∃ps.
                v_to_list (Boolv F) = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
             SOME wss ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
             s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (FLAT wss)⟩ = s') ∨
          (∃v570.
             v64 = CopyWord v570 ∧
             ((∃len'' srcoff'.
                 v570 ∧ vs1 = [Number srcoff'; Number len''] ∧
                 ((∃tag'⁶' ws' ds.
                     Boolv F = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧
                     s = s') ∨
                  ∃v1093 src' ws ds.
                    Boolv F = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = SOME (ValueArray ws) ∧
                    copy_array (ws,srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s')) ∨
              ∃v1107 dst dstoff len' srcoff.
                ¬v570 ∧ vs1 = [Number srcoff; Number len'; RefPtr v1107 dst; Number dstoff] ∧
                ((∃tag'⁵' ws ds ds'.
                    Boolv F = Block tag'⁵' ws ∧ FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                    copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                    s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s') ∨
                 ∃v1171 src ws ds ds'.
                   Boolv F = RefPtr v1171 src ∧ FLOOKUP s.refs src = SOME (ValueArray ws) ∧
                   FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                   copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                   s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s'))) ∨
          (∃v571.
             v64 = CopyByte v571 ∧
             ((∃v1189 src'' len'⁴' srcoff'³' v13 ws ds.
                 v571 ∧ Boolv F = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'³'; Number len'⁴'] ∧
                 FLOOKUP s.refs src'' = SOME (ByteArray v13 ws) ∧ copy_array (ws,srcoff'³') len'⁴' NONE = SOME ds ∧
                 RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
                 s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T ds⟩ = s') ∨
              ∃v1189 src'' v1243 dst' dstoff' len'³' srcoff'' v17 ws fl ds ds'.
                ¬v571 ∧ Boolv F = RefPtr v1189 src'' ∧
                vs1 = [Number srcoff''; Number len'³'; RefPtr v1243 dst'; Number dstoff'] ∧
                FLOOKUP s.refs src'' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = SOME (ByteArray fl ds) ∧
                copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = SOME ds' ∧ Unit = v ∧
                s with refs := s.refs⟨dst' ↦ ByteArray fl ds'⟩ = s')) ∨
          (∃ns.
             v64 = FromListByte ∧ vs1 = [] ∧
             (some ns. v_to_list (Boolv F) = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = SOME ns ∧
             RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
             s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (MAP n2w ns)⟩ = s') ∨
          (∃v1319 ptr'⁹' f bs.
             v64 = ToListByte ∧ Boolv F = RefPtr v1319 ptr'⁹' ∧ vs1 = [] ∧
             FLOOKUP s.refs ptr'⁹' = SOME (ByteArray f bs) ∧ list_to_v (MAP (λb. Number (&w2n b)) bs) = v ∧ s = s') ∨
          (∃b'³' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2.
             v64 = StringCmp b'³' cmp ∧ Boolv F = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
             FLOOKUP s.refs s1 = SOME (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = SOME (ByteArray v39 ws2) ∧
             Boolv (str_cmp b'³' cmp (implode (MAP (CHR ∘ w2n) ws1)) (implode (MAP (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
          (∃v1381 dst'' v1399 src'³' v17 ws fl ds ds1.
             v64 = XorByte ∧ Boolv F = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'³'] ∧
             FLOOKUP s.refs src'³' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = SOME (ByteArray fl ds) ∧
             xor_bytes ws ds = SOME ds1 ∧ Unit = v ∧ s with refs := s.refs⟨dst'' ↦ ByteArray fl ds1⟩ = s') ∨
          (∃v26 ptr i ws.
             v64 = BoundsCheckArray ∧ Boolv F = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
             FLOOKUP s.refs ptr = SOME (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < &LENGTH ws) = v ∧ s = s') ∨
          (∃v26 ptr i v13 ws.
             v64 = BoundsCheckBit ∧ Boolv F = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
             FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < &(8 * LENGTH ws)) = v ∧ s = s') ∨
          (∃v574 v26 ptr i v13 ws.
             v64 = BoundsCheckByte v574 ∧ Boolv F = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
             FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧
             Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ &LENGTH ws) ∧ (v574 ∨ i < &LENGTH ws)) = v ∧ s = s') ∨
          ∃v1420 v1434. v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ Boolv F = Number v1434 ∧ Unit = v ∧ s = s')) ∨
      op = Install ∧ do_install (Boolv F::vs1) s = Rval (v,s') ∨
      ∃v65.
        op = ThunkOp v65 ∧
        (case v65 of
           AllocThunk m =>
             if bad_thunk_update m (Boolv F) s.refs then
               case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
             else
               (case vs1 of
                  [] =>
                    Rval
                      (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                       s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m (Boolv F)⟩)
                | v26::v27 => Rerr (Rabort Rtype_error))
         | UpdateThunk m' =>
           list_CASE vs1 (Rerr (Rabort Rtype_error))
             (λv'' v31.
                v_CASE (Boolv F) (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                  (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                  (λv44.
                     if v44 then
                       (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                     else if bad_thunk_update m' v'' s.refs then
                       (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                     else
                       (λptr.
                          case v31 of
                            [] =>
                              (case FLOOKUP s.refs ptr of
                                 NONE => Rerr (Rabort Rtype_error)
                               | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                               | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                               | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                               | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v''⟩)
                               | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                          | v48::v49 => Rerr (Rabort Rtype_error))))
         | ForceThunk => Rerr (Rabort Rtype_error)) = Rval (v,s')) ∧
     (v' = Boolv F ∨
      (v' ≠ Boolv T ∨
       (∃n'⁷' v86 cptr v104 ptr'¹¹' l l' ffi' ws'.
          op = FFI n'⁷' ∧ Boolv T = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'¹¹'] ∧
          FLOOKUP s.refs cptr = SOME (ByteArray T l) ∧ FLOOKUP s.refs ptr'¹¹' = SOME (ByteArray F l') ∧
          call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_return ffi' ws' ∧ Unit = v ∧
          s with <|refs := s.refs⟨ptr'¹¹' ↦ ByteArray F ws'⟩; ffi := ffi'|> = s') ∨
       (∃v60.
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [Boolv T] = SOME v ∧ s = s' ∨
           ∃v120 v121.
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [Boolv T; v120] = SOME v ∧ s = s' ∨
              ∃witness v127.
                v121 = witness::v127 ∧
                ((∃j. v120 = Number j ∧
                      ((∃i'¹⁰'.
                          Boolv T = Number i'¹⁰' ∧
                          ((∃v176.
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                           v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧
                           s = s' ∨
                           (∃v177.
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                           ∃smallop.
                             v60 = Smallnum smallop ∧
                             ((∃len v'.
                                 v127 = [] ∧ smallnum_witness_length s.refs witness = SOME len ∧
                                 bounded_smallnum_app (SOME len) smallop i'¹⁰' j = SOME v' ∧
                                 ((∃n. v' = INL n ∧ Number n = v ∧ s = s') ∨ ∃b. v' = INR b ∧ Boolv b = v ∧ s = s')) ∨
                              ∃v183 v184.
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = SOME v ∧
                                s = s'))) ∨
                       (∃v164.
                          Boolv T = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = SOME v ∧
                          s = s') ∨
                       (∃v165 v166.
                          Boolv T = Block v165 v166 ∧
                          do_int_app v60 (Block v165 v166::Number j::witness::v127) = SOME v ∧ s = s') ∨
                       (∃v167.
                          Boolv T = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = SOME v ∧
                          s = s') ∨
                       ∃v168 v169.
                         Boolv T = RefPtr v168 v169 ∧
                         do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = SOME v ∧ s = s')) ∨
                 (∃v143. v120 = Word64 v143 ∧ do_int_app v60 (Boolv T::Word64 v143::witness::v127) = SOME v ∧ s = s') ∨
                 (∃v144 v145.
                    v120 = Block v144 v145 ∧ do_int_app v60 (Boolv T::Block v144 v145::witness::v127) = SOME v ∧ s = s') ∨
                 (∃v146. v120 = CodePtr v146 ∧ do_int_app v60 (Boolv T::CodePtr v146::witness::v127) = SOME v ∧ s = s') ∨
                 ∃v147 v148.
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (Boolv T::RefPtr v147 v148::witness::v127) = SOME v ∧ s = s')))) ∨
       (∃wordop. op = WordOp wordop ∧ do_word_app wordop (Boolv T::vs1) = SOME v ∧ s = s') ∨
       (∃v62.
          op = BlockOp v62 ∧
          ((∃tag. v62 = Cons tag ∧ Block tag (Boolv T::vs1) = v ∧ s = s') ∨
           (∃n''.
              v62 = ElemAt n'' ∧ vs1 = [] ∧
              ((∃tag'³' xs'³'. Boolv T = Block tag'³' xs'³' ∧ n'' < LENGTH xs'³' ∧ xs'³'❲n''❳ = v ∧ s = s') ∨
               ∃v229 ptr' xs.
                 Boolv T = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = SOME (ValueArray xs) ∧ n'' < LENGTH xs ∧
                 xs❲n''❳ = v ∧ s = s')) ∨
           (∃n'⁵' l' tag'⁹' xs'⁷'.
              v62 = TagLenEq n'⁵' l' ∧ Boolv T = Block tag'⁹' xs'⁷' ∧ vs1 = [] ∧
              Boolv (tag'⁹' = n'⁵' ∧ LENGTH xs'⁷' = l') = v ∧ s = s') ∨
           (∃l tag'⁸' xs'⁶'.
              v62 = LenEq l ∧ Boolv T = Block tag'⁸' xs'⁶' ∧ vs1 = [] ∧ Boolv (LENGTH xs'⁶' = l) = v ∧ s = s') ∨
           (∃n'⁴' tag'⁷' xs'⁵'.
              v62 = TagEq n'⁴' ∧ Boolv T = Block tag'⁷' xs'⁵' ∧ vs1 = [] ∧ Boolv (tag'⁷' = n'⁴') = v ∧ s = s') ∨
           (∃tag'⁴' xs'⁴'.
              v62 = LengthBlock ∧ Boolv T = Block tag'⁴' xs'⁴' ∧ vs1 = [] ∧ Number (&LENGTH xs'⁴') = v ∧ s = s') ∨
           (∃test v2 l.
              v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv T ∨ v2 = Boolv F) ∧
              (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ l = [] ∧ Boolv (Boolv T = v2) = v ∧ s = s')) ∨
           v62 = BoolNot ∧ vs1 = [] ∧ Boolv F = v ∧ s = s' ∨
           (∃tag ys i.
              v62 = BoundsCheckBlock ∧ Boolv T = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < &LENGTH ys) = v ∧
              s = s') ∨
           (∃tag' v361 xs' xs len lower.
              v62 = ConsExtend tag' ∧ Boolv T = Block v361 xs' ∧
              vs1 = Number lower::Number len::Number (&LENGTH xs + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
              ¬(lower + len > &LENGTH xs') ∧ &LENGTH xs + len ≠ 0 ∧
              Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
           (∃n'³' vs. v62 = FromList n'³' ∧ vs1 = [] ∧ v_to_list (Boolv T) = SOME vs ∧ Block n'³' vs = v ∧ s = s') ∨
           (∃x2 xs ys.
              v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list (Boolv T) = SOME xs ∧ v_to_list x2 = SOME ys ∧
              list_to_v (xs ++ ys) = v ∧ s = s') ∨
           (∃x2'' n. v62 = Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs (Boolv T) x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
           (∃x2' n. v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs (Boolv T) x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
           (∃x2'³' n.
              v62 = PtrEqual ∧ vs1 = [x2'³'] ∧ do_cmp s.refs (Boolv T) x2'³' = Cmp_val n ∧
              Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
              s with ptr_eq_oracle := s.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s.ptr_eq_oracle 0)⦈ = s') ∨
           ∃v207.
             v62 = EqualConst v207 ∧ vs1 = [] ∧
             ((∃i j. v207 = Int i ∧ Boolv T = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
              (∃i'' v22 p l.
                 v207 = Str i'' ∧ Boolv T = RefPtr v22 p ∧ FLOOKUP s.refs p = SOME (ByteArray T l) ∧
                 Boolv (l = MAP (n2w ∘ ORD) (explode i'')) = v ∧ s = s') ∨
              ∃i' j. v207 = W64 i' ∧ Boolv T = Word64 j ∧ Boolv (i' = j) = v ∧ s = s'))) ∨
       (∃v63.
          op = GlobOp v63 ∧ vs1 = [] ∧
          ((∃v529 i.
              v63 = Global v529 ∧ Boolv T = Number i ∧ ¬(i < 0) ∧
              get_global (Num i + num_added_globals) s.globals = SOME (SOME v) ∧ s = s') ∨
           (∃n' v2.
              v63 = SetGlobal n' ∧ get_global n' s.globals = SOME v2 ∧ Unit = v ∧
              s with globals := s.globals❲n' ↦ SOME (Boolv T)❳ = s') ∨
           ∃i'.
             v63 = AllocGlobal ∧ Boolv T = Number i' ∧ ¬(i' < 0) ∧ Unit = v ∧
             s with globals := s.globals ++ REPLICATE (Num i') NONE = s')) ∨
       (∃v64.
          op = MemOp v64 ∧
          (v64 = Ref ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
           s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (Boolv T::vs1)⟩ = s' ∨
           (∃v593 ptr'¹⁰' x i'⁹' xs.
              v64 = Update ∧ Boolv T = RefPtr v593 ptr'¹⁰' ∧ vs1 = [Number i'⁹'; x] ∧
              FLOOKUP s.refs ptr'¹⁰' = SOME (ValueArray xs) ∧ 0 ≤ i'⁹' ∧ i'⁹' < &LENGTH xs ∧ Unit = v ∧
              s with refs := s.refs⟨ptr'¹⁰' ↦ ValueArray xs❲Num i'⁹' ↦ x❳⟩ = s') ∨
           (∃i''.
              v64 = El ∧ vs1 = [Number i''] ∧
              ((∃tag'' xs''. Boolv T = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < LENGTH xs'') ∧ xs''❲Num i''❳ = v ∧ s = s') ∨
               ∃v659 ptr xs.
                 Boolv T = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = SOME (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < &LENGTH xs ∧
                 xs❲Num i''❳ = v ∧ s = s')) ∨
           (∃v677 ptr'' xs.
              v64 = Length ∧ Boolv T = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = SOME (ValueArray xs) ∧
              Number (&LENGTH xs) = v ∧ s = s') ∨
           (∃v699 ptr'³' v13 xs.
              v64 = LengthByte ∧ Boolv T = RefPtr v699 ptr'³' ∧ vs1 = [] ∧
              FLOOKUP s.refs ptr'³' = SOME (ByteArray v13 xs) ∧ Number (&LENGTH xs) = v ∧ s = s') ∨
           (∃i'³' w.
              v64 = RefByte F ∧ vs1 = [Number (&w2n w)] ∧ Boolv T = Number i'³' ∧ 0 ≤ i'³' ∧
              RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray F (REPLICATE (Num i'³') w)⟩ = s') ∨
           (∃v'' i'⁴'.
              v64 = RefArray ∧ vs1 = [v''] ∧ Boolv T = Number i'⁴' ∧ 0 ≤ i'⁴' ∧
              RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (REPLICATE (Num i'⁴') v'')⟩ = s') ∨
           (∃neq v799 ptr'⁴' b' end start v13 ws.
              v64 = ScanByte neq ∧ vs1 = [Number end; Number b'; RefPtr v799 ptr'⁴'] ∧ Boolv T = Number start ∧
              FLOOKUP s.refs ptr'⁴' = SOME (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧
              end ≤ &LENGTH ws ∧ 0 ≤ b' ∧ b' < 256 ∧
              (Num end ≤ Num start ∧ Number (&Num end) = v ∧ s = s' ∨
               ¬(Num end ≤ Num start) ∧
               Number
                 (&(Num start + LENGTH (FST (SPLITP (λw. w = i2w b' ⇔ ¬neq) (DROP (Num start) (TAKE (Num end) ws)))))) =
               v ∧ s = s')) ∨
           (∃v863 ptr'⁵' i'⁵' v13 ws.
              v64 = DerefByte ∧ Boolv T = RefPtr v863 ptr'⁵' ∧ vs1 = [Number i'⁵'] ∧
              FLOOKUP s.refs ptr'⁵' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &LENGTH ws ∧
              Number (&w2n ws❲Num i'⁵'❳) = v ∧ s = s') ∨
           (∃v903 ptr'⁶' i'⁶' f bs w.
              v64 = UpdateByte ∧ Boolv T = RefPtr v903 ptr'⁶' ∧ vs1 = [Number i'⁶'; Number (&w2n w)] ∧
              FLOOKUP s.refs ptr'⁶' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &LENGTH bs ∧ Unit = v ∧
              s with refs := s.refs⟨ptr'⁶' ↦ ByteArray f bs❲Num i'⁶' ↦ w❳⟩ = s') ∨
           (∃v961 ptr'⁷' i'⁷' v13 ws.
              v64 = DerefBit ∧ Boolv T = RefPtr v961 ptr'⁷' ∧ vs1 = [Number i'⁷'] ∧
              FLOOKUP s.refs ptr'⁷' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
              Boolv (ws❲Num i'⁷' DIV 8❳ ' (Num i'⁷' MOD 8)) = v ∧ s = s') ∨
           (∃v1001 ptr'⁸' v'' i'⁸' f bs.
              v64 = UpdateBit ∧ Boolv T = RefPtr v1001 ptr'⁸' ∧ vs1 = [Number i'⁸'; v''] ∧
              FLOOKUP s.refs ptr'⁸' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁸' ∧ i'⁸' < &(8 * LENGTH bs) ∧
              (v'' = Boolv T ∨ v'' = Boolv F) ∧ Unit = v ∧
              s with
              refs :=
                s.refs⟨ptr'⁸' ↦ ByteArray f bs❲Num i'⁸' DIV 8 ↦ (Num i'⁸' MOD 8 :+ v'' = Boolv T) bs❲Num i'⁸' DIV 8❳❳⟩ =
              s') ∨
           (∃wss.
              v64 = ConcatByteVec ∧ vs1 = [] ∧
              (some wss. ∃ps.
                 v_to_list (Boolv T) = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
              SOME wss ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (FLAT wss)⟩ = s') ∨
           (∃v570.
              v64 = CopyWord v570 ∧
              ((∃len'' srcoff'.
                  v570 ∧ vs1 = [Number srcoff'; Number len''] ∧
                  ((∃tag'⁶' ws' ds.
                      Boolv T = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧
                      s = s') ∨
                   ∃v1093 src' ws ds.
                     Boolv T = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = SOME (ValueArray ws) ∧
                     copy_array (ws,srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s')) ∨
               ∃v1107 dst dstoff len' srcoff.
                 ¬v570 ∧ vs1 = [Number srcoff; Number len'; RefPtr v1107 dst; Number dstoff] ∧
                 ((∃tag'⁵' ws ds ds'.
                     Boolv T = Block tag'⁵' ws ∧ FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                     copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                     s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s') ∨
                  ∃v1171 src ws ds ds'.
                    Boolv T = RefPtr v1171 src ∧ FLOOKUP s.refs src = SOME (ValueArray ws) ∧
                    FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                    copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                    s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s'))) ∨
           (∃v571.
              v64 = CopyByte v571 ∧
              ((∃v1189 src'' len'⁴' srcoff'³' v13 ws ds.
                  v571 ∧ Boolv T = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'³'; Number len'⁴'] ∧
                  FLOOKUP s.refs src'' = SOME (ByteArray v13 ws) ∧ copy_array (ws,srcoff'³') len'⁴' NONE = SOME ds ∧
                  RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
                  s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T ds⟩ = s') ∨
               ∃v1189 src'' v1243 dst' dstoff' len'³' srcoff'' v17 ws fl ds ds'.
                 ¬v571 ∧ Boolv T = RefPtr v1189 src'' ∧
                 vs1 = [Number srcoff''; Number len'³'; RefPtr v1243 dst'; Number dstoff'] ∧
                 FLOOKUP s.refs src'' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = SOME (ByteArray fl ds) ∧
                 copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = SOME ds' ∧ Unit = v ∧
                 s with refs := s.refs⟨dst' ↦ ByteArray fl ds'⟩ = s')) ∨
           (∃ns.
              v64 = FromListByte ∧ vs1 = [] ∧
              (some ns. v_to_list (Boolv T) = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = SOME ns ∧
              RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (MAP n2w ns)⟩ = s') ∨
           (∃v1319 ptr'⁹' f bs.
              v64 = ToListByte ∧ Boolv T = RefPtr v1319 ptr'⁹' ∧ vs1 = [] ∧
              FLOOKUP s.refs ptr'⁹' = SOME (ByteArray f bs) ∧ list_to_v (MAP (λb. Number (&w2n b)) bs) = v ∧ s = s') ∨
           (∃b'³' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2.
              v64 = StringCmp b'³' cmp ∧ Boolv T = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
              FLOOKUP s.refs s1 = SOME (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = SOME (ByteArray v39 ws2) ∧
              Boolv (str_cmp b'³' cmp (implode (MAP (CHR ∘ w2n) ws1)) (implode (MAP (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
           (∃v1381 dst'' v1399 src'³' v17 ws fl ds ds1.
              v64 = XorByte ∧ Boolv T = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'³'] ∧
              FLOOKUP s.refs src'³' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = SOME (ByteArray fl ds) ∧
              xor_bytes ws ds = SOME ds1 ∧ Unit = v ∧ s with refs := s.refs⟨dst'' ↦ ByteArray fl ds1⟩ = s') ∨
           (∃v26 ptr i ws.
              v64 = BoundsCheckArray ∧ Boolv T = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < &LENGTH ws) = v ∧ s = s') ∨
           (∃v26 ptr i v13 ws.
              v64 = BoundsCheckBit ∧ Boolv T = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < &(8 * LENGTH ws)) = v ∧ s = s') ∨
           (∃v574 v26 ptr i v13 ws.
              v64 = BoundsCheckByte v574 ∧ Boolv T = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧
              Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ &LENGTH ws) ∧ (v574 ∨ i < &LENGTH ws)) = v ∧ s = s') ∨
           ∃v1420 v1434. v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ Boolv T = Number v1434 ∧ Unit = v ∧ s = s')) ∨
       op = Install ∧ do_install (Boolv T::vs1) s = Rval (v,s') ∨
       ∃v65.
         op = ThunkOp v65 ∧
         (case v65 of
            AllocThunk m =>
              if bad_thunk_update m (Boolv T) s.refs then
                case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (case vs1 of
                   [] =>
                     Rval
                       (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                        s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m (Boolv T)⟩)
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (λv'' v31.
                 v_CASE (Boolv T) (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                   (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                   (λv44.
                      if v44 then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v'' s.refs then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (λptr.
                           case v31 of
                             [] =>
                               (case FLOOKUP s.refs ptr of
                                  NONE => Rerr (Rabort Rtype_error)
                                | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v''⟩)
                                | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ForceThunk => Rerr (Rabort Rtype_error)) = Rval (v,s')) ∧
      (v' = Boolv T ∨
       (∃n'⁷' v86 cptr v104 ptr'¹¹' l l' ffi' ws'.
          op = FFI n'⁷' ∧ v' = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'¹¹'] ∧
          FLOOKUP s.refs cptr = SOME (ByteArray T l) ∧ FLOOKUP s.refs ptr'¹¹' = SOME (ByteArray F l') ∧
          call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_return ffi' ws' ∧ Unit = v ∧
          s with <|refs := s.refs⟨ptr'¹¹' ↦ ByteArray F ws'⟩; ffi := ffi'|> = s') ∨
       (∃v60.
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [v'] = SOME v ∧ s = s' ∨
           ∃v120 v121.
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [v'; v120] = SOME v ∧ s = s' ∨
              ∃witness v127.
                v121 = witness::v127 ∧
                ((∃j. v120 = Number j ∧
                      ((∃i'¹⁰'.
                          v' = Number i'¹⁰' ∧
                          ((∃v176.
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                           v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s' ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧
                           s = s' ∨
                           (∃v177.
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = SOME v ∧ s = s') ∨
                           ∃smallop.
                             v60 = Smallnum smallop ∧
                             ((∃len v'.
                                 v127 = [] ∧ smallnum_witness_length s.refs witness = SOME len ∧
                                 bounded_smallnum_app (SOME len) smallop i'¹⁰' j = SOME v' ∧
                                 ((∃n. v' = INL n ∧ Number n = v ∧ s = s') ∨ ∃b. v' = INR b ∧ Boolv b = v ∧ s = s')) ∨
                              ∃v183 v184.
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = SOME v ∧
                                s = s'))) ∨
                       (∃v164.
                          v' = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = SOME v ∧ s = s') ∨
                       (∃v165 v166.
                          v' = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = SOME v ∧
                          s = s') ∨
                       (∃v167.
                          v' = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = SOME v ∧ s = s') ∨
                       ∃v168 v169.
                         v' = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = SOME v ∧
                         s = s')) ∨
                 (∃v143. v120 = Word64 v143 ∧ do_int_app v60 (v'::Word64 v143::witness::v127) = SOME v ∧ s = s') ∨
                 (∃v144 v145.
                    v120 = Block v144 v145 ∧ do_int_app v60 (v'::Block v144 v145::witness::v127) = SOME v ∧ s = s') ∨
                 (∃v146. v120 = CodePtr v146 ∧ do_int_app v60 (v'::CodePtr v146::witness::v127) = SOME v ∧ s = s') ∨
                 ∃v147 v148.
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (v'::RefPtr v147 v148::witness::v127) = SOME v ∧ s = s')))) ∨
       (∃wordop. op = WordOp wordop ∧ do_word_app wordop (v'::vs1) = SOME v ∧ s = s') ∨
       (∃v62.
          op = BlockOp v62 ∧
          ((∃tag. v62 = Cons tag ∧ Block tag (v'::vs1) = v ∧ s = s') ∨
           (∃n''.
              v62 = ElemAt n'' ∧ vs1 = [] ∧
              ((∃tag'³' xs'³'. v' = Block tag'³' xs'³' ∧ n'' < LENGTH xs'³' ∧ xs'³'❲n''❳ = v ∧ s = s') ∨
               ∃v229 ptr' xs.
                 v' = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = SOME (ValueArray xs) ∧ n'' < LENGTH xs ∧ xs❲n''❳ = v ∧
                 s = s')) ∨
           (∃n'⁵' l' tag'⁹' xs'⁷'.
              v62 = TagLenEq n'⁵' l' ∧ v' = Block tag'⁹' xs'⁷' ∧ vs1 = [] ∧
              Boolv (tag'⁹' = n'⁵' ∧ LENGTH xs'⁷' = l') = v ∧ s = s') ∨
           (∃l tag'⁸' xs'⁶'. v62 = LenEq l ∧ v' = Block tag'⁸' xs'⁶' ∧ vs1 = [] ∧ Boolv (LENGTH xs'⁶' = l) = v ∧ s = s') ∨
           (∃n'⁴' tag'⁷' xs'⁵'.
              v62 = TagEq n'⁴' ∧ v' = Block tag'⁷' xs'⁵' ∧ vs1 = [] ∧ Boolv (tag'⁷' = n'⁴') = v ∧ s = s') ∨
           (∃tag'⁴' xs'⁴'. v62 = LengthBlock ∧ v' = Block tag'⁴' xs'⁴' ∧ vs1 = [] ∧ Number (&LENGTH xs'⁴') = v ∧ s = s') ∨
           (∃test v2 l.
              v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv T ∨ v2 = Boolv F) ∧
              (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ l = [] ∧ Boolv (v' = v2) = v ∧ s = s')) ∨
           (∃tag ys i.
              v62 = BoundsCheckBlock ∧ v' = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < &LENGTH ys) = v ∧
              s = s') ∨
           (∃tag' v361 xs' xs len lower.
              v62 = ConsExtend tag' ∧ v' = Block v361 xs' ∧
              vs1 = Number lower::Number len::Number (&LENGTH xs + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
              ¬(lower + len > &LENGTH xs') ∧ &LENGTH xs + len ≠ 0 ∧
              Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
           (∃n'³' vs. v62 = FromList n'³' ∧ vs1 = [] ∧ v_to_list v' = SOME vs ∧ Block n'³' vs = v ∧ s = s') ∨
           (∃x2 xs ys.
              v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list v' = SOME xs ∧ v_to_list x2 = SOME ys ∧
              list_to_v (xs ++ ys) = v ∧ s = s') ∨
           (∃x2'' n. v62 = Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs v' x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
           (∃x2' n. v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs v' x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
           (∃x2'³' n.
              v62 = PtrEqual ∧ vs1 = [x2'³'] ∧ do_cmp s.refs v' x2'³' = Cmp_val n ∧
              Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
              s with ptr_eq_oracle := s.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s.ptr_eq_oracle 0)⦈ = s') ∨
           ∃v207.
             v62 = EqualConst v207 ∧ vs1 = [] ∧
             ((∃i j. v207 = Int i ∧ v' = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
              (∃i'' v22 p l.
                 v207 = Str i'' ∧ v' = RefPtr v22 p ∧ FLOOKUP s.refs p = SOME (ByteArray T l) ∧
                 Boolv (l = MAP (n2w ∘ ORD) (explode i'')) = v ∧ s = s') ∨
              ∃i' j. v207 = W64 i' ∧ v' = Word64 j ∧ Boolv (i' = j) = v ∧ s = s'))) ∨
       (∃v63.
          op = GlobOp v63 ∧ vs1 = [] ∧
          ((∃v529 i.
              v63 = Global v529 ∧ v' = Number i ∧ ¬(i < 0) ∧
              get_global (Num i + num_added_globals) s.globals = SOME (SOME v) ∧ s = s') ∨
           (∃n' v2.
              v63 = SetGlobal n' ∧ get_global n' s.globals = SOME v2 ∧ Unit = v ∧
              s with globals := s.globals❲n' ↦ SOME v'❳ = s') ∨
           ∃i'.
             v63 = AllocGlobal ∧ v' = Number i' ∧ ¬(i' < 0) ∧ Unit = v ∧
             s with globals := s.globals ++ REPLICATE (Num i') NONE = s')) ∨
       (∃v64.
          op = MemOp v64 ∧
          (v64 = Ref ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
           s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (v'::vs1)⟩ = s' ∨
           (∃v593 ptr'¹⁰' x i'⁹' xs.
              v64 = Update ∧ v' = RefPtr v593 ptr'¹⁰' ∧ vs1 = [Number i'⁹'; x] ∧
              FLOOKUP s.refs ptr'¹⁰' = SOME (ValueArray xs) ∧ 0 ≤ i'⁹' ∧ i'⁹' < &LENGTH xs ∧ Unit = v ∧
              s with refs := s.refs⟨ptr'¹⁰' ↦ ValueArray xs❲Num i'⁹' ↦ x❳⟩ = s') ∨
           (∃i''.
              v64 = El ∧ vs1 = [Number i''] ∧
              ((∃tag'' xs''. v' = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < LENGTH xs'') ∧ xs''❲Num i''❳ = v ∧ s = s') ∨
               ∃v659 ptr xs.
                 v' = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = SOME (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < &LENGTH xs ∧
                 xs❲Num i''❳ = v ∧ s = s')) ∨
           (∃v677 ptr'' xs.
              v64 = Length ∧ v' = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = SOME (ValueArray xs) ∧
              Number (&LENGTH xs) = v ∧ s = s') ∨
           (∃v699 ptr'³' v13 xs.
              v64 = LengthByte ∧ v' = RefPtr v699 ptr'³' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'³' = SOME (ByteArray v13 xs) ∧
              Number (&LENGTH xs) = v ∧ s = s') ∨
           (∃i'³' w.
              v64 = RefByte F ∧ vs1 = [Number (&w2n w)] ∧ v' = Number i'³' ∧ 0 ≤ i'³' ∧
              RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray F (REPLICATE (Num i'³') w)⟩ = s') ∨
           (∃v'' i'⁴'.
              v64 = RefArray ∧ vs1 = [v''] ∧ v' = Number i'⁴' ∧ 0 ≤ i'⁴' ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ValueArray (REPLICATE (Num i'⁴') v'')⟩ = s') ∨
           (∃neq v799 ptr'⁴' b' end start v13 ws.
              v64 = ScanByte neq ∧ vs1 = [Number end; Number b'; RefPtr v799 ptr'⁴'] ∧ v' = Number start ∧
              FLOOKUP s.refs ptr'⁴' = SOME (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧
              end ≤ &LENGTH ws ∧ 0 ≤ b' ∧ b' < 256 ∧
              (Num end ≤ Num start ∧ Number (&Num end) = v ∧ s = s' ∨
               ¬(Num end ≤ Num start) ∧
               Number
                 (&(Num start + LENGTH (FST (SPLITP (λw. w = i2w b' ⇔ ¬neq) (DROP (Num start) (TAKE (Num end) ws)))))) =
               v ∧ s = s')) ∨
           (∃v863 ptr'⁵' i'⁵' v13 ws.
              v64 = DerefByte ∧ v' = RefPtr v863 ptr'⁵' ∧ vs1 = [Number i'⁵'] ∧
              FLOOKUP s.refs ptr'⁵' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁵' ∧ i'⁵' < &LENGTH ws ∧
              Number (&w2n ws❲Num i'⁵'❳) = v ∧ s = s') ∨
           (∃v903 ptr'⁶' i'⁶' f bs w.
              v64 = UpdateByte ∧ v' = RefPtr v903 ptr'⁶' ∧ vs1 = [Number i'⁶'; Number (&w2n w)] ∧
              FLOOKUP s.refs ptr'⁶' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &LENGTH bs ∧ Unit = v ∧
              s with refs := s.refs⟨ptr'⁶' ↦ ByteArray f bs❲Num i'⁶' ↦ w❳⟩ = s') ∨
           (∃v961 ptr'⁷' i'⁷' v13 ws.
              v64 = DerefBit ∧ v' = RefPtr v961 ptr'⁷' ∧ vs1 = [Number i'⁷'] ∧
              FLOOKUP s.refs ptr'⁷' = SOME (ByteArray v13 ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
              Boolv (ws❲Num i'⁷' DIV 8❳ ' (Num i'⁷' MOD 8)) = v ∧ s = s') ∨
           (∃v1001 ptr'⁸' v'' i'⁸' f bs.
              v64 = UpdateBit ∧ v' = RefPtr v1001 ptr'⁸' ∧ vs1 = [Number i'⁸'; v''] ∧
              FLOOKUP s.refs ptr'⁸' = SOME (ByteArray f bs) ∧ 0 ≤ i'⁸' ∧ i'⁸' < &(8 * LENGTH bs) ∧
              (v'' = Boolv T ∨ v'' = Boolv F) ∧ Unit = v ∧
              s with
              refs :=
                s.refs⟨ptr'⁸' ↦ ByteArray f bs❲Num i'⁸' DIV 8 ↦ (Num i'⁸' MOD 8 :+ v'' = Boolv T) bs❲Num i'⁸' DIV 8❳❳⟩ =
              s') ∨
           (∃wss.
              v64 = ConcatByteVec ∧ vs1 = [] ∧
              (some wss. ∃ps.
                 v_to_list v' = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
              SOME wss ∧ RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (FLAT wss)⟩ = s') ∨
           (∃v570.
              v64 = CopyWord v570 ∧
              ((∃len'' srcoff'.
                  v570 ∧ vs1 = [Number srcoff'; Number len''] ∧
                  ((∃tag'⁶' ws' ds.
                      v' = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s') ∨
                   ∃v1093 src' ws ds.
                     v' = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = SOME (ValueArray ws) ∧
                     copy_array (ws,srcoff') len'' NONE = SOME ds ∧ Block 0 ds = v ∧ s = s')) ∨
               ∃v1107 dst dstoff len' srcoff.
                 ¬v570 ∧ vs1 = [Number srcoff; Number len'; RefPtr v1107 dst; Number dstoff] ∧
                 ((∃tag'⁵' ws ds ds'.
                     v' = Block tag'⁵' ws ∧ FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                     copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                     s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s') ∨
                  ∃v1171 src ws ds ds'.
                    v' = RefPtr v1171 src ∧ FLOOKUP s.refs src = SOME (ValueArray ws) ∧
                    FLOOKUP s.refs dst = SOME (ValueArray ds) ∧
                    copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = SOME ds' ∧ Unit = v ∧
                    s with refs := s.refs⟨dst ↦ ValueArray ds'⟩ = s'))) ∨
           (∃v571.
              v64 = CopyByte v571 ∧
              ((∃v1189 src'' len'⁴' srcoff'³' v13 ws ds.
                  v571 ∧ v' = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'³'; Number len'⁴'] ∧
                  FLOOKUP s.refs src'' = SOME (ByteArray v13 ws) ∧ copy_array (ws,srcoff'³') len'⁴' NONE = SOME ds ∧
                  RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
                  s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T ds⟩ = s') ∨
               ∃v1189 src'' v1243 dst' dstoff' len'³' srcoff'' v17 ws fl ds ds'.
                 ¬v571 ∧ v' = RefPtr v1189 src'' ∧
                 vs1 = [Number srcoff''; Number len'³'; RefPtr v1243 dst'; Number dstoff'] ∧
                 FLOOKUP s.refs src'' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = SOME (ByteArray fl ds) ∧
                 copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = SOME ds' ∧ Unit = v ∧
                 s with refs := s.refs⟨dst' ↦ ByteArray fl ds'⟩ = s')) ∨
           (∃ns.
              v64 = FromListByte ∧ vs1 = [] ∧
              (some ns. v_to_list v' = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = SOME ns ∧
              RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs) = v ∧
              s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ ByteArray T (MAP n2w ns)⟩ = s') ∨
           (∃v1319 ptr'⁹' f bs.
              v64 = ToListByte ∧ v' = RefPtr v1319 ptr'⁹' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'⁹' = SOME (ByteArray f bs) ∧
              list_to_v (MAP (λb. Number (&w2n b)) bs) = v ∧ s = s') ∨
           (∃b'³' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2.
              v64 = StringCmp b'³' cmp ∧ v' = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
              FLOOKUP s.refs s1 = SOME (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = SOME (ByteArray v39 ws2) ∧
              Boolv (str_cmp b'³' cmp (implode (MAP (CHR ∘ w2n) ws1)) (implode (MAP (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
           (∃v1381 dst'' v1399 src'³' v17 ws fl ds ds1.
              v64 = XorByte ∧ v' = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'³'] ∧
              FLOOKUP s.refs src'³' = SOME (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = SOME (ByteArray fl ds) ∧
              xor_bytes ws ds = SOME ds1 ∧ Unit = v ∧ s with refs := s.refs⟨dst'' ↦ ByteArray fl ds1⟩ = s') ∨
           (∃v26 ptr i ws.
              v64 = BoundsCheckArray ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < &LENGTH ws) = v ∧ s = s') ∨
           (∃v26 ptr i v13 ws.
              v64 = BoundsCheckBit ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < &(8 * LENGTH ws)) = v ∧ s = s') ∨
           (∃v574 v26 ptr i v13 ws.
              v64 = BoundsCheckByte v574 ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = SOME (ByteArray v13 ws) ∧
              Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ &LENGTH ws) ∧ (v574 ∨ i < &LENGTH ws)) = v ∧ s = s') ∨
           ∃v1420 v1434. v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ v' = Number v1434 ∧ Unit = v ∧ s = s')) ∨
       op = Install ∧ do_install (v'::vs1) s = Rval (v,s') ∨
       ∃v65.
         op = ThunkOp v65 ∧
         (case v65 of
            AllocThunk m =>
              if bad_thunk_update m v' s.refs then
                case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (case vs1 of
                   [] =>
                     Rval
                       (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                        s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m v'⟩)
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (λv'' v31.
                 v_CASE v' (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                   (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                   (λv44.
                      if v44 then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v'' s.refs then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (λptr.
                           case v31 of
                             [] =>
                               (case FLOOKUP s.refs ptr of
                                  NONE => Rerr (Rabort Rtype_error)
                                | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v''⟩)
                                | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ForceThunk => Rerr (Rabort Rtype_error)) = Rval (v,s')))) -/
theorem do_app_cases_val {κ φ : Type} :
    ∀ op vs (s : state κ φ) v s',
    let nonemptyCases (v' : bvlSem.v) (vs1 : List bvlSem.v)
        (onBool : closLang.block_op → Prop → Prop) : Prop :=
      (∃ n'7' v86 cptr v104 ptr'11' l l' ffi' ws',
          op = FFI n'7' ∧ v' = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'11'] ∧
          FLOOKUP s.refs cptr = some (ByteArray True l) ∧ FLOOKUP s.refs ptr'11' = some (ByteArray False l') ∧
          call_FFI s.ffi (ExtCall n'7') l l' = FFI_return ffi' ws' ∧ bvlSem.Unit = v ∧
          { s with refs := FUPDATE s.refs (ptr'11', ByteArray False ws'), ffi := ffi' } = s') ∨
       (∃ v60,
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [v'] = some v ∧ s = s' ∨
           ∃ v120 v121,
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [v', v120] = some v ∧ s = s' ∨
              ∃ witness v127,
                v121 = witness::v127 ∧
                ((∃ j, v120 = Number j ∧
                      ((∃ i'10',
                          v' = Number i'10' ∧
                          ((∃ v176,
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'10'::Number j::witness::v127) = some v ∧ s = s') ∨
                           v60 = closLang.int_op.Add ∧ do_int_app closLang.int_op.Add (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Sub ∧ do_int_app closLang.int_op.Sub (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Div ∧ do_int_app closLang.int_op.Div (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Mod ∧ do_int_app closLang.int_op.Mod (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.Less ∧ do_int_app closLang.Less (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.Greater ∧ do_int_app closLang.Greater (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'10'::Number j::witness::v127) = some v ∧
                           s = s' ∨
                           (∃ v177,
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'10'::Number j::witness::v127) = some v ∧ s = s') ∨
                           ∃ smallop,
                             v60 = Smallnum smallop ∧
                             ((∃ len v',
                                 v127 = [] ∧ smallnum_witness_length s.refs witness = some len ∧
                                 backendProps.bounded_smallnum_app (some len) smallop i'10' j = some v' ∧
                                 ((∃ n, v' = Sum.inl n ∧ Number n = v ∧ s = s') ∨ ∃ b, v' = Sum.inr b ∧ Boolv b = v ∧ s = s')) ∨
                              ∃ v183 v184,
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'10'::Number j::witness::v183::v184) = some v ∧
                                s = s'))) ∨
                       (∃ v164, v' = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = some v ∧ s = s') ∨
                       (∃ v165 v166,
                          v' = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = some v ∧
                          s = s') ∨
                       (∃ v167,
                          v' = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = some v ∧ s = s') ∨
                       ∃ v168 v169,
                         v' = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = some v ∧
                         s = s')) ∨
                 (∃ v143, v120 = Word64 v143 ∧ do_int_app v60 (v'::Word64 v143::witness::v127) = some v ∧ s = s') ∨
                 (∃ v144 v145,
                    v120 = Block v144 v145 ∧ do_int_app v60 (v'::Block v144 v145::witness::v127) = some v ∧ s = s') ∨
                 (∃ v146, v120 = CodePtr v146 ∧ do_int_app v60 (v'::CodePtr v146::witness::v127) = some v ∧ s = s') ∨
                 ∃ v147 v148,
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (v'::RefPtr v147 v148::witness::v127) = some v ∧ s = s')))) ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop (v'::vs1) = some v ∧ s = s') ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ tag, v62 = Cons tag ∧ Block tag (v'::vs1) = v ∧ s = s') ∨
           (∃ n'',
              v62 = ElemAt n'' ∧ vs1 = [] ∧
              ((∃ tag'3' xs'3', v' = Block tag'3' xs'3' ∧ n'' < List.length xs'3' ∧ (EL (n'') xs'3') = v ∧ s = s') ∨
               ∃ v229 ptr' xs,
                 v' = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = some (ValueArray xs) ∧ n'' < List.length xs ∧ (EL (n'') xs) = v ∧
                 s = s')) ∨
           (∃ n'5' l' tag'9' xs'7',
              v62 = TagLenEq n'5' l' ∧ v' = Block tag'9' xs'7' ∧ vs1 = [] ∧
              Boolv (tag'9' = n'5' ∧ List.length xs'7' = l') = v ∧ s = s') ∨
           (∃ l tag'8' xs'6', v62 = LenEq l ∧ v' = Block tag'8' xs'6' ∧ vs1 = [] ∧ Boolv (List.length xs'6' = l) = v ∧ s = s') ∨
           (∃ n'4' tag'7' xs'5', v62 = TagEq n'4' ∧ v' = Block tag'7' xs'5' ∧ vs1 = [] ∧ Boolv (tag'7' = n'4') = v ∧ s = s') ∨
           (∃ tag'4' xs'4', v62 = LengthBlock ∧ v' = Block tag'4' xs'4' ∧ vs1 = [] ∧ Number (int_of_num (List.length xs'4')) = v ∧ s = s') ∨
           onBool v62 ((∃ tag ys i,
              v62 = BoundsCheckBlock ∧ v' = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < int_of_num (List.length ys)) = v ∧ s = s') ∨
           (∃ tag' v361 xs' xs len lower,
              v62 = ConsExtend tag' ∧ v' = Block v361 xs' ∧
              vs1 = Number lower::Number len::Number (int_of_num (List.length xs) + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
              ¬(lower + len > int_of_num (List.length xs')) ∧ int_of_num (List.length xs) + len ≠ 0 ∧
              Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
           (∃ n'3' vs, v62 = FromList n'3' ∧ vs1 = [] ∧ v_to_list v' = some vs ∧ Block n'3' vs = v ∧ s = s') ∨
           (∃ x2 xs ys,
              v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list v' = some xs ∧ v_to_list x2 = some ys ∧ list_to_v (xs ++ ys) = v ∧
              s = s') ∨
           (∃ x2'' n, v62 = closLang.Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs v' x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
           (∃ x2' n, v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs v' x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
           (∃ x2'3' n,
              v62 = PtrEqual ∧ vs1 = [x2'3'] ∧ do_cmp s.refs v' x2'3' = Cmp_val n ∧
              Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
              { s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle } = s') ∨
           ∃ v207,
             v62 = EqualConst v207 ∧ vs1 = [] ∧
             ((∃ i j, v207 = closLang.const_part.Int i ∧ v' = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
              (∃ i'' v22 p l,
                 v207 = Str i'' ∧ v' = RefPtr v22 p ∧ FLOOKUP s.refs p = some (ByteArray True l) ∧
                 Boolv (l = List.map (n2w ∘ ORD) (mlstring.explode i'')) = v ∧ s = s') ∨
              ∃ i' j, v207 = W64 i' ∧ v' = Word64 j ∧ Boolv (i' = j) = v ∧ s = s')))) ∨
       (∃ v63,
          op = GlobOp v63 ∧ vs1 = [] ∧
          ((∃ v529 i,
              v63 = Global v529 ∧ v' = Number i ∧ ¬(i < 0) ∧
              closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals = some (some v) ∧ s = s') ∨
           (∃ n' v2,
              v63 = SetGlobal n' ∧ closSem.get_global n' s.globals = some v2 ∧ bvlSem.Unit = v ∧
              { s with globals := LUPDATE (some v') n' s.globals } = s') ∨
           ∃ i',
             v63 = AllocGlobal ∧ v' = Number i' ∧ ¬(i' < 0) ∧ bvlSem.Unit = v ∧
             { s with globals := s.globals ++ REPLICATE (Num i') none } = s')) ∨
       (∃ v64,
          op = MemOp v64 ∧
          (v64 = Ref ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
           { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray (v'::vs1)) } = s' ∨
           (∃ v593 ptr'10' x i'9' xs,
              v64 = Update ∧ v' = RefPtr v593 ptr'10' ∧ vs1 = [Number i'9', x] ∧
              FLOOKUP s.refs ptr'10' = some (ValueArray xs) ∧ 0 ≤ i'9' ∧ i'9' < int_of_num (List.length xs) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'10', ValueArray (LUPDATE x (Num i'9') xs)) } = s') ∨
           (∃ i'',
              v64 = El ∧ vs1 = [Number i''] ∧
              ((∃ tag'' xs'', v' = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < List.length xs'') ∧ (EL (Num i'') xs'') = v ∧ s = s') ∨
               ∃ v659 ptr xs,
                 v' = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = some (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < int_of_num (List.length xs) ∧
                 (EL (Num i'') xs) = v ∧ s = s')) ∨
           (∃ v677 ptr'' xs,
              v64 = Length ∧ v' = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = some (ValueArray xs) ∧
              Number (int_of_num (List.length xs)) = v ∧ s = s') ∨
           (∃ v699 ptr'3' v13 xs,
              v64 = LengthByte ∧ v' = RefPtr v699 ptr'3' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'3' = some (ByteArray v13 xs) ∧
              Number (int_of_num (List.length xs)) = v ∧ s = s') ∨
           (∃ i'3' w,
              v64 = RefByte False ∧ vs1 = [Number (int_of_num (w2n w))] ∧ v' = Number i'3' ∧ 0 ≤ i'3' ∧
              RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray False (REPLICATE (Num i'3') w)) } = s') ∨
           (∃ v'' i'4',
              v64 = RefArray ∧ vs1 = [v''] ∧ v' = Number i'4' ∧ 0 ≤ i'4' ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray (REPLICATE (Num i'4') v'')) } = s') ∨
           (∃ neq v799 ptr'4' b' stop start v13 ws,
              v64 = ScanByte neq ∧ vs1 = [Number stop, Number b', RefPtr v799 ptr'4'] ∧ v' = Number start ∧
              FLOOKUP s.refs ptr'4' = some (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ int_of_num (List.length ws) ∧ 0 ≤ stop ∧
              stop ≤ int_of_num (List.length ws) ∧ 0 ≤ b' ∧ b' < 256 ∧
              (Num stop ≤ Num start ∧ Number (int_of_num (Num stop)) = v ∧ s = s' ∨
               ¬(Num stop ≤ Num start) ∧
               Number
                 (int_of_num (Num start + List.length (Prod.fst (SPLITP (fun w => w = i2w b' ↔ ¬neq) (DROP (Num start) (TAKE (Num stop) ws)))))) = v ∧
               s = s')) ∨
           (∃ v863 ptr'5' i'5' v13 ws,
              v64 = DerefByte ∧ v' = RefPtr v863 ptr'5' ∧ vs1 = [Number i'5'] ∧
              FLOOKUP s.refs ptr'5' = some (ByteArray v13 ws) ∧ 0 ≤ i'5' ∧ i'5' < int_of_num (List.length ws) ∧
              Number (int_of_num (w2n (EL (Num i'5') ws))) = v ∧ s = s') ∨
           (∃ v903 ptr'6' i'6' f bs w,
              v64 = UpdateByte ∧ v' = RefPtr v903 ptr'6' ∧ vs1 = [Number i'6', Number (int_of_num (w2n w))] ∧
              FLOOKUP s.refs ptr'6' = some (ByteArray f bs) ∧ 0 ≤ i'6' ∧ i'6' < int_of_num (List.length bs) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'6', ByteArray f (LUPDATE w (Num i'6') bs)) } = s') ∨
           (∃ v961 ptr'7' i'7' v13 ws,
              v64 = DerefBit ∧ v' = RefPtr v961 ptr'7' ∧ vs1 = [Number i'7'] ∧
              FLOOKUP s.refs ptr'7' = some (ByteArray v13 ws) ∧ 0 ≤ i'7' ∧ i'7' < int_of_num (8 * List.length ws) ∧
              Boolv (fcp_index (EL (Num i'7' / 8) ws) (Num i'7' % 8)) = v ∧ s = s') ∨
           (∃ v1001 ptr'8' v'' i'8' f bs,
              v64 = UpdateBit ∧ v' = RefPtr v1001 ptr'8' ∧ vs1 = [Number i'8', v''] ∧
              FLOOKUP s.refs ptr'8' = some (ByteArray f bs) ∧ 0 ≤ i'8' ∧ i'8' < int_of_num (8 * List.length bs) ∧
              (v'' = Boolv True ∨ v'' = Boolv False) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'8', ByteArray f (LUPDATE (FCP_UPDATE (Num i'8' % 8) (v'' = Boolv True) (EL (Num i'8' / 8) bs)) (Num i'8' / 8) bs)) } =
              s') ∨
           (∃ wss,
              v64 = ConcatByteVec ∧ vs1 = [] ∧
              (option_some fun wss => ∃ ps,
                 v_to_list v' = some (List.map (RefPtr True) ps) ∧ List.map (FLOOKUP s.refs) ps = List.map (some ∘ ByteArray True) wss) =
              some wss ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True (FLAT wss)) } = s') ∨
           (∃ v570,
              v64 = CopyWord v570 ∧
              ((∃ len'' srcoff',
                  v570 ∧ vs1 = [Number srcoff', Number len''] ∧
                  ((∃ tag'6' ws' ds,
                      v' = Block tag'6' ws' ∧ copy_array (ws',srcoff') len'' none = some ds ∧ Block 0 ds = v ∧ s = s') ∨
                   ∃ v1093 src' ws ds,
                     v' = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = some (ValueArray ws) ∧
                     copy_array (ws,srcoff') len'' none = some ds ∧ Block 0 ds = v ∧ s = s')) ∨
               ∃ v1107 dst dstoff len' srcoff,
                 ¬v570 ∧ vs1 = [Number srcoff, Number len', RefPtr v1107 dst, Number dstoff] ∧
                 ((∃ tag'5' ws ds ds',
                     v' = Block tag'5' ws ∧ FLOOKUP s.refs dst = some (ValueArray ds) ∧
                     copy_array (ws,srcoff) len' (some (ds,dstoff)) = some ds' ∧ bvlSem.Unit = v ∧
                     { s with refs := FUPDATE s.refs (dst, ValueArray ds') } = s') ∨
                  ∃ v1171 src ws ds ds',
                    v' = RefPtr v1171 src ∧ FLOOKUP s.refs src = some (ValueArray ws) ∧
                    FLOOKUP s.refs dst = some (ValueArray ds) ∧
                    copy_array (ws,srcoff) len' (some (ds,dstoff)) = some ds' ∧ bvlSem.Unit = v ∧
                    { s with refs := FUPDATE s.refs (dst, ValueArray ds') } = s'))) ∨
           (∃ v571,
              v64 = CopyByte v571 ∧
              ((∃ v1189 src'' len'4' srcoff'3' v13 ws ds,
                  v571 ∧ v' = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'3', Number len'4'] ∧
                  FLOOKUP s.refs src'' = some (ByteArray v13 ws) ∧ copy_array (ws,srcoff'3') len'4' none = some ds ∧
                  RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
                  { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True ds) } = s') ∨
               ∃ v1189 src'' v1243 dst' dstoff' len'3' srcoff'' v17 ws fl ds ds',
                 ¬v571 ∧ v' = RefPtr v1189 src'' ∧
                 vs1 = [Number srcoff'', Number len'3', RefPtr v1243 dst', Number dstoff'] ∧
                 FLOOKUP s.refs src'' = some (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = some (ByteArray fl ds) ∧
                 copy_array (ws,srcoff'') len'3' (some (ds,dstoff')) = some ds' ∧ bvlSem.Unit = v ∧
                 { s with refs := FUPDATE s.refs (dst', ByteArray fl ds') } = s')) ∨
           (∃ ns,
              v64 = FromListByte ∧ vs1 = [] ∧
              (option_some fun ns => v_to_list v' = some (List.map (Number ∘ int_of_num) ns) ∧ EVERY (fun n => n < 256) ns) = some ns ∧
              RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True (List.map n2w ns)) } = s') ∨
           (∃ v1319 ptr'9' f bs,
              v64 = ToListByte ∧ v' = RefPtr v1319 ptr'9' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'9' = some (ByteArray f bs) ∧
              list_to_v (List.map (fun b => Number (int_of_num (w2n b))) bs) = v ∧ s = s') ∨
           (∃ b'3' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2,
              v64 = StringCmp b'3' cmp ∧ v' = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
              FLOOKUP s.refs s1 = some (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = some (ByteArray v39 ws2) ∧
              Boolv (semanticPrimitives.str_cmp b'3' cmp (mlstring.implode (List.map (CHR ∘ w2n) ws1)) (mlstring.implode (List.map (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
           (∃ v1381 dst'' v1399 src'3' v17 ws fl ds ds1,
              v64 = XorByte ∧ v' = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'3'] ∧
              FLOOKUP s.refs src'3' = some (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = some (ByteArray fl ds) ∧
              xor_bytes ws ds = some ds1 ∧ bvlSem.Unit = v ∧ { s with refs := FUPDATE s.refs (dst'', ByteArray fl ds1) } = s') ∨
           (∃ v26 ptr i ws,
              v64 = BoundsCheckArray ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < int_of_num (List.length ws)) = v ∧ s = s') ∨
           (∃ v26 ptr i v13 ws,
              v64 = BoundsCheckBit ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < int_of_num (8 * List.length ws)) = v ∧ s = s') ∨
           (∃ v574 v26 ptr i v13 ws,
              v64 = BoundsCheckByte v574 ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ByteArray v13 ws) ∧
              Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ int_of_num (List.length ws)) ∧ (v574 ∨ i < int_of_num (List.length ws))) = v ∧ s = s') ∨
           ∃ v1420 v1434, v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ v' = Number v1434 ∧ bvlSem.Unit = v ∧ s = s')) ∨
       op = Install ∧ do_install (α := bvlSem.v) (v'::vs1) s = Rval (v,s') ∨
       ∃ v65,
         op = ThunkOp v65 ∧
         (match v65 with
          | ast.AllocThunk m =>
              if bad_thunk_update m v' s.refs then
                match vs1 with | [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (match vs1 with
                 | [] =>
                     Rval
                       (RefPtr False (LEAST (fun ptr => ptr ∉ FDOM s.refs)),
                        { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), bvlSem.Thunk m v') })
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | ast.UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (fun v'' v31 =>
                 v_CASE v' (fun v39 => Rerr (Rabort Rtype_error)) (fun v40 => Rerr (Rabort Rtype_error))
                   (fun v41 v42 => Rerr (Rabort Rtype_error)) (fun v43 => Rerr (Rabort Rtype_error))
                   (fun v44 =>
                      if v44 then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v'' s.refs then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (fun ptr =>
                           match v31 with
                           | [] =>
                               (match FLOOKUP s.refs ptr with
                                | none => Rerr (Rabort Rtype_error)
                                | some (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk NotEvaluated v17) => Rval (bvlSem.Unit,{ s with refs := FUPDATE s.refs (ptr, bvlSem.Thunk m' v'') })
                                | some (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ast.ForceThunk => Rerr (Rabort Rtype_error)) = (Rval (v,s') : result (bvlSem.v × state κ φ) bvlSem.v)
    do_app op vs s = Rval (v,s') ↔
      vs = [] ∧
      ((∃ n'6', op = Label n'6' ∧ n'6' ∈ sptree.domain s.code ∧ CodePtr n'6' = v ∧ s = s') ∨
       (∃ v60, op = IntOp v60 ∧ do_int_app v60 [] = some v ∧ s = s') ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop [] = some v ∧ s = s') ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ tag, v62 = Cons tag ∧ Block tag [] = v ∧ s = s') ∨
           ∃ parts rs, v62 = Build parts ∧ do_build_const parts s.refs = (v,rs) ∧ { s with refs := rs } = s')) ∨
       (∃ n, op = GlobOp (Global n) ∧ closSem.get_global n s.globals = some (some v) ∧ s = s') ∨
       op = MemOp Ref ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
       { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray []) } = s' ∨
       op = Install ∧ do_install (α := bvlSem.v) [] s = Rval (v,s')) ∨
      ∃ v' vs1,
        vs = v'::vs1 ∧
        ((v' = Boolv True ∨ v' = Boolv False) ∨
         nonemptyCases v' vs1
            (fun v62 rest =>  rest)) ∧
        (v' ≠ Boolv True ∧ v' ≠ Boolv False ∨
         (v' ≠ Boolv False ∨
          nonemptyCases (Boolv False) vs1
            (fun v62 rest => (∃ test v2 l,
                 v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
                 (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (Boolv False = v2) = v ∧ s = s')) ∨
              v62 = BoolNot ∧ vs1 = [] ∧ Boolv True = v ∧ s = s' ∨ rest)) ∧
         (v' = Boolv False ∨
          (v' ≠ Boolv True ∨
           nonemptyCases (Boolv True) vs1
            (fun v62 rest => (∃ test v2 l,
                  v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
                  (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (Boolv True = v2) = v ∧ s = s')) ∨
               v62 = BoolNot ∧ vs1 = [] ∧ Boolv False = v ∧ s = s' ∨ rest)) ∧
          (v' = Boolv True ∨
           nonemptyCases v' vs1
            (fun v62 rest => (∃ test v2 l,
                  v62 = BoolTest test ∧ vs1 = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
                  (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (v' = v2) = v ∧ s = s')) ∨ rest)))) := by
  intro op vs s v s' nc
  have hn : nc = Aux.M10PartC.valCases op s v s' := rfl
  rw [hn]
  clear hn nc
  cases vs with
  | nil =>
    simp only [reduceCtorEq,false_and,exists_false,or_false, true_and, eq_self]
    exact Aux.M10PartC.valNil op s v s'
  | cons x xs =>
    simp only [reduceCtorEq, false_and, false_or,List.cons.injEq,and_assoc,exists_and_left,
      exists_eq_left']
    have no : (fun (_ : block_op) (r : Prop) => r) = Aux.M10PartC.valBool False False := by
      funext m r
      simp [Aux.M10PartC.valBool]
    have yes (a : bvlSem.v) (q : Prop) :
        (fun (m : block_op) (rest : Prop) =>
          (∃ test v2 l, m = BoolTest test ∧ xs = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
            (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (a = v2) = v ∧ s = s')) ∨
          m = BoolNot ∧ q ∨ rest)
        = Aux.M10PartC.valBool (∃ v2 l, xs = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
            (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (a = v2) = v ∧ s = s')) q := by
      funext m rest
      simp only [Aux.M10PartC.valBool,exists_and_left,exists_and_right]
    simp only [exists_and_left,ne_eq] at yes
    by_cases hf : x = Boolv False
    · subst x
      simp only [ne_eq,not_true_eq_false,Aux.M10PartC.valBools.symm,and_false,false_or,true_or,true_and,
        or_true, and_true]
      rw [yes,Aux.M10PartC.valAll]
      split
      · rename_i ht
        obtain ⟨test,rfl⟩ := ht
        exact Aux.M10PartC.valTest _ _ _ _ _ _ (.inr rfl)
      split
      · subst op; cases xs <;> simp [do_app,bvlSem.Error,Aux.M10PartC.valBools.symm]
      · rfl
    by_cases ht : x = Boolv True
    · subst x
      simp only [ne_eq,not_true_eq_false,Aux.M10PartC.valBools,false_and,false_or,true_or,true_and,
        or_true,and_true,not_false_eq_true]
      rw [yes,Aux.M10PartC.valAll]
      split
      · rename_i htest
        obtain ⟨test,rfl⟩ := htest
        exact Aux.M10PartC.valTest _ _ _ _ _ _ (.inl rfl)
      split
      · subst op; cases xs <;> simp [do_app,bvlSem.Error]
      · rfl
    simp only [ne_eq,ht,hf,false_and,false_or,true_or,true_and,or_true,and_true,not_false_eq_true,no,Aux.M10PartC.valAll]
    split
    · rename_i htest
      obtain ⟨test,rfl⟩ := htest
      rcases xs with _|⟨y,_|⟨z,ys⟩⟩ <;> simp [do_app,bvlSem.Error,ht,hf]
    split
    · subst op; cases xs <;> simp [do_app,bvlSem.Error,ht,hf]
    · rfl

set_option maxHeartbeats 40000000
/- HOL4: do_app op vs s = Rerr err ⇔
  vs = [] ∧
  ((∃n'⁶'. op = Label n'⁶' ∧ n'⁶' ∉ domain s.code ∧ Rabort Rtype_error = err) ∨
   (∃n'⁷'. op = FFI n'⁷' ∧ Rabort Rtype_error = err) ∨
   (∃v60. op = IntOp v60 ∧ do_int_app v60 [] = NONE ∧ Rabort Rtype_error = err) ∨
   (∃wordop. op = WordOp wordop ∧ do_word_app wordop [] = NONE ∧ Rabort Rtype_error = err) ∨
   (∃v62.
      op = BlockOp v62 ∧
      ((∃n''. v62 = ElemAt n'' ∧ Rabort Rtype_error = err) ∨
       (∃n'⁵' l'. v62 = TagLenEq n'⁵' l' ∧ Rabort Rtype_error = err) ∨ (∃l. v62 = LenEq l ∧ Rabort Rtype_error = err) ∨
       (∃n'⁴'. v62 = TagEq n'⁴' ∧ Rabort Rtype_error = err) ∨ v62 = LengthBlock ∧ Rabort Rtype_error = err ∨
       (∃test. v62 = BoolTest test ∧ Rabort Rtype_error = err) ∨ v62 = BoolNot ∧ Rabort Rtype_error = err ∨
       v62 = BoundsCheckBlock ∧ Rabort Rtype_error = err ∨ (∃tag'. v62 = ConsExtend tag' ∧ Rabort Rtype_error = err) ∨
       (∃n'³'. v62 = FromList n'³' ∧ Rabort Rtype_error = err) ∨ v62 = ListAppend ∧ Rabort Rtype_error = err ∨
       (∃v206. v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨ v62 = Equal ∧ Rabort Rtype_error = err ∨
       v62 = PolyCompare ∧ Rabort Rtype_error = err ∨ v62 = PtrEqual ∧ Rabort Rtype_error = err ∨
       ∃v207. v62 = EqualConst v207 ∧ Rabort Rtype_error = err)) ∨
   (∃v63.
      op = GlobOp v63 ∧
      ((∃n. v63 = Global n ∧
            (get_global n s.globals = NONE ∧ Rabort Rtype_error = err ∨
             get_global n s.globals = SOME NONE ∧ Rabort Rtype_error = err)) ∨
       (∃v522. v63 = SetGlobal v522 ∧ Rabort Rtype_error = err) ∨ v63 = AllocGlobal ∧ Rabort Rtype_error = err ∨
       v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨ v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err)) ∨
   (∃v64.
      op = MemOp v64 ∧
      (v64 = Update ∧ Rabort Rtype_error = err ∨ v64 = El ∧ Rabort Rtype_error = err ∨
       v64 = Length ∧ Rabort Rtype_error = err ∨ v64 = LengthByte ∧ Rabort Rtype_error = err ∨
       (∃v568. v64 = RefByte v568 ∧ Rabort Rtype_error = err) ∨ v64 = RefArray ∧ Rabort Rtype_error = err ∨
       (∃neq. v64 = ScanByte neq ∧ Rabort Rtype_error = err) ∨ v64 = DerefByte ∧ Rabort Rtype_error = err ∨
       v64 = UpdateByte ∧ Rabort Rtype_error = err ∨ v64 = DerefBit ∧ Rabort Rtype_error = err ∨
       v64 = UpdateBit ∧ Rabort Rtype_error = err ∨ v64 = ConcatByteVec ∧ Rabort Rtype_error = err ∨
       (∃v570. v64 = CopyWord v570 ∧ Rabort Rtype_error = err) ∨
       (∃v571. v64 = CopyByte v571 ∧ Rabort Rtype_error = err) ∨ v64 = FromListByte ∧ Rabort Rtype_error = err ∨
       v64 = ToListByte ∧ Rabort Rtype_error = err ∨ v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨
       v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
       (∃b'³' cmp. v64 = StringCmp b'³' cmp ∧ Rabort Rtype_error = err) ∨ v64 = XorByte ∧ Rabort Rtype_error = err ∨
       v64 = BoundsCheckArray ∧ Rabort Rtype_error = err ∨ v64 = BoundsCheckBit ∧ Rabort Rtype_error = err ∨
       (∃v574. v64 = BoundsCheckByte v574 ∧ Rabort Rtype_error = err) ∨
       (∃v575 v576. v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨ v64 = UpdateCons ∧ Rabort Rtype_error = err ∨
       v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨ v64 = ConfigGC ∧ Rabort Rtype_error = err)) ∨
   op = Install ∧ do_install [] s = Rerr err ∨ ∃v65. op = ThunkOp v65 ∧ Rabort Rtype_error = err) ∨
  ∃v vs1.
    vs = v::vs1 ∧
    ((v = Boolv T ∨ v = Boolv F) ∨ (∃n'⁶'. op = Label n'⁶' ∧ Rabort Rtype_error = err) ∨
     (∃n'⁷'.
        op = FFI n'⁷' ∧
        ((∃v81. v = Number v81 ∧ Rabort Rtype_error = err) ∨ (∃v82. v = Word64 v82 ∧ Rabort Rtype_error = err) ∨
         (∃v83 v84. v = Block v83 v84 ∧ Rabort Rtype_error = err) ∨ (∃v85. v = CodePtr v85 ∧ Rabort Rtype_error = err) ∨
         ∃v86 cptr.
           v = RefPtr v86 cptr ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v90 v91.
              vs1 = v90::v91 ∧
              ((∃v99. v90 = Number v99 ∧ Rabort Rtype_error = err) ∨
               (∃v100. v90 = Word64 v100 ∧ Rabort Rtype_error = err) ∨
               (∃v101 v102. v90 = Block v101 v102 ∧ Rabort Rtype_error = err) ∨
               (∃v103. v90 = CodePtr v103 ∧ Rabort Rtype_error = err) ∨
               ∃v104 ptr'¹¹'.
                 v90 = RefPtr v104 ptr'¹¹' ∧
                 (v91 = [] ∧
                  (FLOOKUP s.refs cptr = NONE ∧ Rabort Rtype_error = err ∨
                   ∃v5.
                     FLOOKUP s.refs cptr = SOME v5 ∧
                     ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                      (∃v17 l.
                         v5 = ByteArray v17 l ∧
                         (¬v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v27.
                            FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                            ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                             (∃v39 l'.
                                v27 = ByteArray v39 l' ∧ (¬v39 ∨ Rabort Rtype_error = err) ∧
                                (v39 ∨
                                 ∃outcome.
                                   call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_final outcome ∧
                                   Rabort (Rffi_error outcome) = err)) ∨
                             (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                             ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err)) ∧
                         (v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v27.
                            FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                            ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                             (∃v39 ws. v27 = ByteArray v39 ws ∧ Rabort Rtype_error = err) ∨
                             (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                             ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                      (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                      ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                  ∃v108 v109. v91 = v108::v109 ∧ Rabort Rtype_error = err))))) ∨
     (∃v60.
        op = IntOp v60 ∧
        (vs1 = [] ∧ do_int_app v60 [v] = NONE ∧ Rabort Rtype_error = err ∨
         ∃v120 v121.
           vs1 = v120::v121 ∧
           (v121 = [] ∧ do_int_app v60 [v; v120] = NONE ∧ Rabort Rtype_error = err ∨
            ∃witness v127.
              v121 = witness::v127 ∧
              ((∃j. v120 = Number j ∧
                    ((∃i'¹⁰'.
                        v = Number i'¹⁰' ∧
                        ((∃v176.
                            v60 = Const v176 ∧ do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                            Rabort Rtype_error = err) ∨
                         v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err ∨
                         (∃v177.
                            v60 = IsSmallnum v177 ∧
                            do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                            Rabort Rtype_error = err) ∨
                         ∃smallop.
                           v60 = Smallnum smallop ∧
                           (v127 = [] ∧
                            (smallnum_witness_length s.refs witness = NONE ∧ Rabort Rtype_error = err ∨
                             ∃len.
                               smallnum_witness_length s.refs witness = SOME len ∧
                               bounded_smallnum_app (SOME len) smallop i'¹⁰' j = NONE ∧ Rabort Rtype_error = err) ∨
                            ∃v183 v184.
                              v127 = v183::v184 ∧
                              do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = NONE ∧
                              Rabort Rtype_error = err))) ∨
                     (∃v164.
                        v = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = NONE ∧
                        Rabort Rtype_error = err) ∨
                     (∃v165 v166.
                        v = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = NONE ∧
                        Rabort Rtype_error = err) ∨
                     (∃v167.
                        v = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = NONE ∧
                        Rabort Rtype_error = err) ∨
                     ∃v168 v169.
                       v = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = NONE ∧
                       Rabort Rtype_error = err)) ∨
               (∃v143.
                  v120 = Word64 v143 ∧ do_int_app v60 (v::Word64 v143::witness::v127) = NONE ∧ Rabort Rtype_error = err) ∨
               (∃v144 v145.
                  v120 = Block v144 v145 ∧ do_int_app v60 (v::Block v144 v145::witness::v127) = NONE ∧
                  Rabort Rtype_error = err) ∨
               (∃v146.
                  v120 = CodePtr v146 ∧ do_int_app v60 (v::CodePtr v146::witness::v127) = NONE ∧
                  Rabort Rtype_error = err) ∨
               ∃v147 v148.
                 v120 = RefPtr v147 v148 ∧ do_int_app v60 (v::RefPtr v147 v148::witness::v127) = NONE ∧
                 Rabort Rtype_error = err)))) ∨
     (∃wordop. op = WordOp wordop ∧ do_word_app wordop (v::vs1) = NONE ∧ Rabort Rtype_error = err) ∨
     (∃v62.
        op = BlockOp v62 ∧
        ((∃n''.
            v62 = ElemAt n'' ∧
            (vs1 = [] ∧
             ((∃v224. v = Number v224 ∧ Rabort Rtype_error = err) ∨
              (∃v225. v = Word64 v225 ∧ Rabort Rtype_error = err) ∨
              (∃tag'³' xs'³'. v = Block tag'³' xs'³' ∧ ¬(n'' < LENGTH xs'³') ∧ Rabort Rtype_error = err) ∨
              (∃v228. v = CodePtr v228 ∧ Rabort Rtype_error = err) ∨
              ∃v229 ptr'.
                v = RefPtr v229 ptr' ∧
                (FLOOKUP s.refs ptr' = NONE ∧ Rabort Rtype_error = err ∨
                 ∃v1.
                   FLOOKUP s.refs ptr' = SOME v1 ∧
                   ((∃xs. v1 = ValueArray xs ∧ ¬(n'' < LENGTH xs) ∧ Rabort Rtype_error = err) ∨
                    (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                    (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                    ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
             ∃v215 v216. vs1 = v215::v216 ∧ Rabort Rtype_error = err)) ∨
         (∃n'⁵' l'.
            v62 = TagLenEq n'⁵' l' ∧
            ((∃v242. v = Number v242 ∧ Rabort Rtype_error = err) ∨ (∃v243. v = Word64 v243 ∧ Rabort Rtype_error = err) ∨
             (∃tag'⁹' xs'⁷' v251 v252. v = Block tag'⁹' xs'⁷' ∧ vs1 = v251::v252 ∧ Rabort Rtype_error = err) ∨
             (∃v246. v = CodePtr v246 ∧ Rabort Rtype_error = err) ∨
             ∃v247 v248. v = RefPtr v247 v248 ∧ Rabort Rtype_error = err)) ∨
         (∃l. v62 = LenEq l ∧
              ((∃v264. v = Number v264 ∧ Rabort Rtype_error = err) ∨
               (∃v265. v = Word64 v265 ∧ Rabort Rtype_error = err) ∨
               (∃tag'⁸' xs'⁶' v273 v274. v = Block tag'⁸' xs'⁶' ∧ vs1 = v273::v274 ∧ Rabort Rtype_error = err) ∨
               (∃v268. v = CodePtr v268 ∧ Rabort Rtype_error = err) ∨
               ∃v269 v270. v = RefPtr v269 v270 ∧ Rabort Rtype_error = err)) ∨
         (∃n'⁴'.
            v62 = TagEq n'⁴' ∧
            ((∃v286. v = Number v286 ∧ Rabort Rtype_error = err) ∨ (∃v287. v = Word64 v287 ∧ Rabort Rtype_error = err) ∨
             (∃tag'⁷' xs'⁵' v295 v296. v = Block tag'⁷' xs'⁵' ∧ vs1 = v295::v296 ∧ Rabort Rtype_error = err) ∨
             (∃v290. v = CodePtr v290 ∧ Rabort Rtype_error = err) ∨
             ∃v291 v292. v = RefPtr v291 v292 ∧ Rabort Rtype_error = err)) ∨
         v62 = LengthBlock ∧
         ((∃v308. v = Number v308 ∧ Rabort Rtype_error = err) ∨ (∃v309. v = Word64 v309 ∧ Rabort Rtype_error = err) ∨
          (∃tag'⁴' xs'⁴' v317 v318. v = Block tag'⁴' xs'⁴' ∧ vs1 = v317::v318 ∧ Rabort Rtype_error = err) ∨
          (∃v312. v = CodePtr v312 ∧ Rabort Rtype_error = err) ∨
          ∃v313 v314. v = RefPtr v313 v314 ∧ Rabort Rtype_error = err) ∨
         (∃test.
            v62 = BoolTest test ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v2 v326.
               vs1 = v2::v326 ∧
               (v326 = [] ∧ Rabort Rtype_error = err ∨ ∃v329 v330. v326 = v329::v330 ∧ Rabort Rtype_error = err))) ∨
         v62 = BoolNot ∧ (vs1 = [] ∧ Rabort Rtype_error = err ∨ ∃v337 v338. vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨
         v62 = BoundsCheckBlock ∧
         ((∃v11. v = Number v11 ∧ Rabort Rtype_error = err) ∨ (∃v12. v = Word64 v12 ∧ Rabort Rtype_error = err) ∨
          (∃tag ys.
             v = Block tag ys ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v20 v21.
                vs1 = v20::v21 ∧
                ((∃i v38 v39. v20 = Number i ∧ v21 = v38::v39 ∧ Rabort Rtype_error = err) ∨
                 (∃v30. v20 = Word64 v30 ∧ Rabort Rtype_error = err) ∨
                 (∃v31 v32. v20 = Block v31 v32 ∧ Rabort Rtype_error = err) ∨
                 (∃v33. v20 = CodePtr v33 ∧ Rabort Rtype_error = err) ∨
                 ∃v34 v35. v20 = RefPtr v34 v35 ∧ Rabort Rtype_error = err))) ∨
          (∃v15. v = CodePtr v15 ∧ Rabort Rtype_error = err) ∨ ∃v16 v17. v = RefPtr v16 v17 ∧ Rabort Rtype_error = err) ∨
         (∃tag'.
            v62 = ConsExtend tag' ∧
            ((∃v359. v = Number v359 ∧ Rabort Rtype_error = err) ∨ (∃v360. v = Word64 v360 ∧ Rabort Rtype_error = err) ∨
             (∃v361 xs'.
                v = Block v361 xs' ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v370 v371.
                   vs1 = v370::v371 ∧
                   (v371 = [] ∧ Rabort Rtype_error = err ∨
                    ∃v376 v377.
                      v371 = v376::v377 ∧
                      (v377 = [] ∧ Rabort Rtype_error = err ∨
                       ∃v382 xs.
                         v377 = v382::xs ∧
                         ((∃tot.
                             v382 = Number tot ∧
                             ((∃len.
                                 v376 = Number len ∧
                                 ((∃lower.
                                     v370 = Number lower ∧
                                     (lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨ tot ≠ &LENGTH xs + len) ∧
                                     Rabort Rtype_error = err) ∨
                                  (∃v441. v370 = Word64 v441 ∧ Rabort Rtype_error = err) ∨
                                  (∃v442 v443. v370 = Block v442 v443 ∧ Rabort Rtype_error = err) ∨
                                  (∃v444. v370 = CodePtr v444 ∧ Rabort Rtype_error = err) ∨
                                  ∃v445 v446. v370 = RefPtr v445 v446 ∧ Rabort Rtype_error = err)) ∨
                              (∃v420. v376 = Word64 v420 ∧ Rabort Rtype_error = err) ∨
                              (∃v421 v422. v376 = Block v421 v422 ∧ Rabort Rtype_error = err) ∨
                              (∃v423. v376 = CodePtr v423 ∧ Rabort Rtype_error = err) ∨
                              ∃v424 v425. v376 = RefPtr v424 v425 ∧ Rabort Rtype_error = err)) ∨
                          (∃v399. v382 = Word64 v399 ∧ Rabort Rtype_error = err) ∨
                          (∃v400 v401. v382 = Block v400 v401 ∧ Rabort Rtype_error = err) ∨
                          (∃v402. v382 = CodePtr v402 ∧ Rabort Rtype_error = err) ∨
                          ∃v403 v404. v382 = RefPtr v403 v404 ∧ Rabort Rtype_error = err))))) ∨
             (∃v363. v = CodePtr v363 ∧ Rabort Rtype_error = err) ∨
             ∃v364 v365. v = RefPtr v364 v365 ∧ Rabort Rtype_error = err)) ∨
         (∃n'³'.
            v62 = FromList n'³' ∧
            (vs1 = [] ∧ v_to_list v = NONE ∧ Rabort Rtype_error = err ∨
             ∃v453 v454. vs1 = v453::v454 ∧ Rabort Rtype_error = err)) ∨
         v62 = ListAppend ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃x2 v462.
            vs1 = x2::v462 ∧
            (v462 = [] ∧
             (v_to_list v = NONE ∧ Rabort Rtype_error = err ∨
              ∃xs. v_to_list v = SOME xs ∧ v_to_list x2 = NONE ∧ Rabort Rtype_error = err) ∨
             ∃v465 v466. v462 = v465::v466 ∧ Rabort Rtype_error = err)) ∨
         (∃v206. v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨
         v62 = Equal ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃x2'' v474.
            vs1 = x2''::v474 ∧
            (v474 = [] ∧ do_cmp s.refs v x2'' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
             ∃v477 v478. v474 = v477::v478 ∧ Rabort Rtype_error = err)) ∨
         v62 = PolyCompare ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃x2' v486.
            vs1 = x2'::v486 ∧
            (v486 = [] ∧ do_cmp s.refs v x2' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
             ∃v489 v490. v486 = v489::v490 ∧ Rabort Rtype_error = err)) ∨
         v62 = PtrEqual ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃x2'³' v498.
            vs1 = x2'³'::v498 ∧
            (v498 = [] ∧ do_cmp s.refs v x2'³' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
             ∃v501 v502. v498 = v501::v502 ∧ Rabort Rtype_error = err)) ∨
         (∃v207.
            v62 = EqualConst v207 ∧
            (vs1 = [] ∧
             ((∃v6 v23. v207 = Con v6 v23 ∧ Rabort Rtype_error = err) ∨
              (∃i. v207 = Int i ∧
                   ((∃v8. v = Word64 v8 ∧ Rabort Rtype_error = err) ∨
                    (∃v9 v10. v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                    (∃v11. v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                    ∃v12 v13. v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
              (∃i''.
                 v207 = Str i'' ∧
                 ((∃v8. v = Number v8 ∧ Rabort Rtype_error = err) ∨ (∃v9. v = Word64 v9 ∧ Rabort Rtype_error = err) ∨
                  (∃v10 v11. v = Block v10 v11 ∧ Rabort Rtype_error = err) ∨
                  (∃v14. v = CodePtr v14 ∧ Rabort Rtype_error = err) ∨
                  ∃v22 p.
                    v = RefPtr v22 p ∧
                    (FLOOKUP s.refs p = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v1.
                       FLOOKUP s.refs p = SOME v1 ∧
                       ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                        (∃l. v1 = ByteArray F l ∧ Rabort Rtype_error = err) ∨
                        (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                        ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
              ∃i'.
                v207 = W64 i' ∧
                ((∃v7. v = Number v7 ∧ Rabort Rtype_error = err) ∨
                 (∃v9 v10. v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                 (∃v11. v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                 ∃v12 v13. v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
             ∃v509 v510. vs1 = v509::v510 ∧ Rabort Rtype_error = err)) ∨
         ∃parts. v62 = Build parts ∧ Rabort Rtype_error = err)) ∨
     (∃v63.
        op = GlobOp v63 ∧
        (vs1 = [] ∧
         ((∃v529.
             v63 = Global v529 ∧
             ((∃i. v = Number i ∧
                   (i < 0 ∧ Rabort Rtype_error = err ∨
                    ¬(i < 0) ∧
                    (get_global (Num i + num_added_globals) s.globals = NONE ∧ Rabort Rtype_error = err ∨
                     get_global (Num i + num_added_globals) s.globals = SOME NONE ∧ Rabort Rtype_error = err))) ∨
              (∃v539. v = Word64 v539 ∧ Rabort Rtype_error = err) ∨
              (∃v540 v541. v = Block v540 v541 ∧ Rabort Rtype_error = err) ∨
              (∃v542. v = CodePtr v542 ∧ Rabort Rtype_error = err) ∨
              ∃v543 v544. v = RefPtr v543 v544 ∧ Rabort Rtype_error = err)) ∨
          (∃n'. v63 = SetGlobal n' ∧ get_global n' s.globals = NONE ∧ Rabort Rtype_error = err) ∨
          v63 = AllocGlobal ∧
          ((∃i'. v = Number i' ∧ i' < 0 ∧ Rabort Rtype_error = err) ∨
           (∃v553. v = Word64 v553 ∧ Rabort Rtype_error = err) ∨
           (∃v554 v555. v = Block v554 v555 ∧ Rabort Rtype_error = err) ∨
           (∃v556. v = CodePtr v556 ∧ Rabort Rtype_error = err) ∨
           ∃v557 v558. v = RefPtr v557 v558 ∧ Rabort Rtype_error = err) ∨ v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨
          v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err) ∨ ∃v525 v526. vs1 = v525::v526 ∧ Rabort Rtype_error = err)) ∨
     (∃v64.
        op = MemOp v64 ∧
        (v64 = Update ∧
         ((∃v588. v = Number v588 ∧ Rabort Rtype_error = err) ∨ (∃v589. v = Word64 v589 ∧ Rabort Rtype_error = err) ∨
          (∃v590 v591. v = Block v590 v591 ∧ Rabort Rtype_error = err) ∨
          (∃v592. v = CodePtr v592 ∧ Rabort Rtype_error = err) ∨
          ∃v593 ptr'¹⁰'.
            v = RefPtr v593 ptr'¹⁰' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v597 v598.
               vs1 = v597::v598 ∧
               (v598 = [] ∧ Rabort Rtype_error = err ∨
                ∃x v602.
                  v598 = x::v602 ∧
                  ((∃i'⁹'.
                      v597 = Number i'⁹' ∧
                      (v602 = [] ∧
                       (FLOOKUP s.refs ptr'¹⁰' = NONE ∧ Rabort Rtype_error = err ∨
                        ∃v1.
                          FLOOKUP s.refs ptr'¹⁰' = SOME v1 ∧
                          ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'⁹') ∨ ¬(i'⁹' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                           (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                           (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                           ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                       ∃v619 v620. v602 = v619::v620 ∧ Rabort Rtype_error = err)) ∨
                   (∃v611. v597 = Word64 v611 ∧ Rabort Rtype_error = err) ∨
                   (∃v612 v613. v597 = Block v612 v613 ∧ Rabort Rtype_error = err) ∨
                   (∃v614. v597 = CodePtr v614 ∧ Rabort Rtype_error = err) ∨
                   ∃v615 v616. v597 = RefPtr v615 v616 ∧ Rabort Rtype_error = err)))) ∨
         v64 = El ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃v627 v628.
            vs1 = v627::v628 ∧
            ((∃i''.
                v627 = Number i'' ∧
                (v628 = [] ∧
                 ((∃v654. v = Number v654 ∧ Rabort Rtype_error = err) ∨
                  (∃v655. v = Word64 v655 ∧ Rabort Rtype_error = err) ∨
                  (∃tag'' xs''.
                     v = Block tag'' xs'' ∧ (¬(0 ≤ i'') ∨ ¬(Num i'' < LENGTH xs'')) ∧ Rabort Rtype_error = err) ∨
                  (∃v658. v = CodePtr v658 ∧ Rabort Rtype_error = err) ∨
                  ∃v659 ptr.
                    v = RefPtr v659 ptr ∧
                    (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v1.
                       FLOOKUP s.refs ptr = SOME v1 ∧
                       ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'') ∨ ¬(i'' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                        (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                        (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                        ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                 ∃v645 v646. v628 = v645::v646 ∧ Rabort Rtype_error = err)) ∨
             (∃v637. v627 = Word64 v637 ∧ Rabort Rtype_error = err) ∨
             (∃v638 v639. v627 = Block v638 v639 ∧ Rabort Rtype_error = err) ∨
             (∃v640. v627 = CodePtr v640 ∧ Rabort Rtype_error = err) ∨
             ∃v641 v642. v627 = RefPtr v641 v642 ∧ Rabort Rtype_error = err)) ∨
         v64 = Length ∧
         ((∃v672. v = Number v672 ∧ Rabort Rtype_error = err) ∨ (∃v673. v = Word64 v673 ∧ Rabort Rtype_error = err) ∨
          (∃v674 v675. v = Block v674 v675 ∧ Rabort Rtype_error = err) ∨
          (∃v676. v = CodePtr v676 ∧ Rabort Rtype_error = err) ∨
          ∃v677 ptr''.
            v = RefPtr v677 ptr'' ∧
            (vs1 = [] ∧
             (FLOOKUP s.refs ptr'' = NONE ∧ Rabort Rtype_error = err ∨
              ∃v1.
                FLOOKUP s.refs ptr'' = SOME v1 ∧
                ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                 ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
             ∃v681 v682. vs1 = v681::v682 ∧ Rabort Rtype_error = err)) ∨
         v64 = LengthByte ∧
         ((∃v694. v = Number v694 ∧ Rabort Rtype_error = err) ∨ (∃v695. v = Word64 v695 ∧ Rabort Rtype_error = err) ∨
          (∃v696 v697. v = Block v696 v697 ∧ Rabort Rtype_error = err) ∨
          (∃v698. v = CodePtr v698 ∧ Rabort Rtype_error = err) ∨
          ∃v699 ptr'³'.
            v = RefPtr v699 ptr'³' ∧
            (vs1 = [] ∧
             (FLOOKUP s.refs ptr'³' = NONE ∧ Rabort Rtype_error = err ∨
              ∃v1.
                FLOOKUP s.refs ptr'³' = SOME v1 ∧
                ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                 ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
             ∃v703 v704. vs1 = v703::v704 ∧ Rabort Rtype_error = err)) ∨
         (∃v568.
            v64 = RefByte v568 ∧
            (v568 ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v711 v712.
                vs1 = v711::v712 ∧
                ((∃b. v711 = Number b ∧
                      ((∃i'³'.
                          v = Number i'³' ∧
                          (v712 = [] ∧ Rabort Rtype_error = err ∨
                           ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err)) ∨
                       (∃v735. v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                       (∃v736 v737. v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                       (∃v738. v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                       ∃v739 v740. v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                 (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                 (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                 (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                 ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)) ∨
             ¬v568 ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v711 v712.
                vs1 = v711::v712 ∧
                ((∃b. v711 = Number b ∧
                      ((∃i'³'.
                          v = Number i'³' ∧
                          ((∃w. (0 ≤ i'³' ∧ b = &w2n w) ∧ ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err) ∨
                           (∀w. ¬(0 ≤ i'³') ∨ b ≠ &w2n w) ∧
                           (v712 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err))) ∨
                       (∃v735. v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                       (∃v736 v737. v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                       (∃v738. v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                       ∃v739 v740. v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                 (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                 (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                 (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                 ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)))) ∨
         v64 = RefArray ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃v' v752.
            vs1 = v'::v752 ∧
            ((∃i'⁴'.
                v = Number i'⁴' ∧
                (0 ≤ i'⁴' ∧ (∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err) ∨
                 ¬(0 ≤ i'⁴') ∧
                 (v752 = [] ∧ Rabort Rtype_error = err ∨ ∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err))) ∨
             (∃v761. v = Word64 v761 ∧ Rabort Rtype_error = err) ∨
             (∃v762 v763. v = Block v762 v763 ∧ Rabort Rtype_error = err) ∨
             (∃v764. v = CodePtr v764 ∧ Rabort Rtype_error = err) ∨
             ∃v765 v766. v = RefPtr v765 v766 ∧ Rabort Rtype_error = err)) ∨
         (∃neq.
            v64 = ScanByte neq ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v777 v778.
               vs1 = v777::v778 ∧
               (v778 = [] ∧ Rabort Rtype_error = err ∨
                ∃v781 v782.
                  v778 = v781::v782 ∧
                  (v782 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v785 v786.
                     v782 = v785::v786 ∧
                     ((∃v794. v785 = Number v794 ∧ Rabort Rtype_error = err) ∨
                      (∃v795. v785 = Word64 v795 ∧ Rabort Rtype_error = err) ∨
                      (∃v796 v797. v785 = Block v796 v797 ∧ Rabort Rtype_error = err) ∨
                      (∃v798. v785 = CodePtr v798 ∧ Rabort Rtype_error = err) ∨
                      ∃v799 ptr'⁴'.
                        v785 = RefPtr v799 ptr'⁴' ∧
                        ((∃b'.
                            v781 = Number b' ∧
                            ((∃end.
                                v777 = Number end ∧
                                ((∃start.
                                    v = Number start ∧
                                    (v786 = [] ∧
                                     (FLOOKUP s.refs ptr'⁴' = NONE ∧ Rabort Rtype_error = err ∨
                                      ∃v1.
                                        FLOOKUP s.refs ptr'⁴' = SOME v1 ∧
                                        ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                         (∃v13 ws.
                                            v1 = ByteArray v13 ws ∧
                                            (¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws) ∨
                                             ¬(0 ≤ b') ∨ ¬(b' < 256)) ∧ Rabort Rtype_error = err) ∨
                                         (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                         ∃v17 v18 v19 v20 v21.
                                           v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                                     ∃v845 v846. v786 = v845::v846 ∧ Rabort Rtype_error = err)) ∨
                                 (∃v837. v = Word64 v837 ∧ Rabort Rtype_error = err) ∨
                                 (∃v838 v839. v = Block v838 v839 ∧ Rabort Rtype_error = err) ∨
                                 (∃v840. v = CodePtr v840 ∧ Rabort Rtype_error = err) ∨
                                 ∃v841 v842. v = RefPtr v841 v842 ∧ Rabort Rtype_error = err)) ∨
                             (∃v823. v777 = Word64 v823 ∧ Rabort Rtype_error = err) ∨
                             (∃v824 v825. v777 = Block v824 v825 ∧ Rabort Rtype_error = err) ∨
                             (∃v826. v777 = CodePtr v826 ∧ Rabort Rtype_error = err) ∨
                             ∃v827 v828. v777 = RefPtr v827 v828 ∧ Rabort Rtype_error = err)) ∨
                         (∃v809. v781 = Word64 v809 ∧ Rabort Rtype_error = err) ∨
                         (∃v810 v811. v781 = Block v810 v811 ∧ Rabort Rtype_error = err) ∨
                         (∃v812. v781 = CodePtr v812 ∧ Rabort Rtype_error = err) ∨
                         ∃v813 v814. v781 = RefPtr v813 v814 ∧ Rabort Rtype_error = err)))))) ∨
         v64 = DerefByte ∧
         ((∃v858. v = Number v858 ∧ Rabort Rtype_error = err) ∨ (∃v859. v = Word64 v859 ∧ Rabort Rtype_error = err) ∨
          (∃v860 v861. v = Block v860 v861 ∧ Rabort Rtype_error = err) ∨
          (∃v862. v = CodePtr v862 ∧ Rabort Rtype_error = err) ∨
          ∃v863 ptr'⁵'.
            v = RefPtr v863 ptr'⁵' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v867 v868.
               vs1 = v867::v868 ∧
               ((∃i'⁵'.
                   v867 = Number i'⁵' ∧
                   (v868 = [] ∧
                    (FLOOKUP s.refs ptr'⁵' = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v1.
                       FLOOKUP s.refs ptr'⁵' = SOME v1 ∧
                       ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                        (∃v13 ws.
                           v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &LENGTH ws)) ∧ Rabort Rtype_error = err) ∨
                        (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                        ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                    ∃v885 v886. v868 = v885::v886 ∧ Rabort Rtype_error = err)) ∨
                (∃v877. v867 = Word64 v877 ∧ Rabort Rtype_error = err) ∨
                (∃v878 v879. v867 = Block v878 v879 ∧ Rabort Rtype_error = err) ∨
                (∃v880. v867 = CodePtr v880 ∧ Rabort Rtype_error = err) ∨
                ∃v881 v882. v867 = RefPtr v881 v882 ∧ Rabort Rtype_error = err))) ∨
         v64 = UpdateByte ∧
         ((∃v898. v = Number v898 ∧ Rabort Rtype_error = err) ∨ (∃v899. v = Word64 v899 ∧ Rabort Rtype_error = err) ∨
          (∃v900 v901. v = Block v900 v901 ∧ Rabort Rtype_error = err) ∨
          (∃v902. v = CodePtr v902 ∧ Rabort Rtype_error = err) ∨
          ∃v903 ptr'⁶'.
            v = RefPtr v903 ptr'⁶' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v907 v908.
               vs1 = v907::v908 ∧
               (v908 = [] ∧ Rabort Rtype_error = err ∨
                ∃v911 v912.
                  v908 = v911::v912 ∧
                  ((∃b''.
                      v911 = Number b'' ∧
                      ((∃i'⁶'.
                          v907 = Number i'⁶' ∧
                          (v912 = [] ∧
                           (FLOOKUP s.refs ptr'⁶' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v1.
                              FLOOKUP s.refs ptr'⁶' = SOME v1 ∧
                              ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                               (∃f bs.
                                  v1 = ByteArray f bs ∧ (∀w. ¬(0 ≤ i'⁶') ∨ ¬(i'⁶' < &LENGTH bs) ∨ b'' ≠ &w2n w) ∧
                                  Rabort Rtype_error = err) ∨
                               (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                               ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                           ∃v943 v944. v912 = v943::v944 ∧ Rabort Rtype_error = err)) ∨
                       (∃v935. v907 = Word64 v935 ∧ Rabort Rtype_error = err) ∨
                       (∃v936 v937. v907 = Block v936 v937 ∧ Rabort Rtype_error = err) ∨
                       (∃v938. v907 = CodePtr v938 ∧ Rabort Rtype_error = err) ∨
                       ∃v939 v940. v907 = RefPtr v939 v940 ∧ Rabort Rtype_error = err)) ∨
                   (∃v921. v911 = Word64 v921 ∧ Rabort Rtype_error = err) ∨
                   (∃v922 v923. v911 = Block v922 v923 ∧ Rabort Rtype_error = err) ∨
                   (∃v924. v911 = CodePtr v924 ∧ Rabort Rtype_error = err) ∨
                   ∃v925 v926. v911 = RefPtr v925 v926 ∧ Rabort Rtype_error = err)))) ∨
         v64 = DerefBit ∧
         ((∃v956. v = Number v956 ∧ Rabort Rtype_error = err) ∨ (∃v957. v = Word64 v957 ∧ Rabort Rtype_error = err) ∨
          (∃v958 v959. v = Block v958 v959 ∧ Rabort Rtype_error = err) ∨
          (∃v960. v = CodePtr v960 ∧ Rabort Rtype_error = err) ∨
          ∃v961 ptr'⁷'.
            v = RefPtr v961 ptr'⁷' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v965 v966.
               vs1 = v965::v966 ∧
               ((∃i'⁷'.
                   v965 = Number i'⁷' ∧
                   (v966 = [] ∧
                    (FLOOKUP s.refs ptr'⁷' = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v1.
                       FLOOKUP s.refs ptr'⁷' = SOME v1 ∧
                       ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                        (∃v13 ws.
                           v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁷') ∨ ¬(i'⁷' < &(8 * LENGTH ws))) ∧ Rabort Rtype_error = err) ∨
                        (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                        ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                    ∃v983 v984. v966 = v983::v984 ∧ Rabort Rtype_error = err)) ∨
                (∃v975. v965 = Word64 v975 ∧ Rabort Rtype_error = err) ∨
                (∃v976 v977. v965 = Block v976 v977 ∧ Rabort Rtype_error = err) ∨
                (∃v978. v965 = CodePtr v978 ∧ Rabort Rtype_error = err) ∨
                ∃v979 v980. v965 = RefPtr v979 v980 ∧ Rabort Rtype_error = err))) ∨
         v64 = UpdateBit ∧
         ((∃v996. v = Number v996 ∧ Rabort Rtype_error = err) ∨ (∃v997. v = Word64 v997 ∧ Rabort Rtype_error = err) ∨
          (∃v998 v999. v = Block v998 v999 ∧ Rabort Rtype_error = err) ∨
          (∃v1000. v = CodePtr v1000 ∧ Rabort Rtype_error = err) ∨
          ∃v1001 ptr'⁸'.
            v = RefPtr v1001 ptr'⁸' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v1005 v1006.
               vs1 = v1005::v1006 ∧
               (v1006 = [] ∧ Rabort Rtype_error = err ∨
                ∃v'' v1010.
                  v1006 = v''::v1010 ∧
                  ((∃i'⁸'.
                      v1005 = Number i'⁸' ∧
                      (v1010 = [] ∧
                       (FLOOKUP s.refs ptr'⁸' = NONE ∧ Rabort Rtype_error = err ∨
                        ∃v2.
                          FLOOKUP s.refs ptr'⁸' = SOME v2 ∧
                          ((∃v13. v2 = ValueArray v13 ∧ Rabort Rtype_error = err) ∨
                           (∃f bs.
                              v2 = ByteArray f bs ∧
                              (¬(0 ≤ i'⁸') ∨ ¬(i'⁸' < &(8 * LENGTH bs)) ∨ v'' ≠ Boolv T ∧ v'' ≠ Boolv F) ∧
                              Rabort Rtype_error = err) ∨ (∃v16 v17. v2 = Thunk v16 v17 ∧ Rabort Rtype_error = err) ∨
                           ∃v18 v19 v20 v21 v22. v2 = MutBlock v18 v19 v20 v21 v22 ∧ Rabort Rtype_error = err)) ∨
                       ∃v1027 v1028. v1010 = v1027::v1028 ∧ Rabort Rtype_error = err)) ∨
                   (∃v1019. v1005 = Word64 v1019 ∧ Rabort Rtype_error = err) ∨
                   (∃v1020 v1021. v1005 = Block v1020 v1021 ∧ Rabort Rtype_error = err) ∨
                   (∃v1022. v1005 = CodePtr v1022 ∧ Rabort Rtype_error = err) ∨
                   ∃v1023 v1024. v1005 = RefPtr v1023 v1024 ∧ Rabort Rtype_error = err)))) ∨
         v64 = ConcatByteVec ∧
         (vs1 = [] ∧
          (some wss. ∃ps.
             v_to_list v = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) = NONE ∧
          Rabort Rtype_error = err ∨ ∃v1035 v1036. vs1 = v1035::v1036 ∧ Rabort Rtype_error = err) ∨
         (∃v570.
            v64 = CopyWord v570 ∧
            (v570 ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v1043 v1044.
                vs1 = v1043::v1044 ∧
                (v1044 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v1047 v1048.
                   v1044 = v1047::v1048 ∧
                   (v1048 = [] ∧
                    ((∃len''.
                        v1047 = Number len'' ∧
                        ((∃srcoff'.
                            v1043 = Number srcoff' ∧
                            ((∃v1088. v = Number v1088 ∧ Rabort Rtype_error = err) ∨
                             (∃v1089. v = Word64 v1089 ∧ Rabort Rtype_error = err) ∨
                             (∃tag'⁶' ws'.
                                v = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = NONE ∧
                                Rabort Rtype_error = err) ∨ (∃v1092. v = CodePtr v1092 ∧ Rabort Rtype_error = err) ∨
                             ∃v1093 src'.
                               v = RefPtr v1093 src' ∧
                               (FLOOKUP s.refs src' = NONE ∧ Rabort Rtype_error = err ∨
                                ∃v1.
                                  FLOOKUP s.refs src' = SOME v1 ∧
                                  ((∃ws.
                                      v1 = ValueArray ws ∧ copy_array (ws,srcoff') len'' NONE = NONE ∧
                                      Rabort Rtype_error = err) ∨
                                   (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                         (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                         (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                         (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                         ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                     (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                     (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                     (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                     ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                    ∃v1051 v1052.
                      v1048 = v1051::v1052 ∧
                      ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                       (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                       (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                       (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                       ∃v1107 dst.
                         v1051 = RefPtr v1107 dst ∧
                         (v1052 = [] ∧ Rabort Rtype_error = err ∨
                          ∃v1111 v1112.
                            v1052 = v1111::v1112 ∧
                            ((∃dstoff.
                                v1111 = Number dstoff ∧
                                ((∃len'.
                                    v1047 = Number len' ∧
                                    ((∃srcoff.
                                        v1043 = Number srcoff ∧
                                        (v1112 = [] ∧ Rabort Rtype_error = err ∨
                                         ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                     (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                     ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                 (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                 ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                             (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                             (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                             (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                             ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))) ∨
             ¬v570 ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v1043 v1044.
                vs1 = v1043::v1044 ∧
                (v1044 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v1047 v1048.
                   v1044 = v1047::v1048 ∧
                   (v1048 = [] ∧
                    ((∃len''.
                        v1047 = Number len'' ∧
                        ((∃srcoff'. v1043 = Number srcoff' ∧ Rabort Rtype_error = err) ∨
                         (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                         (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                         (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                         ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                     (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                     (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                     (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                     ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                    ∃v1051 v1052.
                      v1048 = v1051::v1052 ∧
                      ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                       (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                       (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                       (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                       ∃v1107 dst.
                         v1051 = RefPtr v1107 dst ∧
                         (v1052 = [] ∧ Rabort Rtype_error = err ∨
                          ∃v1111 v1112.
                            v1052 = v1111::v1112 ∧
                            ((∃dstoff.
                                v1111 = Number dstoff ∧
                                ((∃len'.
                                    v1047 = Number len' ∧
                                    ((∃srcoff.
                                        v1043 = Number srcoff ∧
                                        (v1112 = [] ∧
                                         ((∃v1166. v = Number v1166 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1167. v = Word64 v1167 ∧ Rabort Rtype_error = err) ∨
                                          (∃tag'⁵' ws.
                                             v = Block tag'⁵' ws ∧
                                             (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                              ∃v1.
                                                FLOOKUP s.refs dst = SOME v1 ∧
                                                ((∃ds.
                                                    v1 = ValueArray ds ∧
                                                    copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                    Rabort Rtype_error = err) ∨
                                                 (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                                 ∃v17 v18 v19 v20 v21.
                                                   v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                                          (∃v1170. v = CodePtr v1170 ∧ Rabort Rtype_error = err) ∨
                                          ∃v1171 src.
                                            v = RefPtr v1171 src ∧
                                            (FLOOKUP s.refs src = NONE ∧ Rabort Rtype_error = err ∨
                                             ∃v5.
                                               FLOOKUP s.refs src = SOME v5 ∧
                                               ((∃ws.
                                                   v5 = ValueArray ws ∧
                                                   (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                    ∃v27.
                                                      FLOOKUP s.refs dst = SOME v27 ∧
                                                      ((∃ds.
                                                          v27 = ValueArray ds ∧
                                                          copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                          Rabort Rtype_error = err) ∨
                                                       (∃v39 v40. v27 = ByteArray v39 v40 ∧ Rabort Rtype_error = err) ∨
                                                       (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                       ∃v43 v44 v45 v46 v47.
                                                         v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                (∃v17 v18. v5 = ByteArray v17 v18 ∧ Rabort Rtype_error = err) ∨
                                                (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                ∃v21 v22 v23 v24 v25.
                                                  v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err))) ∨
                                         ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                     (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                     ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                 (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                 ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                             (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                             (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                             (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                             ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))))) ∨
         (∃v571.
            v64 = CopyByte v571 ∧
            (v571 ∧
             ((∃v1184. v = Number v1184 ∧ Rabort Rtype_error = err) ∨
              (∃v1185. v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
              (∃v1186 v1187. v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
              (∃v1188. v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
              ∃v1189 src''.
                v = RefPtr v1189 src'' ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v1193 v1194.
                   vs1 = v1193::v1194 ∧
                   (v1194 = [] ∧ Rabort Rtype_error = err ∨
                    ∃v1197 v1198.
                      v1194 = v1197::v1198 ∧
                      (v1198 = [] ∧
                       ((∃len'⁴'.
                           v1197 = Number len'⁴' ∧
                           ((∃srcoff'³'.
                               v1193 = Number srcoff'³' ∧
                               (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                ∃v1.
                                  FLOOKUP s.refs src'' = SOME v1 ∧
                                  ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                   (∃v13 ws.
                                      v1 = ByteArray v13 ws ∧ copy_array (ws,srcoff'³') len'⁴' NONE = NONE ∧
                                      Rabort Rtype_error = err) ∨
                                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                            (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                            (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                            (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                            ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                        (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                        (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                        (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                        ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                       ∃v1201 v1202.
                         v1198 = v1201::v1202 ∧
                         ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                          (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                          (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                          (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                          ∃v1243 dst'.
                            v1201 = RefPtr v1243 dst' ∧
                            (v1202 = [] ∧ Rabort Rtype_error = err ∨
                             ∃v1247 v1248.
                               v1202 = v1247::v1248 ∧
                               ((∃dstoff'.
                                   v1247 = Number dstoff' ∧
                                   ((∃len'³'.
                                       v1197 = Number len'³' ∧
                                       ((∃srcoff''.
                                           v1193 = Number srcoff'' ∧
                                           (v1248 = [] ∧ Rabort Rtype_error = err ∨
                                            ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                        (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                        (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                        (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                        ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                    (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                    (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                    (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                    ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))) ∨
             ¬v571 ∧
             ((∃v1184. v = Number v1184 ∧ Rabort Rtype_error = err) ∨
              (∃v1185. v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
              (∃v1186 v1187. v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
              (∃v1188. v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
              ∃v1189 src''.
                v = RefPtr v1189 src'' ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v1193 v1194.
                   vs1 = v1193::v1194 ∧
                   (v1194 = [] ∧ Rabort Rtype_error = err ∨
                    ∃v1197 v1198.
                      v1194 = v1197::v1198 ∧
                      (v1198 = [] ∧
                       ((∃len'⁴'.
                           v1197 = Number len'⁴' ∧
                           ((∃srcoff'³'. v1193 = Number srcoff'³' ∧ Rabort Rtype_error = err) ∨
                            (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                            (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                            (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                            ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                        (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                        (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                        (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                        ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                       ∃v1201 v1202.
                         v1198 = v1201::v1202 ∧
                         ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                          (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                          (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                          (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                          ∃v1243 dst'.
                            v1201 = RefPtr v1243 dst' ∧
                            (v1202 = [] ∧ Rabort Rtype_error = err ∨
                             ∃v1247 v1248.
                               v1202 = v1247::v1248 ∧
                               ((∃dstoff'.
                                   v1247 = Number dstoff' ∧
                                   ((∃len'³'.
                                       v1197 = Number len'³' ∧
                                       ((∃srcoff''.
                                           v1193 = Number srcoff'' ∧
                                           (v1248 = [] ∧
                                            (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                             ∃v5.
                                               FLOOKUP s.refs src'' = SOME v5 ∧
                                               ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                                                (∃v17 ws.
                                                   v5 = ByteArray v17 ws ∧
                                                   (FLOOKUP s.refs dst' = NONE ∧ Rabort Rtype_error = err ∨
                                                    ∃v27.
                                                      FLOOKUP s.refs dst' = SOME v27 ∧
                                                      ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                                       (∃fl ds.
                                                          v27 = ByteArray fl ds ∧
                                                          copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = NONE ∧
                                                          Rabort Rtype_error = err) ∨
                                                       (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                       ∃v43 v44 v45 v46 v47.
                                                         v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                ∃v21 v22 v23 v24 v25.
                                                  v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                                            ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                        (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                        (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                        (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                        ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                    (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                    (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                    (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                    ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))))) ∨
         v64 = FromListByte ∧
         (vs1 = [] ∧ (some ns. v_to_list v = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = NONE ∧
          Rabort Rtype_error = err ∨ ∃v1301 v1302. vs1 = v1301::v1302 ∧ Rabort Rtype_error = err) ∨
         v64 = ToListByte ∧
         ((∃v1314. v = Number v1314 ∧ Rabort Rtype_error = err) ∨
          (∃v1315. v = Word64 v1315 ∧ Rabort Rtype_error = err) ∨
          (∃v1316 v1317. v = Block v1316 v1317 ∧ Rabort Rtype_error = err) ∨
          (∃v1318. v = CodePtr v1318 ∧ Rabort Rtype_error = err) ∨
          ∃v1319 ptr'⁹'.
            v = RefPtr v1319 ptr'⁹' ∧
            (vs1 = [] ∧
             (FLOOKUP s.refs ptr'⁹' = NONE ∧ Rabort Rtype_error = err ∨
              ∃v1.
                FLOOKUP s.refs ptr'⁹' = SOME v1 ∧
                ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                 ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
             ∃v1323 v1324. vs1 = v1323::v1324 ∧ Rabort Rtype_error = err)) ∨
         v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨ v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
         (∃b'³' cmp.
            v64 = StringCmp b'³' cmp ∧
            ((∃v1336. v = Number v1336 ∧ Rabort Rtype_error = err) ∨
             (∃v1337. v = Word64 v1337 ∧ Rabort Rtype_error = err) ∨
             (∃v1338 v1339. v = Block v1338 v1339 ∧ Rabort Rtype_error = err) ∨
             (∃v1340. v = CodePtr v1340 ∧ Rabort Rtype_error = err) ∨
             ∃v1341 s1.
               v = RefPtr v1341 s1 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v1345 v1346.
                  vs1 = v1345::v1346 ∧
                  ((∃v1354. v1345 = Number v1354 ∧ Rabort Rtype_error = err) ∨
                   (∃v1355. v1345 = Word64 v1355 ∧ Rabort Rtype_error = err) ∨
                   (∃v1356 v1357. v1345 = Block v1356 v1357 ∧ Rabort Rtype_error = err) ∨
                   (∃v1358. v1345 = CodePtr v1358 ∧ Rabort Rtype_error = err) ∨
                   ∃v1359 s2.
                     v1345 = RefPtr v1359 s2 ∧
                     (v1346 = [] ∧
                      (FLOOKUP s.refs s1 = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v5.
                         FLOOKUP s.refs s1 = SOME v5 ∧
                         ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                          (∃v17 ws1.
                             v5 = ByteArray v17 ws1 ∧
                             (FLOOKUP s.refs s2 = NONE ∧ Rabort Rtype_error = err ∨
                              ∃v27.
                                FLOOKUP s.refs s2 = SOME v27 ∧
                                ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                 (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                 ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                          (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                          ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                      ∃v1363 v1364. v1346 = v1363::v1364 ∧ Rabort Rtype_error = err))))) ∨
         v64 = XorByte ∧
         ((∃v1376. v = Number v1376 ∧ Rabort Rtype_error = err) ∨
          (∃v1377. v = Word64 v1377 ∧ Rabort Rtype_error = err) ∨
          (∃v1378 v1379. v = Block v1378 v1379 ∧ Rabort Rtype_error = err) ∨
          (∃v1380. v = CodePtr v1380 ∧ Rabort Rtype_error = err) ∨
          ∃v1381 dst''.
            v = RefPtr v1381 dst'' ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v1385 v1386.
               vs1 = v1385::v1386 ∧
               ((∃v1394. v1385 = Number v1394 ∧ Rabort Rtype_error = err) ∨
                (∃v1395. v1385 = Word64 v1395 ∧ Rabort Rtype_error = err) ∨
                (∃v1396 v1397. v1385 = Block v1396 v1397 ∧ Rabort Rtype_error = err) ∨
                (∃v1398. v1385 = CodePtr v1398 ∧ Rabort Rtype_error = err) ∨
                ∃v1399 src'³'.
                  v1385 = RefPtr v1399 src'³' ∧
                  (v1386 = [] ∧
                   (FLOOKUP s.refs src'³' = NONE ∧ Rabort Rtype_error = err ∨
                    ∃v5.
                      FLOOKUP s.refs src'³' = SOME v5 ∧
                      ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                       (∃v17 ws.
                          v5 = ByteArray v17 ws ∧
                          (FLOOKUP s.refs dst'' = NONE ∧ Rabort Rtype_error = err ∨
                           ∃v27.
                             FLOOKUP s.refs dst'' = SOME v27 ∧
                             ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                              (∃fl ds. v27 = ByteArray fl ds ∧ xor_bytes ws ds = NONE ∧ Rabort Rtype_error = err) ∨
                              (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                              ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                       (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                       ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                   ∃v1403 v1404. v1386 = v1403::v1404 ∧ Rabort Rtype_error = err)))) ∨
         v64 = BoundsCheckArray ∧
         ((∃v12. v = Number v12 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
          (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
          (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
          ∃v26 ptr.
            v = RefPtr v26 ptr ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v30 v31.
               vs1 = v30::v31 ∧
               ((∃i. v30 = Number i ∧
                     (v31 = [] ∧
                      (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr = SOME v1 ∧
                         ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
         v64 = BoundsCheckBit ∧
         ((∃v14. v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
          (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
          (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
          ∃v26 ptr.
            v = RefPtr v26 ptr ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v30 v31.
               vs1 = v30::v31 ∧
               ((∃i. v30 = Number i ∧
                     (v31 = [] ∧
                      (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
         (∃v574.
            v64 = BoundsCheckByte v574 ∧
            ((∃v14. v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
             (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
             (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
             ∃v26 ptr.
               v = RefPtr v26 ptr ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v30 v31.
                  vs1 = v30::v31 ∧
                  ((∃i. v30 = Number i ∧
                        (v31 = [] ∧
                         (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v1.
                            FLOOKUP s.refs ptr = SOME v1 ∧
                            ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                             (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                             ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                         ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                   (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                   (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                   (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                   ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err)))) ∨
         (∃v575 v576. v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨
         v64 = UpdateCons ∧ Rabort Rtype_error = err ∨ v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨
         v64 = ConfigGC ∧
         (vs1 = [] ∧ Rabort Rtype_error = err ∨
          ∃v1411 v1412.
            vs1 = v1411::v1412 ∧
            ((∃v1420.
                v1411 = Number v1420 ∧
                ((∃v1434 v1443 v1444. v = Number v1434 ∧ v1412 = v1443::v1444 ∧ Rabort Rtype_error = err) ∨
                 (∃v1435. v = Word64 v1435 ∧ Rabort Rtype_error = err) ∨
                 (∃v1436 v1437. v = Block v1436 v1437 ∧ Rabort Rtype_error = err) ∨
                 (∃v1438. v = CodePtr v1438 ∧ Rabort Rtype_error = err) ∨
                 ∃v1439 v1440. v = RefPtr v1439 v1440 ∧ Rabort Rtype_error = err)) ∨
             (∃v1421. v1411 = Word64 v1421 ∧ Rabort Rtype_error = err) ∨
             (∃v1422 v1423. v1411 = Block v1422 v1423 ∧ Rabort Rtype_error = err) ∨
             (∃v1424. v1411 = CodePtr v1424 ∧ Rabort Rtype_error = err) ∨
             ∃v1425 v1426. v1411 = RefPtr v1425 v1426 ∧ Rabort Rtype_error = err)))) ∨
     op = Install ∧ do_install (v::vs1) s = Rerr err ∨
     ∃v65.
       op = ThunkOp v65 ∧
       (case v65 of
          AllocThunk m =>
            if bad_thunk_update m v s.refs then
              case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
            else
              (case vs1 of
                 [] =>
                   Rval
                     (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                      s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m v⟩)
               | v26::v27 => Rerr (Rabort Rtype_error))
        | UpdateThunk m' =>
          list_CASE vs1 (Rerr (Rabort Rtype_error))
            (λv' v31.
               v_CASE v (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                 (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                 (λv44.
                    if v44 then
                      (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                    else if bad_thunk_update m' v' s.refs then
                      (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                    else
                      (λptr.
                         case v31 of
                           [] =>
                             (case FLOOKUP s.refs ptr of
                                NONE => Rerr (Rabort Rtype_error)
                              | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                              | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                              | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                              | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v'⟩)
                              | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                         | v48::v49 => Rerr (Rabort Rtype_error))))
        | ForceThunk => Rerr (Rabort Rtype_error)) = Rerr err) ∧
    (v ≠ Boolv T ∧ v ≠ Boolv F ∨
     (v ≠ Boolv F ∨ (∃n'⁶'. op = Label n'⁶' ∧ Rabort Rtype_error = err) ∨
      (∃n'⁷'.
         op = FFI n'⁷' ∧
         ((∃v81. Boolv F = Number v81 ∧ Rabort Rtype_error = err) ∨
          (∃v82. Boolv F = Word64 v82 ∧ Rabort Rtype_error = err) ∨
          (∃v83 v84. Boolv F = Block v83 v84 ∧ Rabort Rtype_error = err) ∨
          (∃v85. Boolv F = CodePtr v85 ∧ Rabort Rtype_error = err) ∨
          ∃v86 cptr.
            Boolv F = RefPtr v86 cptr ∧
            (vs1 = [] ∧ Rabort Rtype_error = err ∨
             ∃v90 v91.
               vs1 = v90::v91 ∧
               ((∃v99. v90 = Number v99 ∧ Rabort Rtype_error = err) ∨
                (∃v100. v90 = Word64 v100 ∧ Rabort Rtype_error = err) ∨
                (∃v101 v102. v90 = Block v101 v102 ∧ Rabort Rtype_error = err) ∨
                (∃v103. v90 = CodePtr v103 ∧ Rabort Rtype_error = err) ∨
                ∃v104 ptr'¹¹'.
                  v90 = RefPtr v104 ptr'¹¹' ∧
                  (v91 = [] ∧
                   (FLOOKUP s.refs cptr = NONE ∧ Rabort Rtype_error = err ∨
                    ∃v5.
                      FLOOKUP s.refs cptr = SOME v5 ∧
                      ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                       (∃v17 l.
                          v5 = ByteArray v17 l ∧
                          (¬v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                           ∃v27.
                             FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                             ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                              (∃v39 l'.
                                 v27 = ByteArray v39 l' ∧ (¬v39 ∨ Rabort Rtype_error = err) ∧
                                 (v39 ∨
                                  ∃outcome.
                                    call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_final outcome ∧
                                    Rabort (Rffi_error outcome) = err)) ∨
                              (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                              ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err)) ∧
                          (v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                           ∃v27.
                             FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                             ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                              (∃v39 ws. v27 = ByteArray v39 ws ∧ Rabort Rtype_error = err) ∨
                              (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                              ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                       (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                       ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                   ∃v108 v109. v91 = v108::v109 ∧ Rabort Rtype_error = err))))) ∨
      (∃v60.
         op = IntOp v60 ∧
         (vs1 = [] ∧ do_int_app v60 [Boolv F] = NONE ∧ Rabort Rtype_error = err ∨
          ∃v120 v121.
            vs1 = v120::v121 ∧
            (v121 = [] ∧ do_int_app v60 [Boolv F; v120] = NONE ∧ Rabort Rtype_error = err ∨
             ∃witness v127.
               v121 = witness::v127 ∧
               ((∃j. v120 = Number j ∧
                     ((∃i'¹⁰'.
                         Boolv F = Number i'¹⁰' ∧
                         ((∃v176.
                             v60 = Const v176 ∧ do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                             Rabort Rtype_error = err) ∨
                          v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err ∨
                          (∃v177.
                             v60 = IsSmallnum v177 ∧
                             do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                             Rabort Rtype_error = err) ∨
                          ∃smallop.
                            v60 = Smallnum smallop ∧
                            (v127 = [] ∧
                             (smallnum_witness_length s.refs witness = NONE ∧ Rabort Rtype_error = err ∨
                              ∃len.
                                smallnum_witness_length s.refs witness = SOME len ∧
                                bounded_smallnum_app (SOME len) smallop i'¹⁰' j = NONE ∧ Rabort Rtype_error = err) ∨
                             ∃v183 v184.
                               v127 = v183::v184 ∧
                               do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = NONE ∧
                               Rabort Rtype_error = err))) ∨
                      (∃v164.
                         Boolv F = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err) ∨
                      (∃v165 v166.
                         Boolv F = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err) ∨
                      (∃v167.
                         Boolv F = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err) ∨
                      ∃v168 v169.
                        Boolv F = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = NONE ∧
                        Rabort Rtype_error = err)) ∨
                (∃v143.
                   v120 = Word64 v143 ∧ do_int_app v60 (Boolv F::Word64 v143::witness::v127) = NONE ∧
                   Rabort Rtype_error = err) ∨
                (∃v144 v145.
                   v120 = Block v144 v145 ∧ do_int_app v60 (Boolv F::Block v144 v145::witness::v127) = NONE ∧
                   Rabort Rtype_error = err) ∨
                (∃v146.
                   v120 = CodePtr v146 ∧ do_int_app v60 (Boolv F::CodePtr v146::witness::v127) = NONE ∧
                   Rabort Rtype_error = err) ∨
                ∃v147 v148.
                  v120 = RefPtr v147 v148 ∧ do_int_app v60 (Boolv F::RefPtr v147 v148::witness::v127) = NONE ∧
                  Rabort Rtype_error = err)))) ∨
      (∃wordop. op = WordOp wordop ∧ do_word_app wordop (Boolv F::vs1) = NONE ∧ Rabort Rtype_error = err) ∨
      (∃v62.
         op = BlockOp v62 ∧
         ((∃n''.
             v62 = ElemAt n'' ∧
             (vs1 = [] ∧
              ((∃v224. Boolv F = Number v224 ∧ Rabort Rtype_error = err) ∨
               (∃v225. Boolv F = Word64 v225 ∧ Rabort Rtype_error = err) ∨
               (∃tag'³' xs'³'. Boolv F = Block tag'³' xs'³' ∧ ¬(n'' < LENGTH xs'³') ∧ Rabort Rtype_error = err) ∨
               (∃v228. Boolv F = CodePtr v228 ∧ Rabort Rtype_error = err) ∨
               ∃v229 ptr'.
                 Boolv F = RefPtr v229 ptr' ∧
                 (FLOOKUP s.refs ptr' = NONE ∧ Rabort Rtype_error = err ∨
                  ∃v1.
                    FLOOKUP s.refs ptr' = SOME v1 ∧
                    ((∃xs. v1 = ValueArray xs ∧ ¬(n'' < LENGTH xs) ∧ Rabort Rtype_error = err) ∨
                     (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                     (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                     ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
              ∃v215 v216. vs1 = v215::v216 ∧ Rabort Rtype_error = err)) ∨
          (∃n'⁵' l'.
             v62 = TagLenEq n'⁵' l' ∧
             ((∃v242. Boolv F = Number v242 ∧ Rabort Rtype_error = err) ∨
              (∃v243. Boolv F = Word64 v243 ∧ Rabort Rtype_error = err) ∨
              (∃tag'⁹' xs'⁷' v251 v252. Boolv F = Block tag'⁹' xs'⁷' ∧ vs1 = v251::v252 ∧ Rabort Rtype_error = err) ∨
              (∃v246. Boolv F = CodePtr v246 ∧ Rabort Rtype_error = err) ∨
              ∃v247 v248. Boolv F = RefPtr v247 v248 ∧ Rabort Rtype_error = err)) ∨
          (∃l. v62 = LenEq l ∧
               ((∃v264. Boolv F = Number v264 ∧ Rabort Rtype_error = err) ∨
                (∃v265. Boolv F = Word64 v265 ∧ Rabort Rtype_error = err) ∨
                (∃tag'⁸' xs'⁶' v273 v274. Boolv F = Block tag'⁸' xs'⁶' ∧ vs1 = v273::v274 ∧ Rabort Rtype_error = err) ∨
                (∃v268. Boolv F = CodePtr v268 ∧ Rabort Rtype_error = err) ∨
                ∃v269 v270. Boolv F = RefPtr v269 v270 ∧ Rabort Rtype_error = err)) ∨
          (∃n'⁴'.
             v62 = TagEq n'⁴' ∧
             ((∃v286. Boolv F = Number v286 ∧ Rabort Rtype_error = err) ∨
              (∃v287. Boolv F = Word64 v287 ∧ Rabort Rtype_error = err) ∨
              (∃tag'⁷' xs'⁵' v295 v296. Boolv F = Block tag'⁷' xs'⁵' ∧ vs1 = v295::v296 ∧ Rabort Rtype_error = err) ∨
              (∃v290. Boolv F = CodePtr v290 ∧ Rabort Rtype_error = err) ∨
              ∃v291 v292. Boolv F = RefPtr v291 v292 ∧ Rabort Rtype_error = err)) ∨
          v62 = LengthBlock ∧
          ((∃v308. Boolv F = Number v308 ∧ Rabort Rtype_error = err) ∨
           (∃v309. Boolv F = Word64 v309 ∧ Rabort Rtype_error = err) ∨
           (∃tag'⁴' xs'⁴' v317 v318. Boolv F = Block tag'⁴' xs'⁴' ∧ vs1 = v317::v318 ∧ Rabort Rtype_error = err) ∨
           (∃v312. Boolv F = CodePtr v312 ∧ Rabort Rtype_error = err) ∨
           ∃v313 v314. Boolv F = RefPtr v313 v314 ∧ Rabort Rtype_error = err) ∨
          (∃test.
             v62 = BoolTest test ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v2 l.
                vs1 = v2::l ∧
                ((v2 = Boolv T ∨ v2 = Boolv F) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                 ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
          (∃v337 v338. v62 = BoolNot ∧ vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨
          v62 = BoundsCheckBlock ∧
          ((∃v11. Boolv F = Number v11 ∧ Rabort Rtype_error = err) ∨
           (∃v12. Boolv F = Word64 v12 ∧ Rabort Rtype_error = err) ∨
           (∃tag ys.
              Boolv F = Block tag ys ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v20 v21.
                 vs1 = v20::v21 ∧
                 ((∃i v38 v39. v20 = Number i ∧ v21 = v38::v39 ∧ Rabort Rtype_error = err) ∨
                  (∃v30. v20 = Word64 v30 ∧ Rabort Rtype_error = err) ∨
                  (∃v31 v32. v20 = Block v31 v32 ∧ Rabort Rtype_error = err) ∨
                  (∃v33. v20 = CodePtr v33 ∧ Rabort Rtype_error = err) ∨
                  ∃v34 v35. v20 = RefPtr v34 v35 ∧ Rabort Rtype_error = err))) ∨
           (∃v15. Boolv F = CodePtr v15 ∧ Rabort Rtype_error = err) ∨
           ∃v16 v17. Boolv F = RefPtr v16 v17 ∧ Rabort Rtype_error = err) ∨
          (∃tag'.
             v62 = ConsExtend tag' ∧
             ((∃v359. Boolv F = Number v359 ∧ Rabort Rtype_error = err) ∨
              (∃v360. Boolv F = Word64 v360 ∧ Rabort Rtype_error = err) ∨
              (∃v361 xs'.
                 Boolv F = Block v361 xs' ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v370 v371.
                    vs1 = v370::v371 ∧
                    (v371 = [] ∧ Rabort Rtype_error = err ∨
                     ∃v376 v377.
                       v371 = v376::v377 ∧
                       (v377 = [] ∧ Rabort Rtype_error = err ∨
                        ∃v382 xs.
                          v377 = v382::xs ∧
                          ((∃tot.
                              v382 = Number tot ∧
                              ((∃len.
                                  v376 = Number len ∧
                                  ((∃lower.
                                      v370 = Number lower ∧
                                      (lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨
                                       tot ≠ &LENGTH xs + len) ∧ Rabort Rtype_error = err) ∨
                                   (∃v441. v370 = Word64 v441 ∧ Rabort Rtype_error = err) ∨
                                   (∃v442 v443. v370 = Block v442 v443 ∧ Rabort Rtype_error = err) ∨
                                   (∃v444. v370 = CodePtr v444 ∧ Rabort Rtype_error = err) ∨
                                   ∃v445 v446. v370 = RefPtr v445 v446 ∧ Rabort Rtype_error = err)) ∨
                               (∃v420. v376 = Word64 v420 ∧ Rabort Rtype_error = err) ∨
                               (∃v421 v422. v376 = Block v421 v422 ∧ Rabort Rtype_error = err) ∨
                               (∃v423. v376 = CodePtr v423 ∧ Rabort Rtype_error = err) ∨
                               ∃v424 v425. v376 = RefPtr v424 v425 ∧ Rabort Rtype_error = err)) ∨
                           (∃v399. v382 = Word64 v399 ∧ Rabort Rtype_error = err) ∨
                           (∃v400 v401. v382 = Block v400 v401 ∧ Rabort Rtype_error = err) ∨
                           (∃v402. v382 = CodePtr v402 ∧ Rabort Rtype_error = err) ∨
                           ∃v403 v404. v382 = RefPtr v403 v404 ∧ Rabort Rtype_error = err))))) ∨
              (∃v363. Boolv F = CodePtr v363 ∧ Rabort Rtype_error = err) ∨
              ∃v364 v365. Boolv F = RefPtr v364 v365 ∧ Rabort Rtype_error = err)) ∨
          (∃n'³'.
             v62 = FromList n'³' ∧
             (vs1 = [] ∧ v_to_list (Boolv F) = NONE ∧ Rabort Rtype_error = err ∨
              ∃v453 v454. vs1 = v453::v454 ∧ Rabort Rtype_error = err)) ∨
          v62 = ListAppend ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃x2 v462.
             vs1 = x2::v462 ∧
             (v462 = [] ∧
              (v_to_list (Boolv F) = NONE ∧ Rabort Rtype_error = err ∨
               ∃xs. v_to_list (Boolv F) = SOME xs ∧ v_to_list x2 = NONE ∧ Rabort Rtype_error = err) ∨
              ∃v465 v466. v462 = v465::v466 ∧ Rabort Rtype_error = err)) ∨
          (∃v206. v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨
          v62 = Equal ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃x2'' v474.
             vs1 = x2''::v474 ∧
             (v474 = [] ∧ do_cmp s.refs (Boolv F) x2'' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
              ∃v477 v478. v474 = v477::v478 ∧ Rabort Rtype_error = err)) ∨
          v62 = PolyCompare ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃x2' v486.
             vs1 = x2'::v486 ∧
             (v486 = [] ∧ do_cmp s.refs (Boolv F) x2' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
              ∃v489 v490. v486 = v489::v490 ∧ Rabort Rtype_error = err)) ∨
          v62 = PtrEqual ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃x2'³' v498.
             vs1 = x2'³'::v498 ∧
             (v498 = [] ∧ do_cmp s.refs (Boolv F) x2'³' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
              ∃v501 v502. v498 = v501::v502 ∧ Rabort Rtype_error = err)) ∨
          (∃v207.
             v62 = EqualConst v207 ∧
             (vs1 = [] ∧
              ((∃v6 v23. v207 = Con v6 v23 ∧ Rabort Rtype_error = err) ∨
               (∃i. v207 = Int i ∧
                    ((∃v8. Boolv F = Word64 v8 ∧ Rabort Rtype_error = err) ∨
                     (∃v9 v10. Boolv F = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                     (∃v11. Boolv F = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                     ∃v12 v13. Boolv F = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
               (∃i''.
                  v207 = Str i'' ∧
                  ((∃v8. Boolv F = Number v8 ∧ Rabort Rtype_error = err) ∨
                   (∃v9. Boolv F = Word64 v9 ∧ Rabort Rtype_error = err) ∨
                   (∃v10 v11. Boolv F = Block v10 v11 ∧ Rabort Rtype_error = err) ∨
                   (∃v14. Boolv F = CodePtr v14 ∧ Rabort Rtype_error = err) ∨
                   ∃v22 p.
                     Boolv F = RefPtr v22 p ∧
                     (FLOOKUP s.refs p = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v1.
                        FLOOKUP s.refs p = SOME v1 ∧
                        ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                         (∃l. v1 = ByteArray F l ∧ Rabort Rtype_error = err) ∨
                         (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                         ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
               ∃i'.
                 v207 = W64 i' ∧
                 ((∃v7. Boolv F = Number v7 ∧ Rabort Rtype_error = err) ∨
                  (∃v9 v10. Boolv F = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                  (∃v11. Boolv F = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                  ∃v12 v13. Boolv F = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
              ∃v509 v510. vs1 = v509::v510 ∧ Rabort Rtype_error = err)) ∨
          ∃parts. v62 = Build parts ∧ Rabort Rtype_error = err)) ∨
      (∃v63.
         op = GlobOp v63 ∧
         (vs1 = [] ∧
          ((∃v529.
              v63 = Global v529 ∧
              ((∃i. Boolv F = Number i ∧
                    (i < 0 ∧ Rabort Rtype_error = err ∨
                     ¬(i < 0) ∧
                     (get_global (Num i + num_added_globals) s.globals = NONE ∧ Rabort Rtype_error = err ∨
                      get_global (Num i + num_added_globals) s.globals = SOME NONE ∧ Rabort Rtype_error = err))) ∨
               (∃v539. Boolv F = Word64 v539 ∧ Rabort Rtype_error = err) ∨
               (∃v540 v541. Boolv F = Block v540 v541 ∧ Rabort Rtype_error = err) ∨
               (∃v542. Boolv F = CodePtr v542 ∧ Rabort Rtype_error = err) ∨
               ∃v543 v544. Boolv F = RefPtr v543 v544 ∧ Rabort Rtype_error = err)) ∨
           (∃n'. v63 = SetGlobal n' ∧ get_global n' s.globals = NONE ∧ Rabort Rtype_error = err) ∨
           v63 = AllocGlobal ∧
           ((∃i'. Boolv F = Number i' ∧ i' < 0 ∧ Rabort Rtype_error = err) ∨
            (∃v553. Boolv F = Word64 v553 ∧ Rabort Rtype_error = err) ∨
            (∃v554 v555. Boolv F = Block v554 v555 ∧ Rabort Rtype_error = err) ∨
            (∃v556. Boolv F = CodePtr v556 ∧ Rabort Rtype_error = err) ∨
            ∃v557 v558. Boolv F = RefPtr v557 v558 ∧ Rabort Rtype_error = err) ∨
           v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨ v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err) ∨
          ∃v525 v526. vs1 = v525::v526 ∧ Rabort Rtype_error = err)) ∨
      (∃v64.
         op = MemOp v64 ∧
         (v64 = Update ∧
          ((∃v588. Boolv F = Number v588 ∧ Rabort Rtype_error = err) ∨
           (∃v589. Boolv F = Word64 v589 ∧ Rabort Rtype_error = err) ∨
           (∃v590 v591. Boolv F = Block v590 v591 ∧ Rabort Rtype_error = err) ∨
           (∃v592. Boolv F = CodePtr v592 ∧ Rabort Rtype_error = err) ∨
           ∃v593 ptr'¹⁰'.
             Boolv F = RefPtr v593 ptr'¹⁰' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v597 v598.
                vs1 = v597::v598 ∧
                (v598 = [] ∧ Rabort Rtype_error = err ∨
                 ∃x v602.
                   v598 = x::v602 ∧
                   ((∃i'⁹'.
                       v597 = Number i'⁹' ∧
                       (v602 = [] ∧
                        (FLOOKUP s.refs ptr'¹⁰' = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v1.
                           FLOOKUP s.refs ptr'¹⁰' = SOME v1 ∧
                           ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'⁹') ∨ ¬(i'⁹' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                            (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                            (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃v619 v620. v602 = v619::v620 ∧ Rabort Rtype_error = err)) ∨
                    (∃v611. v597 = Word64 v611 ∧ Rabort Rtype_error = err) ∨
                    (∃v612 v613. v597 = Block v612 v613 ∧ Rabort Rtype_error = err) ∨
                    (∃v614. v597 = CodePtr v614 ∧ Rabort Rtype_error = err) ∨
                    ∃v615 v616. v597 = RefPtr v615 v616 ∧ Rabort Rtype_error = err)))) ∨
          v64 = El ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃v627 v628.
             vs1 = v627::v628 ∧
             ((∃i''.
                 v627 = Number i'' ∧
                 (v628 = [] ∧
                  ((∃v654. Boolv F = Number v654 ∧ Rabort Rtype_error = err) ∨
                   (∃v655. Boolv F = Word64 v655 ∧ Rabort Rtype_error = err) ∨
                   (∃tag'' xs''.
                      Boolv F = Block tag'' xs'' ∧ (¬(0 ≤ i'') ∨ ¬(Num i'' < LENGTH xs'')) ∧ Rabort Rtype_error = err) ∨
                   (∃v658. Boolv F = CodePtr v658 ∧ Rabort Rtype_error = err) ∨
                   ∃v659 ptr.
                     Boolv F = RefPtr v659 ptr ∧
                     (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v1.
                        FLOOKUP s.refs ptr = SOME v1 ∧
                        ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'') ∨ ¬(i'' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                         (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                         (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                         ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                  ∃v645 v646. v628 = v645::v646 ∧ Rabort Rtype_error = err)) ∨
              (∃v637. v627 = Word64 v637 ∧ Rabort Rtype_error = err) ∨
              (∃v638 v639. v627 = Block v638 v639 ∧ Rabort Rtype_error = err) ∨
              (∃v640. v627 = CodePtr v640 ∧ Rabort Rtype_error = err) ∨
              ∃v641 v642. v627 = RefPtr v641 v642 ∧ Rabort Rtype_error = err)) ∨
          v64 = Length ∧
          ((∃v672. Boolv F = Number v672 ∧ Rabort Rtype_error = err) ∨
           (∃v673. Boolv F = Word64 v673 ∧ Rabort Rtype_error = err) ∨
           (∃v674 v675. Boolv F = Block v674 v675 ∧ Rabort Rtype_error = err) ∨
           (∃v676. Boolv F = CodePtr v676 ∧ Rabort Rtype_error = err) ∨
           ∃v677 ptr''.
             Boolv F = RefPtr v677 ptr'' ∧
             (vs1 = [] ∧
              (FLOOKUP s.refs ptr'' = NONE ∧ Rabort Rtype_error = err ∨
               ∃v1.
                 FLOOKUP s.refs ptr'' = SOME v1 ∧
                 ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                  (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                  ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
              ∃v681 v682. vs1 = v681::v682 ∧ Rabort Rtype_error = err)) ∨
          v64 = LengthByte ∧
          ((∃v694. Boolv F = Number v694 ∧ Rabort Rtype_error = err) ∨
           (∃v695. Boolv F = Word64 v695 ∧ Rabort Rtype_error = err) ∨
           (∃v696 v697. Boolv F = Block v696 v697 ∧ Rabort Rtype_error = err) ∨
           (∃v698. Boolv F = CodePtr v698 ∧ Rabort Rtype_error = err) ∨
           ∃v699 ptr'³'.
             Boolv F = RefPtr v699 ptr'³' ∧
             (vs1 = [] ∧
              (FLOOKUP s.refs ptr'³' = NONE ∧ Rabort Rtype_error = err ∨
               ∃v1.
                 FLOOKUP s.refs ptr'³' = SOME v1 ∧
                 ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                  (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                  ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
              ∃v703 v704. vs1 = v703::v704 ∧ Rabort Rtype_error = err)) ∨
          (∃v568.
             v64 = RefByte v568 ∧
             (v568 ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v711 v712.
                 vs1 = v711::v712 ∧
                 ((∃b. v711 = Number b ∧
                       ((∃i'³'.
                           Boolv F = Number i'³' ∧
                           (v712 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err)) ∨
                        (∃v735. Boolv F = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                        (∃v736 v737. Boolv F = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                        (∃v738. Boolv F = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                        ∃v739 v740. Boolv F = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                  (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                  (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                  (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                  ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)) ∨
              ¬v568 ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v711 v712.
                 vs1 = v711::v712 ∧
                 ((∃b. v711 = Number b ∧
                       ((∃i'³'.
                           Boolv F = Number i'³' ∧
                           ((∃w. (0 ≤ i'³' ∧ b = &w2n w) ∧ ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err) ∨
                            (∀w. ¬(0 ≤ i'³') ∨ b ≠ &w2n w) ∧
                            (v712 = [] ∧ Rabort Rtype_error = err ∨
                             ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err))) ∨
                        (∃v735. Boolv F = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                        (∃v736 v737. Boolv F = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                        (∃v738. Boolv F = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                        ∃v739 v740. Boolv F = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                  (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                  (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                  (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                  ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)))) ∨
          v64 = RefArray ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃v' v752.
             vs1 = v'::v752 ∧
             ((∃i'⁴'.
                 Boolv F = Number i'⁴' ∧
                 (0 ≤ i'⁴' ∧ (∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err) ∨
                  ¬(0 ≤ i'⁴') ∧
                  (v752 = [] ∧ Rabort Rtype_error = err ∨ ∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err))) ∨
              (∃v761. Boolv F = Word64 v761 ∧ Rabort Rtype_error = err) ∨
              (∃v762 v763. Boolv F = Block v762 v763 ∧ Rabort Rtype_error = err) ∨
              (∃v764. Boolv F = CodePtr v764 ∧ Rabort Rtype_error = err) ∨
              ∃v765 v766. Boolv F = RefPtr v765 v766 ∧ Rabort Rtype_error = err)) ∨
          (∃neq.
             v64 = ScanByte neq ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v777 v778.
                vs1 = v777::v778 ∧
                (v778 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v781 v782.
                   v778 = v781::v782 ∧
                   (v782 = [] ∧ Rabort Rtype_error = err ∨
                    ∃v785 v786.
                      v782 = v785::v786 ∧
                      ((∃v794. v785 = Number v794 ∧ Rabort Rtype_error = err) ∨
                       (∃v795. v785 = Word64 v795 ∧ Rabort Rtype_error = err) ∨
                       (∃v796 v797. v785 = Block v796 v797 ∧ Rabort Rtype_error = err) ∨
                       (∃v798. v785 = CodePtr v798 ∧ Rabort Rtype_error = err) ∨
                       ∃v799 ptr'⁴'.
                         v785 = RefPtr v799 ptr'⁴' ∧
                         ((∃b'.
                             v781 = Number b' ∧
                             ((∃end.
                                 v777 = Number end ∧
                                 ((∃start.
                                     Boolv F = Number start ∧
                                     (v786 = [] ∧
                                      (FLOOKUP s.refs ptr'⁴' = NONE ∧ Rabort Rtype_error = err ∨
                                       ∃v1.
                                         FLOOKUP s.refs ptr'⁴' = SOME v1 ∧
                                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                          (∃v13 ws.
                                             v1 = ByteArray v13 ws ∧
                                             (¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws) ∨
                                              ¬(0 ≤ b') ∨ ¬(b' < 256)) ∧ Rabort Rtype_error = err) ∨
                                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                          ∃v17 v18 v19 v20 v21.
                                            v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                                      ∃v845 v846. v786 = v845::v846 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v837. Boolv F = Word64 v837 ∧ Rabort Rtype_error = err) ∨
                                  (∃v838 v839. Boolv F = Block v838 v839 ∧ Rabort Rtype_error = err) ∨
                                  (∃v840. Boolv F = CodePtr v840 ∧ Rabort Rtype_error = err) ∨
                                  ∃v841 v842. Boolv F = RefPtr v841 v842 ∧ Rabort Rtype_error = err)) ∨
                              (∃v823. v777 = Word64 v823 ∧ Rabort Rtype_error = err) ∨
                              (∃v824 v825. v777 = Block v824 v825 ∧ Rabort Rtype_error = err) ∨
                              (∃v826. v777 = CodePtr v826 ∧ Rabort Rtype_error = err) ∨
                              ∃v827 v828. v777 = RefPtr v827 v828 ∧ Rabort Rtype_error = err)) ∨
                          (∃v809. v781 = Word64 v809 ∧ Rabort Rtype_error = err) ∨
                          (∃v810 v811. v781 = Block v810 v811 ∧ Rabort Rtype_error = err) ∨
                          (∃v812. v781 = CodePtr v812 ∧ Rabort Rtype_error = err) ∨
                          ∃v813 v814. v781 = RefPtr v813 v814 ∧ Rabort Rtype_error = err)))))) ∨
          v64 = DerefByte ∧
          ((∃v858. Boolv F = Number v858 ∧ Rabort Rtype_error = err) ∨
           (∃v859. Boolv F = Word64 v859 ∧ Rabort Rtype_error = err) ∨
           (∃v860 v861. Boolv F = Block v860 v861 ∧ Rabort Rtype_error = err) ∨
           (∃v862. Boolv F = CodePtr v862 ∧ Rabort Rtype_error = err) ∨
           ∃v863 ptr'⁵'.
             Boolv F = RefPtr v863 ptr'⁵' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v867 v868.
                vs1 = v867::v868 ∧
                ((∃i'⁵'.
                    v867 = Number i'⁵' ∧
                    (v868 = [] ∧
                     (FLOOKUP s.refs ptr'⁵' = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v1.
                        FLOOKUP s.refs ptr'⁵' = SOME v1 ∧
                        ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                         (∃v13 ws.
                            v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &LENGTH ws)) ∧ Rabort Rtype_error = err) ∨
                         (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                         ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                     ∃v885 v886. v868 = v885::v886 ∧ Rabort Rtype_error = err)) ∨
                 (∃v877. v867 = Word64 v877 ∧ Rabort Rtype_error = err) ∨
                 (∃v878 v879. v867 = Block v878 v879 ∧ Rabort Rtype_error = err) ∨
                 (∃v880. v867 = CodePtr v880 ∧ Rabort Rtype_error = err) ∨
                 ∃v881 v882. v867 = RefPtr v881 v882 ∧ Rabort Rtype_error = err))) ∨
          v64 = UpdateByte ∧
          ((∃v898. Boolv F = Number v898 ∧ Rabort Rtype_error = err) ∨
           (∃v899. Boolv F = Word64 v899 ∧ Rabort Rtype_error = err) ∨
           (∃v900 v901. Boolv F = Block v900 v901 ∧ Rabort Rtype_error = err) ∨
           (∃v902. Boolv F = CodePtr v902 ∧ Rabort Rtype_error = err) ∨
           ∃v903 ptr'⁶'.
             Boolv F = RefPtr v903 ptr'⁶' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v907 v908.
                vs1 = v907::v908 ∧
                (v908 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v911 v912.
                   v908 = v911::v912 ∧
                   ((∃b''.
                       v911 = Number b'' ∧
                       ((∃i'⁶'.
                           v907 = Number i'⁶' ∧
                           (v912 = [] ∧
                            (FLOOKUP s.refs ptr'⁶' = NONE ∧ Rabort Rtype_error = err ∨
                             ∃v1.
                               FLOOKUP s.refs ptr'⁶' = SOME v1 ∧
                               ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                (∃f bs.
                                   v1 = ByteArray f bs ∧ (∀w. ¬(0 ≤ i'⁶') ∨ ¬(i'⁶' < &LENGTH bs) ∨ b'' ≠ &w2n w) ∧
                                   Rabort Rtype_error = err) ∨
                                (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                            ∃v943 v944. v912 = v943::v944 ∧ Rabort Rtype_error = err)) ∨
                        (∃v935. v907 = Word64 v935 ∧ Rabort Rtype_error = err) ∨
                        (∃v936 v937. v907 = Block v936 v937 ∧ Rabort Rtype_error = err) ∨
                        (∃v938. v907 = CodePtr v938 ∧ Rabort Rtype_error = err) ∨
                        ∃v939 v940. v907 = RefPtr v939 v940 ∧ Rabort Rtype_error = err)) ∨
                    (∃v921. v911 = Word64 v921 ∧ Rabort Rtype_error = err) ∨
                    (∃v922 v923. v911 = Block v922 v923 ∧ Rabort Rtype_error = err) ∨
                    (∃v924. v911 = CodePtr v924 ∧ Rabort Rtype_error = err) ∨
                    ∃v925 v926. v911 = RefPtr v925 v926 ∧ Rabort Rtype_error = err)))) ∨
          v64 = DerefBit ∧
          ((∃v956. Boolv F = Number v956 ∧ Rabort Rtype_error = err) ∨
           (∃v957. Boolv F = Word64 v957 ∧ Rabort Rtype_error = err) ∨
           (∃v958 v959. Boolv F = Block v958 v959 ∧ Rabort Rtype_error = err) ∨
           (∃v960. Boolv F = CodePtr v960 ∧ Rabort Rtype_error = err) ∨
           ∃v961 ptr'⁷'.
             Boolv F = RefPtr v961 ptr'⁷' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v965 v966.
                vs1 = v965::v966 ∧
                ((∃i'⁷'.
                    v965 = Number i'⁷' ∧
                    (v966 = [] ∧
                     (FLOOKUP s.refs ptr'⁷' = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v1.
                        FLOOKUP s.refs ptr'⁷' = SOME v1 ∧
                        ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                         (∃v13 ws.
                            v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁷') ∨ ¬(i'⁷' < &(8 * LENGTH ws))) ∧
                            Rabort Rtype_error = err) ∨ (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                         ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                     ∃v983 v984. v966 = v983::v984 ∧ Rabort Rtype_error = err)) ∨
                 (∃v975. v965 = Word64 v975 ∧ Rabort Rtype_error = err) ∨
                 (∃v976 v977. v965 = Block v976 v977 ∧ Rabort Rtype_error = err) ∨
                 (∃v978. v965 = CodePtr v978 ∧ Rabort Rtype_error = err) ∨
                 ∃v979 v980. v965 = RefPtr v979 v980 ∧ Rabort Rtype_error = err))) ∨
          v64 = UpdateBit ∧
          ((∃v996. Boolv F = Number v996 ∧ Rabort Rtype_error = err) ∨
           (∃v997. Boolv F = Word64 v997 ∧ Rabort Rtype_error = err) ∨
           (∃v998 v999. Boolv F = Block v998 v999 ∧ Rabort Rtype_error = err) ∨
           (∃v1000. Boolv F = CodePtr v1000 ∧ Rabort Rtype_error = err) ∨
           ∃v1001 ptr'⁸'.
             Boolv F = RefPtr v1001 ptr'⁸' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v1005 v1006.
                vs1 = v1005::v1006 ∧
                (v1006 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v'' v1010.
                   v1006 = v''::v1010 ∧
                   ((∃i'⁸'.
                       v1005 = Number i'⁸' ∧
                       (v1010 = [] ∧
                        (FLOOKUP s.refs ptr'⁸' = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v2.
                           FLOOKUP s.refs ptr'⁸' = SOME v2 ∧
                           ((∃v13. v2 = ValueArray v13 ∧ Rabort Rtype_error = err) ∨
                            (∃f bs.
                               v2 = ByteArray f bs ∧
                               (¬(0 ≤ i'⁸') ∨ ¬(i'⁸' < &(8 * LENGTH bs)) ∨ v'' ≠ Boolv T ∧ v'' ≠ Boolv F) ∧
                               Rabort Rtype_error = err) ∨ (∃v16 v17. v2 = Thunk v16 v17 ∧ Rabort Rtype_error = err) ∨
                            ∃v18 v19 v20 v21 v22. v2 = MutBlock v18 v19 v20 v21 v22 ∧ Rabort Rtype_error = err)) ∨
                        ∃v1027 v1028. v1010 = v1027::v1028 ∧ Rabort Rtype_error = err)) ∨
                    (∃v1019. v1005 = Word64 v1019 ∧ Rabort Rtype_error = err) ∨
                    (∃v1020 v1021. v1005 = Block v1020 v1021 ∧ Rabort Rtype_error = err) ∨
                    (∃v1022. v1005 = CodePtr v1022 ∧ Rabort Rtype_error = err) ∨
                    ∃v1023 v1024. v1005 = RefPtr v1023 v1024 ∧ Rabort Rtype_error = err)))) ∨
          v64 = ConcatByteVec ∧
          (vs1 = [] ∧
           (some wss. ∃ps.
              v_to_list (Boolv F) = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
           NONE ∧ Rabort Rtype_error = err ∨ ∃v1035 v1036. vs1 = v1035::v1036 ∧ Rabort Rtype_error = err) ∨
          (∃v570.
             v64 = CopyWord v570 ∧
             (v570 ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1043 v1044.
                 vs1 = v1043::v1044 ∧
                 (v1044 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1047 v1048.
                    v1044 = v1047::v1048 ∧
                    (v1048 = [] ∧
                     ((∃len''.
                         v1047 = Number len'' ∧
                         ((∃srcoff'.
                             v1043 = Number srcoff' ∧
                             ((∃v1088. Boolv F = Number v1088 ∧ Rabort Rtype_error = err) ∨
                              (∃v1089. Boolv F = Word64 v1089 ∧ Rabort Rtype_error = err) ∨
                              (∃tag'⁶' ws'.
                                 Boolv F = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = NONE ∧
                                 Rabort Rtype_error = err) ∨
                              (∃v1092. Boolv F = CodePtr v1092 ∧ Rabort Rtype_error = err) ∨
                              ∃v1093 src'.
                                Boolv F = RefPtr v1093 src' ∧
                                (FLOOKUP s.refs src' = NONE ∧ Rabort Rtype_error = err ∨
                                 ∃v1.
                                   FLOOKUP s.refs src' = SOME v1 ∧
                                   ((∃ws.
                                       v1 = ValueArray ws ∧ copy_array (ws,srcoff') len'' NONE = NONE ∧
                                       Rabort Rtype_error = err) ∨
                                    (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                    (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                    ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                          (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                          (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                          (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                          ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                      (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                      (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                      (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                      ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                     ∃v1051 v1052.
                       v1048 = v1051::v1052 ∧
                       ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                        (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                        (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                        (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                        ∃v1107 dst.
                          v1051 = RefPtr v1107 dst ∧
                          (v1052 = [] ∧ Rabort Rtype_error = err ∨
                           ∃v1111 v1112.
                             v1052 = v1111::v1112 ∧
                             ((∃dstoff.
                                 v1111 = Number dstoff ∧
                                 ((∃len'.
                                     v1047 = Number len' ∧
                                     ((∃srcoff.
                                         v1043 = Number srcoff ∧
                                         (v1112 = [] ∧ Rabort Rtype_error = err ∨
                                          ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                              (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                              (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                              (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                              ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))) ∨
              ¬v570 ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1043 v1044.
                 vs1 = v1043::v1044 ∧
                 (v1044 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1047 v1048.
                    v1044 = v1047::v1048 ∧
                    (v1048 = [] ∧
                     ((∃len''.
                         v1047 = Number len'' ∧
                         ((∃srcoff'. v1043 = Number srcoff' ∧ Rabort Rtype_error = err) ∨
                          (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                          (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                          (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                          ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                      (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                      (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                      (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                      ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                     ∃v1051 v1052.
                       v1048 = v1051::v1052 ∧
                       ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                        (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                        (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                        (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                        ∃v1107 dst.
                          v1051 = RefPtr v1107 dst ∧
                          (v1052 = [] ∧ Rabort Rtype_error = err ∨
                           ∃v1111 v1112.
                             v1052 = v1111::v1112 ∧
                             ((∃dstoff.
                                 v1111 = Number dstoff ∧
                                 ((∃len'.
                                     v1047 = Number len' ∧
                                     ((∃srcoff.
                                         v1043 = Number srcoff ∧
                                         (v1112 = [] ∧
                                          ((∃v1166. Boolv F = Number v1166 ∧ Rabort Rtype_error = err) ∨
                                           (∃v1167. Boolv F = Word64 v1167 ∧ Rabort Rtype_error = err) ∨
                                           (∃tag'⁵' ws.
                                              Boolv F = Block tag'⁵' ws ∧
                                              (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                               ∃v1.
                                                 FLOOKUP s.refs dst = SOME v1 ∧
                                                 ((∃ds.
                                                     v1 = ValueArray ds ∧
                                                     copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                     Rabort Rtype_error = err) ∨
                                                  (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                                  (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                                  ∃v17 v18 v19 v20 v21.
                                                    v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                                           (∃v1170. Boolv F = CodePtr v1170 ∧ Rabort Rtype_error = err) ∨
                                           ∃v1171 src.
                                             Boolv F = RefPtr v1171 src ∧
                                             (FLOOKUP s.refs src = NONE ∧ Rabort Rtype_error = err ∨
                                              ∃v5.
                                                FLOOKUP s.refs src = SOME v5 ∧
                                                ((∃ws.
                                                    v5 = ValueArray ws ∧
                                                    (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                     ∃v27.
                                                       FLOOKUP s.refs dst = SOME v27 ∧
                                                       ((∃ds.
                                                           v27 = ValueArray ds ∧
                                                           copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                           Rabort Rtype_error = err) ∨
                                                        (∃v39 v40. v27 = ByteArray v39 v40 ∧ Rabort Rtype_error = err) ∨
                                                        (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                        ∃v43 v44 v45 v46 v47.
                                                          v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                 (∃v17 v18. v5 = ByteArray v17 v18 ∧ Rabort Rtype_error = err) ∨
                                                 (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                 ∃v21 v22 v23 v24 v25.
                                                   v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err))) ∨
                                          ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                              (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                              (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                              (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                              ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))))) ∨
          (∃v571.
             v64 = CopyByte v571 ∧
             (v571 ∧
              ((∃v1184. Boolv F = Number v1184 ∧ Rabort Rtype_error = err) ∨
               (∃v1185. Boolv F = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
               (∃v1186 v1187. Boolv F = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
               (∃v1188. Boolv F = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
               ∃v1189 src''.
                 Boolv F = RefPtr v1189 src'' ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1193 v1194.
                    vs1 = v1193::v1194 ∧
                    (v1194 = [] ∧ Rabort Rtype_error = err ∨
                     ∃v1197 v1198.
                       v1194 = v1197::v1198 ∧
                       (v1198 = [] ∧
                        ((∃len'⁴'.
                            v1197 = Number len'⁴' ∧
                            ((∃srcoff'³'.
                                v1193 = Number srcoff'³' ∧
                                (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                 ∃v1.
                                   FLOOKUP s.refs src'' = SOME v1 ∧
                                   ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                    (∃v13 ws.
                                       v1 = ByteArray v13 ws ∧ copy_array (ws,srcoff'³') len'⁴' NONE = NONE ∧
                                       Rabort Rtype_error = err) ∨
                                    (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                    ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                             (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                             (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                             (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                             ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                         (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                         (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                         (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                         ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                        ∃v1201 v1202.
                          v1198 = v1201::v1202 ∧
                          ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                           (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                           (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                           (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                           ∃v1243 dst'.
                             v1201 = RefPtr v1243 dst' ∧
                             (v1202 = [] ∧ Rabort Rtype_error = err ∨
                              ∃v1247 v1248.
                                v1202 = v1247::v1248 ∧
                                ((∃dstoff'.
                                    v1247 = Number dstoff' ∧
                                    ((∃len'³'.
                                        v1197 = Number len'³' ∧
                                        ((∃srcoff''.
                                            v1193 = Number srcoff'' ∧
                                            (v1248 = [] ∧ Rabort Rtype_error = err ∨
                                             ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                         (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                         (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                         (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                         ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                     (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                     ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                 (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                 ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))) ∨
              ¬v571 ∧
              ((∃v1184. Boolv F = Number v1184 ∧ Rabort Rtype_error = err) ∨
               (∃v1185. Boolv F = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
               (∃v1186 v1187. Boolv F = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
               (∃v1188. Boolv F = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
               ∃v1189 src''.
                 Boolv F = RefPtr v1189 src'' ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1193 v1194.
                    vs1 = v1193::v1194 ∧
                    (v1194 = [] ∧ Rabort Rtype_error = err ∨
                     ∃v1197 v1198.
                       v1194 = v1197::v1198 ∧
                       (v1198 = [] ∧
                        ((∃len'⁴'.
                            v1197 = Number len'⁴' ∧
                            ((∃srcoff'³'. v1193 = Number srcoff'³' ∧ Rabort Rtype_error = err) ∨
                             (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                             (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                             (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                             ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                         (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                         (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                         (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                         ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                        ∃v1201 v1202.
                          v1198 = v1201::v1202 ∧
                          ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                           (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                           (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                           (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                           ∃v1243 dst'.
                             v1201 = RefPtr v1243 dst' ∧
                             (v1202 = [] ∧ Rabort Rtype_error = err ∨
                              ∃v1247 v1248.
                                v1202 = v1247::v1248 ∧
                                ((∃dstoff'.
                                    v1247 = Number dstoff' ∧
                                    ((∃len'³'.
                                        v1197 = Number len'³' ∧
                                        ((∃srcoff''.
                                            v1193 = Number srcoff'' ∧
                                            (v1248 = [] ∧
                                             (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                              ∃v5.
                                                FLOOKUP s.refs src'' = SOME v5 ∧
                                                ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                                                 (∃v17 ws.
                                                    v5 = ByteArray v17 ws ∧
                                                    (FLOOKUP s.refs dst' = NONE ∧ Rabort Rtype_error = err ∨
                                                     ∃v27.
                                                       FLOOKUP s.refs dst' = SOME v27 ∧
                                                       ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                                        (∃fl ds.
                                                           v27 = ByteArray fl ds ∧
                                                           copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = NONE ∧
                                                           Rabort Rtype_error = err) ∨
                                                        (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                        ∃v43 v44 v45 v46 v47.
                                                          v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                 (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                 ∃v21 v22 v23 v24 v25.
                                                   v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                                             ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                         (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                         (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                         (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                         ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                     (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                     (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                     ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                 (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                 (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                 ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))))) ∨
          v64 = FromListByte ∧
          (vs1 = [] ∧ (some ns. v_to_list (Boolv F) = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = NONE ∧
           Rabort Rtype_error = err ∨ ∃v1301 v1302. vs1 = v1301::v1302 ∧ Rabort Rtype_error = err) ∨
          v64 = ToListByte ∧
          ((∃v1314. Boolv F = Number v1314 ∧ Rabort Rtype_error = err) ∨
           (∃v1315. Boolv F = Word64 v1315 ∧ Rabort Rtype_error = err) ∨
           (∃v1316 v1317. Boolv F = Block v1316 v1317 ∧ Rabort Rtype_error = err) ∨
           (∃v1318. Boolv F = CodePtr v1318 ∧ Rabort Rtype_error = err) ∨
           ∃v1319 ptr'⁹'.
             Boolv F = RefPtr v1319 ptr'⁹' ∧
             (vs1 = [] ∧
              (FLOOKUP s.refs ptr'⁹' = NONE ∧ Rabort Rtype_error = err ∨
               ∃v1.
                 FLOOKUP s.refs ptr'⁹' = SOME v1 ∧
                 ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                  (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                  ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
              ∃v1323 v1324. vs1 = v1323::v1324 ∧ Rabort Rtype_error = err)) ∨
          v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨ v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
          (∃b'³' cmp.
             v64 = StringCmp b'³' cmp ∧
             ((∃v1336. Boolv F = Number v1336 ∧ Rabort Rtype_error = err) ∨
              (∃v1337. Boolv F = Word64 v1337 ∧ Rabort Rtype_error = err) ∨
              (∃v1338 v1339. Boolv F = Block v1338 v1339 ∧ Rabort Rtype_error = err) ∨
              (∃v1340. Boolv F = CodePtr v1340 ∧ Rabort Rtype_error = err) ∨
              ∃v1341 s1.
                Boolv F = RefPtr v1341 s1 ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v1345 v1346.
                   vs1 = v1345::v1346 ∧
                   ((∃v1354. v1345 = Number v1354 ∧ Rabort Rtype_error = err) ∨
                    (∃v1355. v1345 = Word64 v1355 ∧ Rabort Rtype_error = err) ∨
                    (∃v1356 v1357. v1345 = Block v1356 v1357 ∧ Rabort Rtype_error = err) ∨
                    (∃v1358. v1345 = CodePtr v1358 ∧ Rabort Rtype_error = err) ∨
                    ∃v1359 s2.
                      v1345 = RefPtr v1359 s2 ∧
                      (v1346 = [] ∧
                       (FLOOKUP s.refs s1 = NONE ∧ Rabort Rtype_error = err ∨
                        ∃v5.
                          FLOOKUP s.refs s1 = SOME v5 ∧
                          ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                           (∃v17 ws1.
                              v5 = ByteArray v17 ws1 ∧
                              (FLOOKUP s.refs s2 = NONE ∧ Rabort Rtype_error = err ∨
                               ∃v27.
                                 FLOOKUP s.refs s2 = SOME v27 ∧
                                 ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                  (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                  ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                           (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                           ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                       ∃v1363 v1364. v1346 = v1363::v1364 ∧ Rabort Rtype_error = err))))) ∨
          v64 = XorByte ∧
          ((∃v1376. Boolv F = Number v1376 ∧ Rabort Rtype_error = err) ∨
           (∃v1377. Boolv F = Word64 v1377 ∧ Rabort Rtype_error = err) ∨
           (∃v1378 v1379. Boolv F = Block v1378 v1379 ∧ Rabort Rtype_error = err) ∨
           (∃v1380. Boolv F = CodePtr v1380 ∧ Rabort Rtype_error = err) ∨
           ∃v1381 dst''.
             Boolv F = RefPtr v1381 dst'' ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v1385 v1386.
                vs1 = v1385::v1386 ∧
                ((∃v1394. v1385 = Number v1394 ∧ Rabort Rtype_error = err) ∨
                 (∃v1395. v1385 = Word64 v1395 ∧ Rabort Rtype_error = err) ∨
                 (∃v1396 v1397. v1385 = Block v1396 v1397 ∧ Rabort Rtype_error = err) ∨
                 (∃v1398. v1385 = CodePtr v1398 ∧ Rabort Rtype_error = err) ∨
                 ∃v1399 src'³'.
                   v1385 = RefPtr v1399 src'³' ∧
                   (v1386 = [] ∧
                    (FLOOKUP s.refs src'³' = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v5.
                       FLOOKUP s.refs src'³' = SOME v5 ∧
                       ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                        (∃v17 ws.
                           v5 = ByteArray v17 ws ∧
                           (FLOOKUP s.refs dst'' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v27.
                              FLOOKUP s.refs dst'' = SOME v27 ∧
                              ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃fl ds. v27 = ByteArray fl ds ∧ xor_bytes ws ds = NONE ∧ Rabort Rtype_error = err) ∨
                               (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                        (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                        ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                    ∃v1403 v1404. v1386 = v1403::v1404 ∧ Rabort Rtype_error = err)))) ∨
          v64 = BoundsCheckArray ∧
          ((∃v12. Boolv F = Number v12 ∧ Rabort Rtype_error = err) ∨
           (∃v22. Boolv F = Word64 v22 ∧ Rabort Rtype_error = err) ∨
           (∃v23 v24. Boolv F = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
           (∃v25. Boolv F = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
           ∃v26 ptr.
             Boolv F = RefPtr v26 ptr ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v30 v31.
                vs1 = v30::v31 ∧
                ((∃i. v30 = Number i ∧
                      (v31 = [] ∧
                       (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                        ∃v1.
                          FLOOKUP s.refs ptr = SOME v1 ∧
                          ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                           (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                           ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                       ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                 (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                 (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                 (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                 ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
          v64 = BoundsCheckBit ∧
          ((∃v14. Boolv F = Number v14 ∧ Rabort Rtype_error = err) ∨
           (∃v22. Boolv F = Word64 v22 ∧ Rabort Rtype_error = err) ∨
           (∃v23 v24. Boolv F = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
           (∃v25. Boolv F = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
           ∃v26 ptr.
             Boolv F = RefPtr v26 ptr ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v30 v31.
                vs1 = v30::v31 ∧
                ((∃i. v30 = Number i ∧
                      (v31 = [] ∧
                       (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                        ∃v1.
                          FLOOKUP s.refs ptr = SOME v1 ∧
                          ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                           (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                           ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                       ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                 (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                 (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                 (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                 ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
          (∃v574.
             v64 = BoundsCheckByte v574 ∧
             ((∃v14. Boolv F = Number v14 ∧ Rabort Rtype_error = err) ∨
              (∃v22. Boolv F = Word64 v22 ∧ Rabort Rtype_error = err) ∨
              (∃v23 v24. Boolv F = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
              (∃v25. Boolv F = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
              ∃v26 ptr.
                Boolv F = RefPtr v26 ptr ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃v30 v31.
                   vs1 = v30::v31 ∧
                   ((∃i. v30 = Number i ∧
                         (v31 = [] ∧
                          (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                           ∃v1.
                             FLOOKUP s.refs ptr = SOME v1 ∧
                             ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                              (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                              ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                          ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                    (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                    (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                    (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                    ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err)))) ∨
          (∃v575 v576. v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨
          v64 = UpdateCons ∧ Rabort Rtype_error = err ∨ v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨
          v64 = ConfigGC ∧
          (vs1 = [] ∧ Rabort Rtype_error = err ∨
           ∃v1411 v1412.
             vs1 = v1411::v1412 ∧
             ((∃v1420.
                 v1411 = Number v1420 ∧
                 ((∃v1434 v1443 v1444. Boolv F = Number v1434 ∧ v1412 = v1443::v1444 ∧ Rabort Rtype_error = err) ∨
                  (∃v1435. Boolv F = Word64 v1435 ∧ Rabort Rtype_error = err) ∨
                  (∃v1436 v1437. Boolv F = Block v1436 v1437 ∧ Rabort Rtype_error = err) ∨
                  (∃v1438. Boolv F = CodePtr v1438 ∧ Rabort Rtype_error = err) ∨
                  ∃v1439 v1440. Boolv F = RefPtr v1439 v1440 ∧ Rabort Rtype_error = err)) ∨
              (∃v1421. v1411 = Word64 v1421 ∧ Rabort Rtype_error = err) ∨
              (∃v1422 v1423. v1411 = Block v1422 v1423 ∧ Rabort Rtype_error = err) ∨
              (∃v1424. v1411 = CodePtr v1424 ∧ Rabort Rtype_error = err) ∨
              ∃v1425 v1426. v1411 = RefPtr v1425 v1426 ∧ Rabort Rtype_error = err)))) ∨
      op = Install ∧ do_install (Boolv F::vs1) s = Rerr err ∨
      ∃v65.
        op = ThunkOp v65 ∧
        (case v65 of
           AllocThunk m =>
             if bad_thunk_update m (Boolv F) s.refs then
               case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
             else
               (case vs1 of
                  [] =>
                    Rval
                      (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                       s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m (Boolv F)⟩)
                | v26::v27 => Rerr (Rabort Rtype_error))
         | UpdateThunk m' =>
           list_CASE vs1 (Rerr (Rabort Rtype_error))
             (λv' v31.
                v_CASE (Boolv F) (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                  (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                  (λv44.
                     if v44 then
                       (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                     else if bad_thunk_update m' v' s.refs then
                       (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                     else
                       (λptr.
                          case v31 of
                            [] =>
                              (case FLOOKUP s.refs ptr of
                                 NONE => Rerr (Rabort Rtype_error)
                               | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                               | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                               | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                               | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v'⟩)
                               | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                          | v48::v49 => Rerr (Rabort Rtype_error))))
         | ForceThunk => Rerr (Rabort Rtype_error)) = Rerr err) ∧
     (v = Boolv F ∨
      (v ≠ Boolv T ∨ (∃n'⁶'. op = Label n'⁶' ∧ Rabort Rtype_error = err) ∨
       (∃n'⁷'.
          op = FFI n'⁷' ∧
          ((∃v81. Boolv T = Number v81 ∧ Rabort Rtype_error = err) ∨
           (∃v82. Boolv T = Word64 v82 ∧ Rabort Rtype_error = err) ∨
           (∃v83 v84. Boolv T = Block v83 v84 ∧ Rabort Rtype_error = err) ∨
           (∃v85. Boolv T = CodePtr v85 ∧ Rabort Rtype_error = err) ∨
           ∃v86 cptr.
             Boolv T = RefPtr v86 cptr ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v90 v91.
                vs1 = v90::v91 ∧
                ((∃v99. v90 = Number v99 ∧ Rabort Rtype_error = err) ∨
                 (∃v100. v90 = Word64 v100 ∧ Rabort Rtype_error = err) ∨
                 (∃v101 v102. v90 = Block v101 v102 ∧ Rabort Rtype_error = err) ∨
                 (∃v103. v90 = CodePtr v103 ∧ Rabort Rtype_error = err) ∨
                 ∃v104 ptr'¹¹'.
                   v90 = RefPtr v104 ptr'¹¹' ∧
                   (v91 = [] ∧
                    (FLOOKUP s.refs cptr = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v5.
                       FLOOKUP s.refs cptr = SOME v5 ∧
                       ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                        (∃v17 l.
                           v5 = ByteArray v17 l ∧
                           (¬v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v27.
                              FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                              ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃v39 l'.
                                  v27 = ByteArray v39 l' ∧ (¬v39 ∨ Rabort Rtype_error = err) ∧
                                  (v39 ∨
                                   ∃outcome.
                                     call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_final outcome ∧
                                     Rabort (Rffi_error outcome) = err)) ∨
                               (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err)) ∧
                           (v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v27.
                              FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                              ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃v39 ws. v27 = ByteArray v39 ws ∧ Rabort Rtype_error = err) ∨
                               (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                        (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                        ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                    ∃v108 v109. v91 = v108::v109 ∧ Rabort Rtype_error = err))))) ∨
       (∃v60.
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [Boolv T] = NONE ∧ Rabort Rtype_error = err ∨
           ∃v120 v121.
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [Boolv T; v120] = NONE ∧ Rabort Rtype_error = err ∨
              ∃witness v127.
                v121 = witness::v127 ∧
                ((∃j. v120 = Number j ∧
                      ((∃i'¹⁰'.
                          Boolv T = Number i'¹⁰' ∧
                          ((∃v176.
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                              Rabort Rtype_error = err) ∨
                           v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           (∃v177.
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                              Rabort Rtype_error = err) ∨
                           ∃smallop.
                             v60 = Smallnum smallop ∧
                             (v127 = [] ∧
                              (smallnum_witness_length s.refs witness = NONE ∧ Rabort Rtype_error = err ∨
                               ∃len.
                                 smallnum_witness_length s.refs witness = SOME len ∧
                                 bounded_smallnum_app (SOME len) smallop i'¹⁰' j = NONE ∧ Rabort Rtype_error = err) ∨
                              ∃v183 v184.
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = NONE ∧
                                Rabort Rtype_error = err))) ∨
                       (∃v164.
                          Boolv T = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       (∃v165 v166.
                          Boolv T = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       (∃v167.
                          Boolv T = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       ∃v168 v169.
                         Boolv T = RefPtr v168 v169 ∧
                         do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = NONE ∧ Rabort Rtype_error = err)) ∨
                 (∃v143.
                    v120 = Word64 v143 ∧ do_int_app v60 (Boolv T::Word64 v143::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 (∃v144 v145.
                    v120 = Block v144 v145 ∧ do_int_app v60 (Boolv T::Block v144 v145::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 (∃v146.
                    v120 = CodePtr v146 ∧ do_int_app v60 (Boolv T::CodePtr v146::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 ∃v147 v148.
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (Boolv T::RefPtr v147 v148::witness::v127) = NONE ∧
                   Rabort Rtype_error = err)))) ∨
       (∃wordop. op = WordOp wordop ∧ do_word_app wordop (Boolv T::vs1) = NONE ∧ Rabort Rtype_error = err) ∨
       (∃v62.
          op = BlockOp v62 ∧
          ((∃n''.
              v62 = ElemAt n'' ∧
              (vs1 = [] ∧
               ((∃v224. Boolv T = Number v224 ∧ Rabort Rtype_error = err) ∨
                (∃v225. Boolv T = Word64 v225 ∧ Rabort Rtype_error = err) ∨
                (∃tag'³' xs'³'. Boolv T = Block tag'³' xs'³' ∧ ¬(n'' < LENGTH xs'³') ∧ Rabort Rtype_error = err) ∨
                (∃v228. Boolv T = CodePtr v228 ∧ Rabort Rtype_error = err) ∨
                ∃v229 ptr'.
                  Boolv T = RefPtr v229 ptr' ∧
                  (FLOOKUP s.refs ptr' = NONE ∧ Rabort Rtype_error = err ∨
                   ∃v1.
                     FLOOKUP s.refs ptr' = SOME v1 ∧
                     ((∃xs. v1 = ValueArray xs ∧ ¬(n'' < LENGTH xs) ∧ Rabort Rtype_error = err) ∨
                      (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                      (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                      ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
               ∃v215 v216. vs1 = v215::v216 ∧ Rabort Rtype_error = err)) ∨
           (∃n'⁵' l'.
              v62 = TagLenEq n'⁵' l' ∧
              ((∃v242. Boolv T = Number v242 ∧ Rabort Rtype_error = err) ∨
               (∃v243. Boolv T = Word64 v243 ∧ Rabort Rtype_error = err) ∨
               (∃tag'⁹' xs'⁷' v251 v252. Boolv T = Block tag'⁹' xs'⁷' ∧ vs1 = v251::v252 ∧ Rabort Rtype_error = err) ∨
               (∃v246. Boolv T = CodePtr v246 ∧ Rabort Rtype_error = err) ∨
               ∃v247 v248. Boolv T = RefPtr v247 v248 ∧ Rabort Rtype_error = err)) ∨
           (∃l. v62 = LenEq l ∧
                ((∃v264. Boolv T = Number v264 ∧ Rabort Rtype_error = err) ∨
                 (∃v265. Boolv T = Word64 v265 ∧ Rabort Rtype_error = err) ∨
                 (∃tag'⁸' xs'⁶' v273 v274. Boolv T = Block tag'⁸' xs'⁶' ∧ vs1 = v273::v274 ∧ Rabort Rtype_error = err) ∨
                 (∃v268. Boolv T = CodePtr v268 ∧ Rabort Rtype_error = err) ∨
                 ∃v269 v270. Boolv T = RefPtr v269 v270 ∧ Rabort Rtype_error = err)) ∨
           (∃n'⁴'.
              v62 = TagEq n'⁴' ∧
              ((∃v286. Boolv T = Number v286 ∧ Rabort Rtype_error = err) ∨
               (∃v287. Boolv T = Word64 v287 ∧ Rabort Rtype_error = err) ∨
               (∃tag'⁷' xs'⁵' v295 v296. Boolv T = Block tag'⁷' xs'⁵' ∧ vs1 = v295::v296 ∧ Rabort Rtype_error = err) ∨
               (∃v290. Boolv T = CodePtr v290 ∧ Rabort Rtype_error = err) ∨
               ∃v291 v292. Boolv T = RefPtr v291 v292 ∧ Rabort Rtype_error = err)) ∨
           v62 = LengthBlock ∧
           ((∃v308. Boolv T = Number v308 ∧ Rabort Rtype_error = err) ∨
            (∃v309. Boolv T = Word64 v309 ∧ Rabort Rtype_error = err) ∨
            (∃tag'⁴' xs'⁴' v317 v318. Boolv T = Block tag'⁴' xs'⁴' ∧ vs1 = v317::v318 ∧ Rabort Rtype_error = err) ∨
            (∃v312. Boolv T = CodePtr v312 ∧ Rabort Rtype_error = err) ∨
            ∃v313 v314. Boolv T = RefPtr v313 v314 ∧ Rabort Rtype_error = err) ∨
           (∃test.
              v62 = BoolTest test ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v2 l.
                 vs1 = v2::l ∧
                 ((v2 = Boolv T ∨ v2 = Boolv F) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                  ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                 (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
           (∃v337 v338. v62 = BoolNot ∧ vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨
           v62 = BoundsCheckBlock ∧
           ((∃v11. Boolv T = Number v11 ∧ Rabort Rtype_error = err) ∨
            (∃v12. Boolv T = Word64 v12 ∧ Rabort Rtype_error = err) ∨
            (∃tag ys.
               Boolv T = Block tag ys ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v20 v21.
                  vs1 = v20::v21 ∧
                  ((∃i v38 v39. v20 = Number i ∧ v21 = v38::v39 ∧ Rabort Rtype_error = err) ∨
                   (∃v30. v20 = Word64 v30 ∧ Rabort Rtype_error = err) ∨
                   (∃v31 v32. v20 = Block v31 v32 ∧ Rabort Rtype_error = err) ∨
                   (∃v33. v20 = CodePtr v33 ∧ Rabort Rtype_error = err) ∨
                   ∃v34 v35. v20 = RefPtr v34 v35 ∧ Rabort Rtype_error = err))) ∨
            (∃v15. Boolv T = CodePtr v15 ∧ Rabort Rtype_error = err) ∨
            ∃v16 v17. Boolv T = RefPtr v16 v17 ∧ Rabort Rtype_error = err) ∨
           (∃tag'.
              v62 = ConsExtend tag' ∧
              ((∃v359. Boolv T = Number v359 ∧ Rabort Rtype_error = err) ∨
               (∃v360. Boolv T = Word64 v360 ∧ Rabort Rtype_error = err) ∨
               (∃v361 xs'.
                  Boolv T = Block v361 xs' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v370 v371.
                     vs1 = v370::v371 ∧
                     (v371 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v376 v377.
                        v371 = v376::v377 ∧
                        (v377 = [] ∧ Rabort Rtype_error = err ∨
                         ∃v382 xs.
                           v377 = v382::xs ∧
                           ((∃tot.
                               v382 = Number tot ∧
                               ((∃len.
                                   v376 = Number len ∧
                                   ((∃lower.
                                       v370 = Number lower ∧
                                       (lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨
                                        tot ≠ &LENGTH xs + len) ∧ Rabort Rtype_error = err) ∨
                                    (∃v441. v370 = Word64 v441 ∧ Rabort Rtype_error = err) ∨
                                    (∃v442 v443. v370 = Block v442 v443 ∧ Rabort Rtype_error = err) ∨
                                    (∃v444. v370 = CodePtr v444 ∧ Rabort Rtype_error = err) ∨
                                    ∃v445 v446. v370 = RefPtr v445 v446 ∧ Rabort Rtype_error = err)) ∨
                                (∃v420. v376 = Word64 v420 ∧ Rabort Rtype_error = err) ∨
                                (∃v421 v422. v376 = Block v421 v422 ∧ Rabort Rtype_error = err) ∨
                                (∃v423. v376 = CodePtr v423 ∧ Rabort Rtype_error = err) ∨
                                ∃v424 v425. v376 = RefPtr v424 v425 ∧ Rabort Rtype_error = err)) ∨
                            (∃v399. v382 = Word64 v399 ∧ Rabort Rtype_error = err) ∨
                            (∃v400 v401. v382 = Block v400 v401 ∧ Rabort Rtype_error = err) ∨
                            (∃v402. v382 = CodePtr v402 ∧ Rabort Rtype_error = err) ∨
                            ∃v403 v404. v382 = RefPtr v403 v404 ∧ Rabort Rtype_error = err))))) ∨
               (∃v363. Boolv T = CodePtr v363 ∧ Rabort Rtype_error = err) ∨
               ∃v364 v365. Boolv T = RefPtr v364 v365 ∧ Rabort Rtype_error = err)) ∨
           (∃n'³'.
              v62 = FromList n'³' ∧
              (vs1 = [] ∧ v_to_list (Boolv T) = NONE ∧ Rabort Rtype_error = err ∨
               ∃v453 v454. vs1 = v453::v454 ∧ Rabort Rtype_error = err)) ∨
           v62 = ListAppend ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2 v462.
              vs1 = x2::v462 ∧
              (v462 = [] ∧
               (v_to_list (Boolv T) = NONE ∧ Rabort Rtype_error = err ∨
                ∃xs. v_to_list (Boolv T) = SOME xs ∧ v_to_list x2 = NONE ∧ Rabort Rtype_error = err) ∨
               ∃v465 v466. v462 = v465::v466 ∧ Rabort Rtype_error = err)) ∨
           (∃v206. v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨
           v62 = Equal ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2'' v474.
              vs1 = x2''::v474 ∧
              (v474 = [] ∧ do_cmp s.refs (Boolv T) x2'' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v477 v478. v474 = v477::v478 ∧ Rabort Rtype_error = err)) ∨
           v62 = PolyCompare ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2' v486.
              vs1 = x2'::v486 ∧
              (v486 = [] ∧ do_cmp s.refs (Boolv T) x2' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v489 v490. v486 = v489::v490 ∧ Rabort Rtype_error = err)) ∨
           v62 = PtrEqual ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2'³' v498.
              vs1 = x2'³'::v498 ∧
              (v498 = [] ∧ do_cmp s.refs (Boolv T) x2'³' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v501 v502. v498 = v501::v502 ∧ Rabort Rtype_error = err)) ∨
           (∃v207.
              v62 = EqualConst v207 ∧
              (vs1 = [] ∧
               ((∃v6 v23. v207 = Con v6 v23 ∧ Rabort Rtype_error = err) ∨
                (∃i. v207 = Int i ∧
                     ((∃v8. Boolv T = Word64 v8 ∧ Rabort Rtype_error = err) ∨
                      (∃v9 v10. Boolv T = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                      (∃v11. Boolv T = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                      ∃v12 v13. Boolv T = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
                (∃i''.
                   v207 = Str i'' ∧
                   ((∃v8. Boolv T = Number v8 ∧ Rabort Rtype_error = err) ∨
                    (∃v9. Boolv T = Word64 v9 ∧ Rabort Rtype_error = err) ∨
                    (∃v10 v11. Boolv T = Block v10 v11 ∧ Rabort Rtype_error = err) ∨
                    (∃v14. Boolv T = CodePtr v14 ∧ Rabort Rtype_error = err) ∨
                    ∃v22 p.
                      Boolv T = RefPtr v22 p ∧
                      (FLOOKUP s.refs p = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs p = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃l. v1 = ByteArray F l ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                ∃i'.
                  v207 = W64 i' ∧
                  ((∃v7. Boolv T = Number v7 ∧ Rabort Rtype_error = err) ∨
                   (∃v9 v10. Boolv T = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                   (∃v11. Boolv T = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                   ∃v12 v13. Boolv T = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
               ∃v509 v510. vs1 = v509::v510 ∧ Rabort Rtype_error = err)) ∨
           ∃parts. v62 = Build parts ∧ Rabort Rtype_error = err)) ∨
       (∃v63.
          op = GlobOp v63 ∧
          (vs1 = [] ∧
           ((∃v529.
               v63 = Global v529 ∧
               ((∃i. Boolv T = Number i ∧
                     (i < 0 ∧ Rabort Rtype_error = err ∨
                      ¬(i < 0) ∧
                      (get_global (Num i + num_added_globals) s.globals = NONE ∧ Rabort Rtype_error = err ∨
                       get_global (Num i + num_added_globals) s.globals = SOME NONE ∧ Rabort Rtype_error = err))) ∨
                (∃v539. Boolv T = Word64 v539 ∧ Rabort Rtype_error = err) ∨
                (∃v540 v541. Boolv T = Block v540 v541 ∧ Rabort Rtype_error = err) ∨
                (∃v542. Boolv T = CodePtr v542 ∧ Rabort Rtype_error = err) ∨
                ∃v543 v544. Boolv T = RefPtr v543 v544 ∧ Rabort Rtype_error = err)) ∨
            (∃n'. v63 = SetGlobal n' ∧ get_global n' s.globals = NONE ∧ Rabort Rtype_error = err) ∨
            v63 = AllocGlobal ∧
            ((∃i'. Boolv T = Number i' ∧ i' < 0 ∧ Rabort Rtype_error = err) ∨
             (∃v553. Boolv T = Word64 v553 ∧ Rabort Rtype_error = err) ∨
             (∃v554 v555. Boolv T = Block v554 v555 ∧ Rabort Rtype_error = err) ∨
             (∃v556. Boolv T = CodePtr v556 ∧ Rabort Rtype_error = err) ∨
             ∃v557 v558. Boolv T = RefPtr v557 v558 ∧ Rabort Rtype_error = err) ∨
            v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨ v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err) ∨
           ∃v525 v526. vs1 = v525::v526 ∧ Rabort Rtype_error = err)) ∨
       (∃v64.
          op = MemOp v64 ∧
          (v64 = Update ∧
           ((∃v588. Boolv T = Number v588 ∧ Rabort Rtype_error = err) ∨
            (∃v589. Boolv T = Word64 v589 ∧ Rabort Rtype_error = err) ∨
            (∃v590 v591. Boolv T = Block v590 v591 ∧ Rabort Rtype_error = err) ∨
            (∃v592. Boolv T = CodePtr v592 ∧ Rabort Rtype_error = err) ∨
            ∃v593 ptr'¹⁰'.
              Boolv T = RefPtr v593 ptr'¹⁰' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v597 v598.
                 vs1 = v597::v598 ∧
                 (v598 = [] ∧ Rabort Rtype_error = err ∨
                  ∃x v602.
                    v598 = x::v602 ∧
                    ((∃i'⁹'.
                        v597 = Number i'⁹' ∧
                        (v602 = [] ∧
                         (FLOOKUP s.refs ptr'¹⁰' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v1.
                            FLOOKUP s.refs ptr'¹⁰' = SOME v1 ∧
                            ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'⁹') ∨ ¬(i'⁹' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                             (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                             (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                             ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                         ∃v619 v620. v602 = v619::v620 ∧ Rabort Rtype_error = err)) ∨
                     (∃v611. v597 = Word64 v611 ∧ Rabort Rtype_error = err) ∨
                     (∃v612 v613. v597 = Block v612 v613 ∧ Rabort Rtype_error = err) ∨
                     (∃v614. v597 = CodePtr v614 ∧ Rabort Rtype_error = err) ∨
                     ∃v615 v616. v597 = RefPtr v615 v616 ∧ Rabort Rtype_error = err)))) ∨
           v64 = El ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v627 v628.
              vs1 = v627::v628 ∧
              ((∃i''.
                  v627 = Number i'' ∧
                  (v628 = [] ∧
                   ((∃v654. Boolv T = Number v654 ∧ Rabort Rtype_error = err) ∨
                    (∃v655. Boolv T = Word64 v655 ∧ Rabort Rtype_error = err) ∨
                    (∃tag'' xs''.
                       Boolv T = Block tag'' xs'' ∧ (¬(0 ≤ i'') ∨ ¬(Num i'' < LENGTH xs'')) ∧ Rabort Rtype_error = err) ∨
                    (∃v658. Boolv T = CodePtr v658 ∧ Rabort Rtype_error = err) ∨
                    ∃v659 ptr.
                      Boolv T = RefPtr v659 ptr ∧
                      (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr = SOME v1 ∧
                         ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'') ∨ ¬(i'' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                          (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                   ∃v645 v646. v628 = v645::v646 ∧ Rabort Rtype_error = err)) ∨
               (∃v637. v627 = Word64 v637 ∧ Rabort Rtype_error = err) ∨
               (∃v638 v639. v627 = Block v638 v639 ∧ Rabort Rtype_error = err) ∨
               (∃v640. v627 = CodePtr v640 ∧ Rabort Rtype_error = err) ∨
               ∃v641 v642. v627 = RefPtr v641 v642 ∧ Rabort Rtype_error = err)) ∨
           v64 = Length ∧
           ((∃v672. Boolv T = Number v672 ∧ Rabort Rtype_error = err) ∨
            (∃v673. Boolv T = Word64 v673 ∧ Rabort Rtype_error = err) ∨
            (∃v674 v675. Boolv T = Block v674 v675 ∧ Rabort Rtype_error = err) ∨
            (∃v676. Boolv T = CodePtr v676 ∧ Rabort Rtype_error = err) ∨
            ∃v677 ptr''.
              Boolv T = RefPtr v677 ptr'' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'' = SOME v1 ∧
                  ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v681 v682. vs1 = v681::v682 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByte ∧
           ((∃v694. Boolv T = Number v694 ∧ Rabort Rtype_error = err) ∨
            (∃v695. Boolv T = Word64 v695 ∧ Rabort Rtype_error = err) ∨
            (∃v696 v697. Boolv T = Block v696 v697 ∧ Rabort Rtype_error = err) ∨
            (∃v698. Boolv T = CodePtr v698 ∧ Rabort Rtype_error = err) ∨
            ∃v699 ptr'³'.
              Boolv T = RefPtr v699 ptr'³' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'³' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'³' = SOME v1 ∧
                  ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v703 v704. vs1 = v703::v704 ∧ Rabort Rtype_error = err)) ∨
           (∃v568.
              v64 = RefByte v568 ∧
              (v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v711 v712.
                  vs1 = v711::v712 ∧
                  ((∃b. v711 = Number b ∧
                        ((∃i'³'.
                            Boolv T = Number i'³' ∧
                            (v712 = [] ∧ Rabort Rtype_error = err ∨
                             ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err)) ∨
                         (∃v735. Boolv T = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃v736 v737. Boolv T = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃v738. Boolv T = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃v739 v740. Boolv T = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)) ∨
               ¬v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v711 v712.
                  vs1 = v711::v712 ∧
                  ((∃b. v711 = Number b ∧
                        ((∃i'³'.
                            Boolv T = Number i'³' ∧
                            ((∃w. (0 ≤ i'³' ∧ b = &w2n w) ∧ ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err) ∨
                             (∀w. ¬(0 ≤ i'³') ∨ b ≠ &w2n w) ∧
                             (v712 = [] ∧ Rabort Rtype_error = err ∨
                              ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err))) ∨
                         (∃v735. Boolv T = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃v736 v737. Boolv T = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃v738. Boolv T = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃v739 v740. Boolv T = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)))) ∨
           v64 = RefArray ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v' v752.
              vs1 = v'::v752 ∧
              ((∃i'⁴'.
                  Boolv T = Number i'⁴' ∧
                  (0 ≤ i'⁴' ∧ (∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err) ∨
                   ¬(0 ≤ i'⁴') ∧
                   (v752 = [] ∧ Rabort Rtype_error = err ∨ ∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err))) ∨
               (∃v761. Boolv T = Word64 v761 ∧ Rabort Rtype_error = err) ∨
               (∃v762 v763. Boolv T = Block v762 v763 ∧ Rabort Rtype_error = err) ∨
               (∃v764. Boolv T = CodePtr v764 ∧ Rabort Rtype_error = err) ∨
               ∃v765 v766. Boolv T = RefPtr v765 v766 ∧ Rabort Rtype_error = err)) ∨
           (∃neq.
              v64 = ScanByte neq ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v777 v778.
                 vs1 = v777::v778 ∧
                 (v778 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v781 v782.
                    v778 = v781::v782 ∧
                    (v782 = [] ∧ Rabort Rtype_error = err ∨
                     ∃v785 v786.
                       v782 = v785::v786 ∧
                       ((∃v794. v785 = Number v794 ∧ Rabort Rtype_error = err) ∨
                        (∃v795. v785 = Word64 v795 ∧ Rabort Rtype_error = err) ∨
                        (∃v796 v797. v785 = Block v796 v797 ∧ Rabort Rtype_error = err) ∨
                        (∃v798. v785 = CodePtr v798 ∧ Rabort Rtype_error = err) ∨
                        ∃v799 ptr'⁴'.
                          v785 = RefPtr v799 ptr'⁴' ∧
                          ((∃b'.
                              v781 = Number b' ∧
                              ((∃end.
                                  v777 = Number end ∧
                                  ((∃start.
                                      Boolv T = Number start ∧
                                      (v786 = [] ∧
                                       (FLOOKUP s.refs ptr'⁴' = NONE ∧ Rabort Rtype_error = err ∨
                                        ∃v1.
                                          FLOOKUP s.refs ptr'⁴' = SOME v1 ∧
                                          ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                           (∃v13 ws.
                                              v1 = ByteArray v13 ws ∧
                                              (¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws) ∨
                                               ¬(0 ≤ b') ∨ ¬(b' < 256)) ∧ Rabort Rtype_error = err) ∨
                                           (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                           ∃v17 v18 v19 v20 v21.
                                             v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                                       ∃v845 v846. v786 = v845::v846 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v837. Boolv T = Word64 v837 ∧ Rabort Rtype_error = err) ∨
                                   (∃v838 v839. Boolv T = Block v838 v839 ∧ Rabort Rtype_error = err) ∨
                                   (∃v840. Boolv T = CodePtr v840 ∧ Rabort Rtype_error = err) ∨
                                   ∃v841 v842. Boolv T = RefPtr v841 v842 ∧ Rabort Rtype_error = err)) ∨
                               (∃v823. v777 = Word64 v823 ∧ Rabort Rtype_error = err) ∨
                               (∃v824 v825. v777 = Block v824 v825 ∧ Rabort Rtype_error = err) ∨
                               (∃v826. v777 = CodePtr v826 ∧ Rabort Rtype_error = err) ∨
                               ∃v827 v828. v777 = RefPtr v827 v828 ∧ Rabort Rtype_error = err)) ∨
                           (∃v809. v781 = Word64 v809 ∧ Rabort Rtype_error = err) ∨
                           (∃v810 v811. v781 = Block v810 v811 ∧ Rabort Rtype_error = err) ∨
                           (∃v812. v781 = CodePtr v812 ∧ Rabort Rtype_error = err) ∨
                           ∃v813 v814. v781 = RefPtr v813 v814 ∧ Rabort Rtype_error = err)))))) ∨
           v64 = DerefByte ∧
           ((∃v858. Boolv T = Number v858 ∧ Rabort Rtype_error = err) ∨
            (∃v859. Boolv T = Word64 v859 ∧ Rabort Rtype_error = err) ∨
            (∃v860 v861. Boolv T = Block v860 v861 ∧ Rabort Rtype_error = err) ∨
            (∃v862. Boolv T = CodePtr v862 ∧ Rabort Rtype_error = err) ∨
            ∃v863 ptr'⁵'.
              Boolv T = RefPtr v863 ptr'⁵' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v867 v868.
                 vs1 = v867::v868 ∧
                 ((∃i'⁵'.
                     v867 = Number i'⁵' ∧
                     (v868 = [] ∧
                      (FLOOKUP s.refs ptr'⁵' = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr'⁵' = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃v13 ws.
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &LENGTH ws)) ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v885 v886. v868 = v885::v886 ∧ Rabort Rtype_error = err)) ∨
                  (∃v877. v867 = Word64 v877 ∧ Rabort Rtype_error = err) ∨
                  (∃v878 v879. v867 = Block v878 v879 ∧ Rabort Rtype_error = err) ∨
                  (∃v880. v867 = CodePtr v880 ∧ Rabort Rtype_error = err) ∨
                  ∃v881 v882. v867 = RefPtr v881 v882 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateByte ∧
           ((∃v898. Boolv T = Number v898 ∧ Rabort Rtype_error = err) ∨
            (∃v899. Boolv T = Word64 v899 ∧ Rabort Rtype_error = err) ∨
            (∃v900 v901. Boolv T = Block v900 v901 ∧ Rabort Rtype_error = err) ∨
            (∃v902. Boolv T = CodePtr v902 ∧ Rabort Rtype_error = err) ∨
            ∃v903 ptr'⁶'.
              Boolv T = RefPtr v903 ptr'⁶' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v907 v908.
                 vs1 = v907::v908 ∧
                 (v908 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v911 v912.
                    v908 = v911::v912 ∧
                    ((∃b''.
                        v911 = Number b'' ∧
                        ((∃i'⁶'.
                            v907 = Number i'⁶' ∧
                            (v912 = [] ∧
                             (FLOOKUP s.refs ptr'⁶' = NONE ∧ Rabort Rtype_error = err ∨
                              ∃v1.
                                FLOOKUP s.refs ptr'⁶' = SOME v1 ∧
                                ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                 (∃f bs.
                                    v1 = ByteArray f bs ∧ (∀w. ¬(0 ≤ i'⁶') ∨ ¬(i'⁶' < &LENGTH bs) ∨ b'' ≠ &w2n w) ∧
                                    Rabort Rtype_error = err) ∨
                                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                 ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                             ∃v943 v944. v912 = v943::v944 ∧ Rabort Rtype_error = err)) ∨
                         (∃v935. v907 = Word64 v935 ∧ Rabort Rtype_error = err) ∨
                         (∃v936 v937. v907 = Block v936 v937 ∧ Rabort Rtype_error = err) ∨
                         (∃v938. v907 = CodePtr v938 ∧ Rabort Rtype_error = err) ∨
                         ∃v939 v940. v907 = RefPtr v939 v940 ∧ Rabort Rtype_error = err)) ∨
                     (∃v921. v911 = Word64 v921 ∧ Rabort Rtype_error = err) ∨
                     (∃v922 v923. v911 = Block v922 v923 ∧ Rabort Rtype_error = err) ∨
                     (∃v924. v911 = CodePtr v924 ∧ Rabort Rtype_error = err) ∨
                     ∃v925 v926. v911 = RefPtr v925 v926 ∧ Rabort Rtype_error = err)))) ∨
           v64 = DerefBit ∧
           ((∃v956. Boolv T = Number v956 ∧ Rabort Rtype_error = err) ∨
            (∃v957. Boolv T = Word64 v957 ∧ Rabort Rtype_error = err) ∨
            (∃v958 v959. Boolv T = Block v958 v959 ∧ Rabort Rtype_error = err) ∨
            (∃v960. Boolv T = CodePtr v960 ∧ Rabort Rtype_error = err) ∨
            ∃v961 ptr'⁷'.
              Boolv T = RefPtr v961 ptr'⁷' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v965 v966.
                 vs1 = v965::v966 ∧
                 ((∃i'⁷'.
                     v965 = Number i'⁷' ∧
                     (v966 = [] ∧
                      (FLOOKUP s.refs ptr'⁷' = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr'⁷' = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃v13 ws.
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁷') ∨ ¬(i'⁷' < &(8 * LENGTH ws))) ∧
                             Rabort Rtype_error = err) ∨ (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v983 v984. v966 = v983::v984 ∧ Rabort Rtype_error = err)) ∨
                  (∃v975. v965 = Word64 v975 ∧ Rabort Rtype_error = err) ∨
                  (∃v976 v977. v965 = Block v976 v977 ∧ Rabort Rtype_error = err) ∨
                  (∃v978. v965 = CodePtr v978 ∧ Rabort Rtype_error = err) ∨
                  ∃v979 v980. v965 = RefPtr v979 v980 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateBit ∧
           ((∃v996. Boolv T = Number v996 ∧ Rabort Rtype_error = err) ∨
            (∃v997. Boolv T = Word64 v997 ∧ Rabort Rtype_error = err) ∨
            (∃v998 v999. Boolv T = Block v998 v999 ∧ Rabort Rtype_error = err) ∨
            (∃v1000. Boolv T = CodePtr v1000 ∧ Rabort Rtype_error = err) ∨
            ∃v1001 ptr'⁸'.
              Boolv T = RefPtr v1001 ptr'⁸' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1005 v1006.
                 vs1 = v1005::v1006 ∧
                 (v1006 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v'' v1010.
                    v1006 = v''::v1010 ∧
                    ((∃i'⁸'.
                        v1005 = Number i'⁸' ∧
                        (v1010 = [] ∧
                         (FLOOKUP s.refs ptr'⁸' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v2.
                            FLOOKUP s.refs ptr'⁸' = SOME v2 ∧
                            ((∃v13. v2 = ValueArray v13 ∧ Rabort Rtype_error = err) ∨
                             (∃f bs.
                                v2 = ByteArray f bs ∧
                                (¬(0 ≤ i'⁸') ∨ ¬(i'⁸' < &(8 * LENGTH bs)) ∨ v'' ≠ Boolv T ∧ v'' ≠ Boolv F) ∧
                                Rabort Rtype_error = err) ∨ (∃v16 v17. v2 = Thunk v16 v17 ∧ Rabort Rtype_error = err) ∨
                             ∃v18 v19 v20 v21 v22. v2 = MutBlock v18 v19 v20 v21 v22 ∧ Rabort Rtype_error = err)) ∨
                         ∃v1027 v1028. v1010 = v1027::v1028 ∧ Rabort Rtype_error = err)) ∨
                     (∃v1019. v1005 = Word64 v1019 ∧ Rabort Rtype_error = err) ∨
                     (∃v1020 v1021. v1005 = Block v1020 v1021 ∧ Rabort Rtype_error = err) ∨
                     (∃v1022. v1005 = CodePtr v1022 ∧ Rabort Rtype_error = err) ∨
                     ∃v1023 v1024. v1005 = RefPtr v1023 v1024 ∧ Rabort Rtype_error = err)))) ∨
           v64 = ConcatByteVec ∧
           (vs1 = [] ∧
            (some wss. ∃ps.
               v_to_list (Boolv T) = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) =
            NONE ∧ Rabort Rtype_error = err ∨ ∃v1035 v1036. vs1 = v1035::v1036 ∧ Rabort Rtype_error = err) ∨
           (∃v570.
              v64 = CopyWord v570 ∧
              (v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v1043 v1044.
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1047 v1048.
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃len''.
                          v1047 = Number len'' ∧
                          ((∃srcoff'.
                              v1043 = Number srcoff' ∧
                              ((∃v1088. Boolv T = Number v1088 ∧ Rabort Rtype_error = err) ∨
                               (∃v1089. Boolv T = Word64 v1089 ∧ Rabort Rtype_error = err) ∨
                               (∃tag'⁶' ws'.
                                  Boolv T = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = NONE ∧
                                  Rabort Rtype_error = err) ∨
                               (∃v1092. Boolv T = CodePtr v1092 ∧ Rabort Rtype_error = err) ∨
                               ∃v1093 src'.
                                 Boolv T = RefPtr v1093 src' ∧
                                 (FLOOKUP s.refs src' = NONE ∧ Rabort Rtype_error = err ∨
                                  ∃v1.
                                    FLOOKUP s.refs src' = SOME v1 ∧
                                    ((∃ws.
                                        v1 = ValueArray ws ∧ copy_array (ws,srcoff') len'' NONE = NONE ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                     (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                           (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃v1051 v1052.
                        v1048 = v1051::v1052 ∧
                        ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃v1107 dst.
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v1111 v1112.
                              v1052 = v1111::v1112 ∧
                              ((∃dstoff.
                                  v1111 = Number dstoff ∧
                                  ((∃len'.
                                      v1047 = Number len' ∧
                                      ((∃srcoff.
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧ Rabort Rtype_error = err ∨
                                           ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))) ∨
               ¬v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v1043 v1044.
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1047 v1048.
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃len''.
                          v1047 = Number len'' ∧
                          ((∃srcoff'. v1043 = Number srcoff' ∧ Rabort Rtype_error = err) ∨
                           (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃v1051 v1052.
                        v1048 = v1051::v1052 ∧
                        ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃v1107 dst.
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v1111 v1112.
                              v1052 = v1111::v1112 ∧
                              ((∃dstoff.
                                  v1111 = Number dstoff ∧
                                  ((∃len'.
                                      v1047 = Number len' ∧
                                      ((∃srcoff.
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧
                                           ((∃v1166. Boolv T = Number v1166 ∧ Rabort Rtype_error = err) ∨
                                            (∃v1167. Boolv T = Word64 v1167 ∧ Rabort Rtype_error = err) ∨
                                            (∃tag'⁵' ws.
                                               Boolv T = Block tag'⁵' ws ∧
                                               (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                ∃v1.
                                                  FLOOKUP s.refs dst = SOME v1 ∧
                                                  ((∃ds.
                                                      v1 = ValueArray ds ∧
                                                      copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                      Rabort Rtype_error = err) ∨
                                                   (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                                   ∃v17 v18 v19 v20 v21.
                                                     v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                                            (∃v1170. Boolv T = CodePtr v1170 ∧ Rabort Rtype_error = err) ∨
                                            ∃v1171 src.
                                              Boolv T = RefPtr v1171 src ∧
                                              (FLOOKUP s.refs src = NONE ∧ Rabort Rtype_error = err ∨
                                               ∃v5.
                                                 FLOOKUP s.refs src = SOME v5 ∧
                                                 ((∃ws.
                                                     v5 = ValueArray ws ∧
                                                     (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                      ∃v27.
                                                        FLOOKUP s.refs dst = SOME v27 ∧
                                                        ((∃ds.
                                                            v27 = ValueArray ds ∧
                                                            copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃v39 v40. v27 = ByteArray v39 v40 ∧ Rabort Rtype_error = err) ∨
                                                         (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃v43 v44 v45 v46 v47.
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃v17 v18. v5 = ByteArray v17 v18 ∧ Rabort Rtype_error = err) ∨
                                                  (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃v21 v22 v23 v24 v25.
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err))) ∨
                                           ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))))) ∨
           (∃v571.
              v64 = CopyByte v571 ∧
              (v571 ∧
               ((∃v1184. Boolv T = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃v1185. Boolv T = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃v1186 v1187. Boolv T = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃v1188. Boolv T = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃v1189 src''.
                  Boolv T = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1193 v1194.
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v1197 v1198.
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃len'⁴'.
                             v1197 = Number len'⁴' ∧
                             ((∃srcoff'³'.
                                 v1193 = Number srcoff'³' ∧
                                 (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                  ∃v1.
                                    FLOOKUP s.refs src'' = SOME v1 ∧
                                    ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                     (∃v13 ws.
                                        v1 = ByteArray v13 ws ∧ copy_array (ws,srcoff'³') len'⁴' NONE = NONE ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                              (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃v1201 v1202.
                           v1198 = v1201::v1202 ∧
                           ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃v1243 dst'.
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃v1247 v1248.
                                 v1202 = v1247::v1248 ∧
                                 ((∃dstoff'.
                                     v1247 = Number dstoff' ∧
                                     ((∃len'³'.
                                         v1197 = Number len'³' ∧
                                         ((∃srcoff''.
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧ Rabort Rtype_error = err ∨
                                              ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))) ∨
               ¬v571 ∧
               ((∃v1184. Boolv T = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃v1185. Boolv T = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃v1186 v1187. Boolv T = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃v1188. Boolv T = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃v1189 src''.
                  Boolv T = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1193 v1194.
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v1197 v1198.
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃len'⁴'.
                             v1197 = Number len'⁴' ∧
                             ((∃srcoff'³'. v1193 = Number srcoff'³' ∧ Rabort Rtype_error = err) ∨
                              (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃v1201 v1202.
                           v1198 = v1201::v1202 ∧
                           ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃v1243 dst'.
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃v1247 v1248.
                                 v1202 = v1247::v1248 ∧
                                 ((∃dstoff'.
                                     v1247 = Number dstoff' ∧
                                     ((∃len'³'.
                                         v1197 = Number len'³' ∧
                                         ((∃srcoff''.
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧
                                              (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                               ∃v5.
                                                 FLOOKUP s.refs src'' = SOME v5 ∧
                                                 ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                                                  (∃v17 ws.
                                                     v5 = ByteArray v17 ws ∧
                                                     (FLOOKUP s.refs dst' = NONE ∧ Rabort Rtype_error = err ∨
                                                      ∃v27.
                                                        FLOOKUP s.refs dst' = SOME v27 ∧
                                                        ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                                         (∃fl ds.
                                                            v27 = ByteArray fl ds ∧
                                                            copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = NONE ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃v43 v44 v45 v46 v47.
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃v21 v22 v23 v24 v25.
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                                              ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))))) ∨
           v64 = FromListByte ∧
           (vs1 = [] ∧ (some ns. v_to_list (Boolv T) = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = NONE ∧
            Rabort Rtype_error = err ∨ ∃v1301 v1302. vs1 = v1301::v1302 ∧ Rabort Rtype_error = err) ∨
           v64 = ToListByte ∧
           ((∃v1314. Boolv T = Number v1314 ∧ Rabort Rtype_error = err) ∨
            (∃v1315. Boolv T = Word64 v1315 ∧ Rabort Rtype_error = err) ∨
            (∃v1316 v1317. Boolv T = Block v1316 v1317 ∧ Rabort Rtype_error = err) ∨
            (∃v1318. Boolv T = CodePtr v1318 ∧ Rabort Rtype_error = err) ∨
            ∃v1319 ptr'⁹'.
              Boolv T = RefPtr v1319 ptr'⁹' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'⁹' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'⁹' = SOME v1 ∧
                  ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v1323 v1324. vs1 = v1323::v1324 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨ v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
           (∃b'³' cmp.
              v64 = StringCmp b'³' cmp ∧
              ((∃v1336. Boolv T = Number v1336 ∧ Rabort Rtype_error = err) ∨
               (∃v1337. Boolv T = Word64 v1337 ∧ Rabort Rtype_error = err) ∨
               (∃v1338 v1339. Boolv T = Block v1338 v1339 ∧ Rabort Rtype_error = err) ∨
               (∃v1340. Boolv T = CodePtr v1340 ∧ Rabort Rtype_error = err) ∨
               ∃v1341 s1.
                 Boolv T = RefPtr v1341 s1 ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1345 v1346.
                    vs1 = v1345::v1346 ∧
                    ((∃v1354. v1345 = Number v1354 ∧ Rabort Rtype_error = err) ∨
                     (∃v1355. v1345 = Word64 v1355 ∧ Rabort Rtype_error = err) ∨
                     (∃v1356 v1357. v1345 = Block v1356 v1357 ∧ Rabort Rtype_error = err) ∨
                     (∃v1358. v1345 = CodePtr v1358 ∧ Rabort Rtype_error = err) ∨
                     ∃v1359 s2.
                       v1345 = RefPtr v1359 s2 ∧
                       (v1346 = [] ∧
                        (FLOOKUP s.refs s1 = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v5.
                           FLOOKUP s.refs s1 = SOME v5 ∧
                           ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                            (∃v17 ws1.
                               v5 = ByteArray v17 ws1 ∧
                               (FLOOKUP s.refs s2 = NONE ∧ Rabort Rtype_error = err ∨
                                ∃v27.
                                  FLOOKUP s.refs s2 = SOME v27 ∧
                                  ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                   (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                   ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                            (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                            ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                        ∃v1363 v1364. v1346 = v1363::v1364 ∧ Rabort Rtype_error = err))))) ∨
           v64 = XorByte ∧
           ((∃v1376. Boolv T = Number v1376 ∧ Rabort Rtype_error = err) ∨
            (∃v1377. Boolv T = Word64 v1377 ∧ Rabort Rtype_error = err) ∨
            (∃v1378 v1379. Boolv T = Block v1378 v1379 ∧ Rabort Rtype_error = err) ∨
            (∃v1380. Boolv T = CodePtr v1380 ∧ Rabort Rtype_error = err) ∨
            ∃v1381 dst''.
              Boolv T = RefPtr v1381 dst'' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1385 v1386.
                 vs1 = v1385::v1386 ∧
                 ((∃v1394. v1385 = Number v1394 ∧ Rabort Rtype_error = err) ∨
                  (∃v1395. v1385 = Word64 v1395 ∧ Rabort Rtype_error = err) ∨
                  (∃v1396 v1397. v1385 = Block v1396 v1397 ∧ Rabort Rtype_error = err) ∨
                  (∃v1398. v1385 = CodePtr v1398 ∧ Rabort Rtype_error = err) ∨
                  ∃v1399 src'³'.
                    v1385 = RefPtr v1399 src'³' ∧
                    (v1386 = [] ∧
                     (FLOOKUP s.refs src'³' = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v5.
                        FLOOKUP s.refs src'³' = SOME v5 ∧
                        ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                         (∃v17 ws.
                            v5 = ByteArray v17 ws ∧
                            (FLOOKUP s.refs dst'' = NONE ∧ Rabort Rtype_error = err ∨
                             ∃v27.
                               FLOOKUP s.refs dst'' = SOME v27 ∧
                               ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                (∃fl ds. v27 = ByteArray fl ds ∧ xor_bytes ws ds = NONE ∧ Rabort Rtype_error = err) ∨
                                (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                         (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                         ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                     ∃v1403 v1404. v1386 = v1403::v1404 ∧ Rabort Rtype_error = err)))) ∨
           v64 = BoundsCheckArray ∧
           ((∃v12. Boolv T = Number v12 ∧ Rabort Rtype_error = err) ∨
            (∃v22. Boolv T = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃v23 v24. Boolv T = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃v25. Boolv T = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃v26 ptr.
              Boolv T = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v30 v31.
                 vs1 = v30::v31 ∧
                 ((∃i. v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v1.
                           FLOOKUP s.refs ptr = SOME v1 ∧
                           ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                            (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           v64 = BoundsCheckBit ∧
           ((∃v14. Boolv T = Number v14 ∧ Rabort Rtype_error = err) ∨
            (∃v22. Boolv T = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃v23 v24. Boolv T = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃v25. Boolv T = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃v26 ptr.
              Boolv T = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v30 v31.
                 vs1 = v30::v31 ∧
                 ((∃i. v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v1.
                           FLOOKUP s.refs ptr = SOME v1 ∧
                           ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                            (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           (∃v574.
              v64 = BoundsCheckByte v574 ∧
              ((∃v14. Boolv T = Number v14 ∧ Rabort Rtype_error = err) ∨
               (∃v22. Boolv T = Word64 v22 ∧ Rabort Rtype_error = err) ∨
               (∃v23 v24. Boolv T = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
               (∃v25. Boolv T = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
               ∃v26 ptr.
                 Boolv T = RefPtr v26 ptr ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v30 v31.
                    vs1 = v30::v31 ∧
                    ((∃i. v30 = Number i ∧
                          (v31 = [] ∧
                           (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v1.
                              FLOOKUP s.refs ptr = SOME v1 ∧
                              ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                               (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                               ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                           ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                     (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                     (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                     (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                     ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err)))) ∨
           (∃v575 v576. v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨
           v64 = UpdateCons ∧ Rabort Rtype_error = err ∨ v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨
           v64 = ConfigGC ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v1411 v1412.
              vs1 = v1411::v1412 ∧
              ((∃v1420.
                  v1411 = Number v1420 ∧
                  ((∃v1434 v1443 v1444. Boolv T = Number v1434 ∧ v1412 = v1443::v1444 ∧ Rabort Rtype_error = err) ∨
                   (∃v1435. Boolv T = Word64 v1435 ∧ Rabort Rtype_error = err) ∨
                   (∃v1436 v1437. Boolv T = Block v1436 v1437 ∧ Rabort Rtype_error = err) ∨
                   (∃v1438. Boolv T = CodePtr v1438 ∧ Rabort Rtype_error = err) ∨
                   ∃v1439 v1440. Boolv T = RefPtr v1439 v1440 ∧ Rabort Rtype_error = err)) ∨
               (∃v1421. v1411 = Word64 v1421 ∧ Rabort Rtype_error = err) ∨
               (∃v1422 v1423. v1411 = Block v1422 v1423 ∧ Rabort Rtype_error = err) ∨
               (∃v1424. v1411 = CodePtr v1424 ∧ Rabort Rtype_error = err) ∨
               ∃v1425 v1426. v1411 = RefPtr v1425 v1426 ∧ Rabort Rtype_error = err)))) ∨
       op = Install ∧ do_install (Boolv T::vs1) s = Rerr err ∨
       ∃v65.
         op = ThunkOp v65 ∧
         (case v65 of
            AllocThunk m =>
              if bad_thunk_update m (Boolv T) s.refs then
                case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (case vs1 of
                   [] =>
                     Rval
                       (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                        s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m (Boolv T)⟩)
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (λv' v31.
                 v_CASE (Boolv T) (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                   (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                   (λv44.
                      if v44 then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v' s.refs then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (λptr.
                           case v31 of
                             [] =>
                               (case FLOOKUP s.refs ptr of
                                  NONE => Rerr (Rabort Rtype_error)
                                | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v'⟩)
                                | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ForceThunk => Rerr (Rabort Rtype_error)) = Rerr err) ∧
      (v = Boolv T ∨ (∃n'⁶'. op = Label n'⁶' ∧ Rabort Rtype_error = err) ∨
       (∃n'⁷'.
          op = FFI n'⁷' ∧
          ((∃v81. v = Number v81 ∧ Rabort Rtype_error = err) ∨ (∃v82. v = Word64 v82 ∧ Rabort Rtype_error = err) ∨
           (∃v83 v84. v = Block v83 v84 ∧ Rabort Rtype_error = err) ∨
           (∃v85. v = CodePtr v85 ∧ Rabort Rtype_error = err) ∨
           ∃v86 cptr.
             v = RefPtr v86 cptr ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃v90 v91.
                vs1 = v90::v91 ∧
                ((∃v99. v90 = Number v99 ∧ Rabort Rtype_error = err) ∨
                 (∃v100. v90 = Word64 v100 ∧ Rabort Rtype_error = err) ∨
                 (∃v101 v102. v90 = Block v101 v102 ∧ Rabort Rtype_error = err) ∨
                 (∃v103. v90 = CodePtr v103 ∧ Rabort Rtype_error = err) ∨
                 ∃v104 ptr'¹¹'.
                   v90 = RefPtr v104 ptr'¹¹' ∧
                   (v91 = [] ∧
                    (FLOOKUP s.refs cptr = NONE ∧ Rabort Rtype_error = err ∨
                     ∃v5.
                       FLOOKUP s.refs cptr = SOME v5 ∧
                       ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                        (∃v17 l.
                           v5 = ByteArray v17 l ∧
                           (¬v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v27.
                              FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                              ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃v39 l'.
                                  v27 = ByteArray v39 l' ∧ (¬v39 ∨ Rabort Rtype_error = err) ∧
                                  (v39 ∨
                                   ∃outcome.
                                     call_FFI s.ffi (ExtCall n'⁷') l l' = FFI_final outcome ∧
                                     Rabort (Rffi_error outcome) = err)) ∨
                               (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err)) ∧
                           (v17 ∨ FLOOKUP s.refs ptr'¹¹' = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v27.
                              FLOOKUP s.refs ptr'¹¹' = SOME v27 ∧
                              ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃v39 ws. v27 = ByteArray v39 ws ∧ Rabort Rtype_error = err) ∨
                               (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                        (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                        ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                    ∃v108 v109. v91 = v108::v109 ∧ Rabort Rtype_error = err))))) ∨
       (∃v60.
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [v] = NONE ∧ Rabort Rtype_error = err ∨
           ∃v120 v121.
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [v; v120] = NONE ∧ Rabort Rtype_error = err ∨
              ∃witness v127.
                v121 = witness::v127 ∧
                ((∃j. v120 = Number j ∧
                      ((∃i'¹⁰'.
                          v = Number i'¹⁰' ∧
                          ((∃v176.
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                              Rabort Rtype_error = err) ∨
                           v60 = Add ∧ do_int_app Add (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Sub ∧ do_int_app Sub (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Div ∧ do_int_app Div (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Mod ∧ do_int_app Mod (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Less ∧ do_int_app Less (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = Greater ∧ do_int_app Greater (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                           Rabort Rtype_error = err ∨
                           (∃v177.
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'¹⁰'::Number j::witness::v127) = NONE ∧
                              Rabort Rtype_error = err) ∨
                           ∃smallop.
                             v60 = Smallnum smallop ∧
                             (v127 = [] ∧
                              (smallnum_witness_length s.refs witness = NONE ∧ Rabort Rtype_error = err ∨
                               ∃len.
                                 smallnum_witness_length s.refs witness = SOME len ∧
                                 bounded_smallnum_app (SOME len) smallop i'¹⁰' j = NONE ∧ Rabort Rtype_error = err) ∨
                              ∃v183 v184.
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'¹⁰'::Number j::witness::v183::v184) = NONE ∧
                                Rabort Rtype_error = err))) ∨
                       (∃v164.
                          v = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       (∃v165 v166.
                          v = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       (∃v167.
                          v = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = NONE ∧
                          Rabort Rtype_error = err) ∨
                       ∃v168 v169.
                         v = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = NONE ∧
                         Rabort Rtype_error = err)) ∨
                 (∃v143.
                    v120 = Word64 v143 ∧ do_int_app v60 (v::Word64 v143::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 (∃v144 v145.
                    v120 = Block v144 v145 ∧ do_int_app v60 (v::Block v144 v145::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 (∃v146.
                    v120 = CodePtr v146 ∧ do_int_app v60 (v::CodePtr v146::witness::v127) = NONE ∧
                    Rabort Rtype_error = err) ∨
                 ∃v147 v148.
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (v::RefPtr v147 v148::witness::v127) = NONE ∧
                   Rabort Rtype_error = err)))) ∨
       (∃wordop. op = WordOp wordop ∧ do_word_app wordop (v::vs1) = NONE ∧ Rabort Rtype_error = err) ∨
       (∃v62.
          op = BlockOp v62 ∧
          ((∃n''.
              v62 = ElemAt n'' ∧
              (vs1 = [] ∧
               ((∃v224. v = Number v224 ∧ Rabort Rtype_error = err) ∨
                (∃v225. v = Word64 v225 ∧ Rabort Rtype_error = err) ∨
                (∃tag'³' xs'³'. v = Block tag'³' xs'³' ∧ ¬(n'' < LENGTH xs'³') ∧ Rabort Rtype_error = err) ∨
                (∃v228. v = CodePtr v228 ∧ Rabort Rtype_error = err) ∨
                ∃v229 ptr'.
                  v = RefPtr v229 ptr' ∧
                  (FLOOKUP s.refs ptr' = NONE ∧ Rabort Rtype_error = err ∨
                   ∃v1.
                     FLOOKUP s.refs ptr' = SOME v1 ∧
                     ((∃xs. v1 = ValueArray xs ∧ ¬(n'' < LENGTH xs) ∧ Rabort Rtype_error = err) ∨
                      (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                      (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                      ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
               ∃v215 v216. vs1 = v215::v216 ∧ Rabort Rtype_error = err)) ∨
           (∃n'⁵' l'.
              v62 = TagLenEq n'⁵' l' ∧
              ((∃v242. v = Number v242 ∧ Rabort Rtype_error = err) ∨
               (∃v243. v = Word64 v243 ∧ Rabort Rtype_error = err) ∨
               (∃tag'⁹' xs'⁷' v251 v252. v = Block tag'⁹' xs'⁷' ∧ vs1 = v251::v252 ∧ Rabort Rtype_error = err) ∨
               (∃v246. v = CodePtr v246 ∧ Rabort Rtype_error = err) ∨
               ∃v247 v248. v = RefPtr v247 v248 ∧ Rabort Rtype_error = err)) ∨
           (∃l. v62 = LenEq l ∧
                ((∃v264. v = Number v264 ∧ Rabort Rtype_error = err) ∨
                 (∃v265. v = Word64 v265 ∧ Rabort Rtype_error = err) ∨
                 (∃tag'⁸' xs'⁶' v273 v274. v = Block tag'⁸' xs'⁶' ∧ vs1 = v273::v274 ∧ Rabort Rtype_error = err) ∨
                 (∃v268. v = CodePtr v268 ∧ Rabort Rtype_error = err) ∨
                 ∃v269 v270. v = RefPtr v269 v270 ∧ Rabort Rtype_error = err)) ∨
           (∃n'⁴'.
              v62 = TagEq n'⁴' ∧
              ((∃v286. v = Number v286 ∧ Rabort Rtype_error = err) ∨
               (∃v287. v = Word64 v287 ∧ Rabort Rtype_error = err) ∨
               (∃tag'⁷' xs'⁵' v295 v296. v = Block tag'⁷' xs'⁵' ∧ vs1 = v295::v296 ∧ Rabort Rtype_error = err) ∨
               (∃v290. v = CodePtr v290 ∧ Rabort Rtype_error = err) ∨
               ∃v291 v292. v = RefPtr v291 v292 ∧ Rabort Rtype_error = err)) ∨
           v62 = LengthBlock ∧
           ((∃v308. v = Number v308 ∧ Rabort Rtype_error = err) ∨ (∃v309. v = Word64 v309 ∧ Rabort Rtype_error = err) ∨
            (∃tag'⁴' xs'⁴' v317 v318. v = Block tag'⁴' xs'⁴' ∧ vs1 = v317::v318 ∧ Rabort Rtype_error = err) ∨
            (∃v312. v = CodePtr v312 ∧ Rabort Rtype_error = err) ∨
            ∃v313 v314. v = RefPtr v313 v314 ∧ Rabort Rtype_error = err) ∨
           (∃test.
              v62 = BoolTest test ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v2 l.
                 vs1 = v2::l ∧
                 ((v2 = Boolv T ∨ v2 = Boolv F) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                  ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                 (v2 ≠ Boolv T ∧ v2 ≠ Boolv F ∨ ∃v329 v330. l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
           v62 = BoolNot ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨ ∃v337 v338. vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨
           v62 = BoundsCheckBlock ∧
           ((∃v11. v = Number v11 ∧ Rabort Rtype_error = err) ∨ (∃v12. v = Word64 v12 ∧ Rabort Rtype_error = err) ∨
            (∃tag ys.
               v = Block tag ys ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v20 v21.
                  vs1 = v20::v21 ∧
                  ((∃i v38 v39. v20 = Number i ∧ v21 = v38::v39 ∧ Rabort Rtype_error = err) ∨
                   (∃v30. v20 = Word64 v30 ∧ Rabort Rtype_error = err) ∨
                   (∃v31 v32. v20 = Block v31 v32 ∧ Rabort Rtype_error = err) ∨
                   (∃v33. v20 = CodePtr v33 ∧ Rabort Rtype_error = err) ∨
                   ∃v34 v35. v20 = RefPtr v34 v35 ∧ Rabort Rtype_error = err))) ∨
            (∃v15. v = CodePtr v15 ∧ Rabort Rtype_error = err) ∨ ∃v16 v17. v = RefPtr v16 v17 ∧ Rabort Rtype_error = err) ∨
           (∃tag'.
              v62 = ConsExtend tag' ∧
              ((∃v359. v = Number v359 ∧ Rabort Rtype_error = err) ∨
               (∃v360. v = Word64 v360 ∧ Rabort Rtype_error = err) ∨
               (∃v361 xs'.
                  v = Block v361 xs' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v370 v371.
                     vs1 = v370::v371 ∧
                     (v371 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v376 v377.
                        v371 = v376::v377 ∧
                        (v377 = [] ∧ Rabort Rtype_error = err ∨
                         ∃v382 xs.
                           v377 = v382::xs ∧
                           ((∃tot.
                               v382 = Number tot ∧
                               ((∃len.
                                   v376 = Number len ∧
                                   ((∃lower.
                                       v370 = Number lower ∧
                                       (lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨ tot = 0 ∨
                                        tot ≠ &LENGTH xs + len) ∧ Rabort Rtype_error = err) ∨
                                    (∃v441. v370 = Word64 v441 ∧ Rabort Rtype_error = err) ∨
                                    (∃v442 v443. v370 = Block v442 v443 ∧ Rabort Rtype_error = err) ∨
                                    (∃v444. v370 = CodePtr v444 ∧ Rabort Rtype_error = err) ∨
                                    ∃v445 v446. v370 = RefPtr v445 v446 ∧ Rabort Rtype_error = err)) ∨
                                (∃v420. v376 = Word64 v420 ∧ Rabort Rtype_error = err) ∨
                                (∃v421 v422. v376 = Block v421 v422 ∧ Rabort Rtype_error = err) ∨
                                (∃v423. v376 = CodePtr v423 ∧ Rabort Rtype_error = err) ∨
                                ∃v424 v425. v376 = RefPtr v424 v425 ∧ Rabort Rtype_error = err)) ∨
                            (∃v399. v382 = Word64 v399 ∧ Rabort Rtype_error = err) ∨
                            (∃v400 v401. v382 = Block v400 v401 ∧ Rabort Rtype_error = err) ∨
                            (∃v402. v382 = CodePtr v402 ∧ Rabort Rtype_error = err) ∨
                            ∃v403 v404. v382 = RefPtr v403 v404 ∧ Rabort Rtype_error = err))))) ∨
               (∃v363. v = CodePtr v363 ∧ Rabort Rtype_error = err) ∨
               ∃v364 v365. v = RefPtr v364 v365 ∧ Rabort Rtype_error = err)) ∨
           (∃n'³'.
              v62 = FromList n'³' ∧
              (vs1 = [] ∧ v_to_list v = NONE ∧ Rabort Rtype_error = err ∨
               ∃v453 v454. vs1 = v453::v454 ∧ Rabort Rtype_error = err)) ∨
           v62 = ListAppend ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2 v462.
              vs1 = x2::v462 ∧
              (v462 = [] ∧
               (v_to_list v = NONE ∧ Rabort Rtype_error = err ∨
                ∃xs. v_to_list v = SOME xs ∧ v_to_list x2 = NONE ∧ Rabort Rtype_error = err) ∨
               ∃v465 v466. v462 = v465::v466 ∧ Rabort Rtype_error = err)) ∨
           (∃v206. v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨
           v62 = Equal ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2'' v474.
              vs1 = x2''::v474 ∧
              (v474 = [] ∧ do_cmp s.refs v x2'' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v477 v478. v474 = v477::v478 ∧ Rabort Rtype_error = err)) ∨
           v62 = PolyCompare ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2' v486.
              vs1 = x2'::v486 ∧
              (v486 = [] ∧ do_cmp s.refs v x2' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v489 v490. v486 = v489::v490 ∧ Rabort Rtype_error = err)) ∨
           v62 = PtrEqual ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃x2'³' v498.
              vs1 = x2'³'::v498 ∧
              (v498 = [] ∧ do_cmp s.refs v x2'³' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃v501 v502. v498 = v501::v502 ∧ Rabort Rtype_error = err)) ∨
           (∃v207.
              v62 = EqualConst v207 ∧
              (vs1 = [] ∧
               ((∃v6 v23. v207 = Con v6 v23 ∧ Rabort Rtype_error = err) ∨
                (∃i. v207 = Int i ∧
                     ((∃v8. v = Word64 v8 ∧ Rabort Rtype_error = err) ∨
                      (∃v9 v10. v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                      (∃v11. v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                      ∃v12 v13. v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
                (∃i''.
                   v207 = Str i'' ∧
                   ((∃v8. v = Number v8 ∧ Rabort Rtype_error = err) ∨ (∃v9. v = Word64 v9 ∧ Rabort Rtype_error = err) ∨
                    (∃v10 v11. v = Block v10 v11 ∧ Rabort Rtype_error = err) ∨
                    (∃v14. v = CodePtr v14 ∧ Rabort Rtype_error = err) ∨
                    ∃v22 p.
                      v = RefPtr v22 p ∧
                      (FLOOKUP s.refs p = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs p = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃l. v1 = ByteArray F l ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                ∃i'.
                  v207 = W64 i' ∧
                  ((∃v7. v = Number v7 ∧ Rabort Rtype_error = err) ∨
                   (∃v9 v10. v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                   (∃v11. v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                   ∃v12 v13. v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
               ∃v509 v510. vs1 = v509::v510 ∧ Rabort Rtype_error = err)) ∨
           ∃parts. v62 = Build parts ∧ Rabort Rtype_error = err)) ∨
       (∃v63.
          op = GlobOp v63 ∧
          (vs1 = [] ∧
           ((∃v529.
               v63 = Global v529 ∧
               ((∃i. v = Number i ∧
                     (i < 0 ∧ Rabort Rtype_error = err ∨
                      ¬(i < 0) ∧
                      (get_global (Num i + num_added_globals) s.globals = NONE ∧ Rabort Rtype_error = err ∨
                       get_global (Num i + num_added_globals) s.globals = SOME NONE ∧ Rabort Rtype_error = err))) ∨
                (∃v539. v = Word64 v539 ∧ Rabort Rtype_error = err) ∨
                (∃v540 v541. v = Block v540 v541 ∧ Rabort Rtype_error = err) ∨
                (∃v542. v = CodePtr v542 ∧ Rabort Rtype_error = err) ∨
                ∃v543 v544. v = RefPtr v543 v544 ∧ Rabort Rtype_error = err)) ∨
            (∃n'. v63 = SetGlobal n' ∧ get_global n' s.globals = NONE ∧ Rabort Rtype_error = err) ∨
            v63 = AllocGlobal ∧
            ((∃i'. v = Number i' ∧ i' < 0 ∧ Rabort Rtype_error = err) ∨
             (∃v553. v = Word64 v553 ∧ Rabort Rtype_error = err) ∨
             (∃v554 v555. v = Block v554 v555 ∧ Rabort Rtype_error = err) ∨
             (∃v556. v = CodePtr v556 ∧ Rabort Rtype_error = err) ∨
             ∃v557 v558. v = RefPtr v557 v558 ∧ Rabort Rtype_error = err) ∨
            v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨ v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err) ∨
           ∃v525 v526. vs1 = v525::v526 ∧ Rabort Rtype_error = err)) ∨
       (∃v64.
          op = MemOp v64 ∧
          (v64 = Update ∧
           ((∃v588. v = Number v588 ∧ Rabort Rtype_error = err) ∨ (∃v589. v = Word64 v589 ∧ Rabort Rtype_error = err) ∨
            (∃v590 v591. v = Block v590 v591 ∧ Rabort Rtype_error = err) ∨
            (∃v592. v = CodePtr v592 ∧ Rabort Rtype_error = err) ∨
            ∃v593 ptr'¹⁰'.
              v = RefPtr v593 ptr'¹⁰' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v597 v598.
                 vs1 = v597::v598 ∧
                 (v598 = [] ∧ Rabort Rtype_error = err ∨
                  ∃x v602.
                    v598 = x::v602 ∧
                    ((∃i'⁹'.
                        v597 = Number i'⁹' ∧
                        (v602 = [] ∧
                         (FLOOKUP s.refs ptr'¹⁰' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v1.
                            FLOOKUP s.refs ptr'¹⁰' = SOME v1 ∧
                            ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'⁹') ∨ ¬(i'⁹' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                             (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                             (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                             ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                         ∃v619 v620. v602 = v619::v620 ∧ Rabort Rtype_error = err)) ∨
                     (∃v611. v597 = Word64 v611 ∧ Rabort Rtype_error = err) ∨
                     (∃v612 v613. v597 = Block v612 v613 ∧ Rabort Rtype_error = err) ∨
                     (∃v614. v597 = CodePtr v614 ∧ Rabort Rtype_error = err) ∨
                     ∃v615 v616. v597 = RefPtr v615 v616 ∧ Rabort Rtype_error = err)))) ∨
           v64 = El ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v627 v628.
              vs1 = v627::v628 ∧
              ((∃i''.
                  v627 = Number i'' ∧
                  (v628 = [] ∧
                   ((∃v654. v = Number v654 ∧ Rabort Rtype_error = err) ∨
                    (∃v655. v = Word64 v655 ∧ Rabort Rtype_error = err) ∨
                    (∃tag'' xs''.
                       v = Block tag'' xs'' ∧ (¬(0 ≤ i'') ∨ ¬(Num i'' < LENGTH xs'')) ∧ Rabort Rtype_error = err) ∨
                    (∃v658. v = CodePtr v658 ∧ Rabort Rtype_error = err) ∨
                    ∃v659 ptr.
                      v = RefPtr v659 ptr ∧
                      (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr = SOME v1 ∧
                         ((∃xs. v1 = ValueArray xs ∧ (¬(0 ≤ i'') ∨ ¬(i'' < &LENGTH xs)) ∧ Rabort Rtype_error = err) ∨
                          (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                   ∃v645 v646. v628 = v645::v646 ∧ Rabort Rtype_error = err)) ∨
               (∃v637. v627 = Word64 v637 ∧ Rabort Rtype_error = err) ∨
               (∃v638 v639. v627 = Block v638 v639 ∧ Rabort Rtype_error = err) ∨
               (∃v640. v627 = CodePtr v640 ∧ Rabort Rtype_error = err) ∨
               ∃v641 v642. v627 = RefPtr v641 v642 ∧ Rabort Rtype_error = err)) ∨
           v64 = Length ∧
           ((∃v672. v = Number v672 ∧ Rabort Rtype_error = err) ∨ (∃v673. v = Word64 v673 ∧ Rabort Rtype_error = err) ∨
            (∃v674 v675. v = Block v674 v675 ∧ Rabort Rtype_error = err) ∨
            (∃v676. v = CodePtr v676 ∧ Rabort Rtype_error = err) ∨
            ∃v677 ptr''.
              v = RefPtr v677 ptr'' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'' = SOME v1 ∧
                  ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v681 v682. vs1 = v681::v682 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByte ∧
           ((∃v694. v = Number v694 ∧ Rabort Rtype_error = err) ∨ (∃v695. v = Word64 v695 ∧ Rabort Rtype_error = err) ∨
            (∃v696 v697. v = Block v696 v697 ∧ Rabort Rtype_error = err) ∨
            (∃v698. v = CodePtr v698 ∧ Rabort Rtype_error = err) ∨
            ∃v699 ptr'³'.
              v = RefPtr v699 ptr'³' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'³' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'³' = SOME v1 ∧
                  ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v703 v704. vs1 = v703::v704 ∧ Rabort Rtype_error = err)) ∨
           (∃v568.
              v64 = RefByte v568 ∧
              (v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v711 v712.
                  vs1 = v711::v712 ∧
                  ((∃b. v711 = Number b ∧
                        ((∃i'³'.
                            v = Number i'³' ∧
                            (v712 = [] ∧ Rabort Rtype_error = err ∨
                             ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err)) ∨
                         (∃v735. v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃v736 v737. v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃v738. v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃v739 v740. v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)) ∨
               ¬v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v711 v712.
                  vs1 = v711::v712 ∧
                  ((∃b. v711 = Number b ∧
                        ((∃i'³'.
                            v = Number i'³' ∧
                            ((∃w. (0 ≤ i'³' ∧ b = &w2n w) ∧ ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err) ∨
                             (∀w. ¬(0 ≤ i'³') ∨ b ≠ &w2n w) ∧
                             (v712 = [] ∧ Rabort Rtype_error = err ∨
                              ∃v743 v744. v712 = v743::v744 ∧ Rabort Rtype_error = err))) ∨
                         (∃v735. v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃v736 v737. v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃v738. v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃v739 v740. v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃v721. v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃v722 v723. v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃v724. v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃v725 v726. v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)))) ∨
           v64 = RefArray ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v' v752.
              vs1 = v'::v752 ∧
              ((∃i'⁴'.
                  v = Number i'⁴' ∧
                  (0 ≤ i'⁴' ∧ (∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err) ∨
                   ¬(0 ≤ i'⁴') ∧
                   (v752 = [] ∧ Rabort Rtype_error = err ∨ ∃v769 v770. v752 = v769::v770 ∧ Rabort Rtype_error = err))) ∨
               (∃v761. v = Word64 v761 ∧ Rabort Rtype_error = err) ∨
               (∃v762 v763. v = Block v762 v763 ∧ Rabort Rtype_error = err) ∨
               (∃v764. v = CodePtr v764 ∧ Rabort Rtype_error = err) ∨
               ∃v765 v766. v = RefPtr v765 v766 ∧ Rabort Rtype_error = err)) ∨
           (∃neq.
              v64 = ScanByte neq ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v777 v778.
                 vs1 = v777::v778 ∧
                 (v778 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v781 v782.
                    v778 = v781::v782 ∧
                    (v782 = [] ∧ Rabort Rtype_error = err ∨
                     ∃v785 v786.
                       v782 = v785::v786 ∧
                       ((∃v794. v785 = Number v794 ∧ Rabort Rtype_error = err) ∨
                        (∃v795. v785 = Word64 v795 ∧ Rabort Rtype_error = err) ∨
                        (∃v796 v797. v785 = Block v796 v797 ∧ Rabort Rtype_error = err) ∨
                        (∃v798. v785 = CodePtr v798 ∧ Rabort Rtype_error = err) ∨
                        ∃v799 ptr'⁴'.
                          v785 = RefPtr v799 ptr'⁴' ∧
                          ((∃b'.
                              v781 = Number b' ∧
                              ((∃end.
                                  v777 = Number end ∧
                                  ((∃start.
                                      v = Number start ∧
                                      (v786 = [] ∧
                                       (FLOOKUP s.refs ptr'⁴' = NONE ∧ Rabort Rtype_error = err ∨
                                        ∃v1.
                                          FLOOKUP s.refs ptr'⁴' = SOME v1 ∧
                                          ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                           (∃v13 ws.
                                              v1 = ByteArray v13 ws ∧
                                              (¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws) ∨
                                               ¬(0 ≤ b') ∨ ¬(b' < 256)) ∧ Rabort Rtype_error = err) ∨
                                           (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                           ∃v17 v18 v19 v20 v21.
                                             v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                                       ∃v845 v846. v786 = v845::v846 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v837. v = Word64 v837 ∧ Rabort Rtype_error = err) ∨
                                   (∃v838 v839. v = Block v838 v839 ∧ Rabort Rtype_error = err) ∨
                                   (∃v840. v = CodePtr v840 ∧ Rabort Rtype_error = err) ∨
                                   ∃v841 v842. v = RefPtr v841 v842 ∧ Rabort Rtype_error = err)) ∨
                               (∃v823. v777 = Word64 v823 ∧ Rabort Rtype_error = err) ∨
                               (∃v824 v825. v777 = Block v824 v825 ∧ Rabort Rtype_error = err) ∨
                               (∃v826. v777 = CodePtr v826 ∧ Rabort Rtype_error = err) ∨
                               ∃v827 v828. v777 = RefPtr v827 v828 ∧ Rabort Rtype_error = err)) ∨
                           (∃v809. v781 = Word64 v809 ∧ Rabort Rtype_error = err) ∨
                           (∃v810 v811. v781 = Block v810 v811 ∧ Rabort Rtype_error = err) ∨
                           (∃v812. v781 = CodePtr v812 ∧ Rabort Rtype_error = err) ∨
                           ∃v813 v814. v781 = RefPtr v813 v814 ∧ Rabort Rtype_error = err)))))) ∨
           v64 = DerefByte ∧
           ((∃v858. v = Number v858 ∧ Rabort Rtype_error = err) ∨ (∃v859. v = Word64 v859 ∧ Rabort Rtype_error = err) ∨
            (∃v860 v861. v = Block v860 v861 ∧ Rabort Rtype_error = err) ∨
            (∃v862. v = CodePtr v862 ∧ Rabort Rtype_error = err) ∨
            ∃v863 ptr'⁵'.
              v = RefPtr v863 ptr'⁵' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v867 v868.
                 vs1 = v867::v868 ∧
                 ((∃i'⁵'.
                     v867 = Number i'⁵' ∧
                     (v868 = [] ∧
                      (FLOOKUP s.refs ptr'⁵' = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr'⁵' = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃v13 ws.
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &LENGTH ws)) ∧ Rabort Rtype_error = err) ∨
                          (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v885 v886. v868 = v885::v886 ∧ Rabort Rtype_error = err)) ∨
                  (∃v877. v867 = Word64 v877 ∧ Rabort Rtype_error = err) ∨
                  (∃v878 v879. v867 = Block v878 v879 ∧ Rabort Rtype_error = err) ∨
                  (∃v880. v867 = CodePtr v880 ∧ Rabort Rtype_error = err) ∨
                  ∃v881 v882. v867 = RefPtr v881 v882 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateByte ∧
           ((∃v898. v = Number v898 ∧ Rabort Rtype_error = err) ∨ (∃v899. v = Word64 v899 ∧ Rabort Rtype_error = err) ∨
            (∃v900 v901. v = Block v900 v901 ∧ Rabort Rtype_error = err) ∨
            (∃v902. v = CodePtr v902 ∧ Rabort Rtype_error = err) ∨
            ∃v903 ptr'⁶'.
              v = RefPtr v903 ptr'⁶' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v907 v908.
                 vs1 = v907::v908 ∧
                 (v908 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v911 v912.
                    v908 = v911::v912 ∧
                    ((∃b''.
                        v911 = Number b'' ∧
                        ((∃i'⁶'.
                            v907 = Number i'⁶' ∧
                            (v912 = [] ∧
                             (FLOOKUP s.refs ptr'⁶' = NONE ∧ Rabort Rtype_error = err ∨
                              ∃v1.
                                FLOOKUP s.refs ptr'⁶' = SOME v1 ∧
                                ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                 (∃f bs.
                                    v1 = ByteArray f bs ∧ (∀w. ¬(0 ≤ i'⁶') ∨ ¬(i'⁶' < &LENGTH bs) ∨ b'' ≠ &w2n w) ∧
                                    Rabort Rtype_error = err) ∨
                                 (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                 ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                             ∃v943 v944. v912 = v943::v944 ∧ Rabort Rtype_error = err)) ∨
                         (∃v935. v907 = Word64 v935 ∧ Rabort Rtype_error = err) ∨
                         (∃v936 v937. v907 = Block v936 v937 ∧ Rabort Rtype_error = err) ∨
                         (∃v938. v907 = CodePtr v938 ∧ Rabort Rtype_error = err) ∨
                         ∃v939 v940. v907 = RefPtr v939 v940 ∧ Rabort Rtype_error = err)) ∨
                     (∃v921. v911 = Word64 v921 ∧ Rabort Rtype_error = err) ∨
                     (∃v922 v923. v911 = Block v922 v923 ∧ Rabort Rtype_error = err) ∨
                     (∃v924. v911 = CodePtr v924 ∧ Rabort Rtype_error = err) ∨
                     ∃v925 v926. v911 = RefPtr v925 v926 ∧ Rabort Rtype_error = err)))) ∨
           v64 = DerefBit ∧
           ((∃v956. v = Number v956 ∧ Rabort Rtype_error = err) ∨ (∃v957. v = Word64 v957 ∧ Rabort Rtype_error = err) ∨
            (∃v958 v959. v = Block v958 v959 ∧ Rabort Rtype_error = err) ∨
            (∃v960. v = CodePtr v960 ∧ Rabort Rtype_error = err) ∨
            ∃v961 ptr'⁷'.
              v = RefPtr v961 ptr'⁷' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v965 v966.
                 vs1 = v965::v966 ∧
                 ((∃i'⁷'.
                     v965 = Number i'⁷' ∧
                     (v966 = [] ∧
                      (FLOOKUP s.refs ptr'⁷' = NONE ∧ Rabort Rtype_error = err ∨
                       ∃v1.
                         FLOOKUP s.refs ptr'⁷' = SOME v1 ∧
                         ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃v13 ws.
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'⁷') ∨ ¬(i'⁷' < &(8 * LENGTH ws))) ∧
                             Rabort Rtype_error = err) ∨ (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃v983 v984. v966 = v983::v984 ∧ Rabort Rtype_error = err)) ∨
                  (∃v975. v965 = Word64 v975 ∧ Rabort Rtype_error = err) ∨
                  (∃v976 v977. v965 = Block v976 v977 ∧ Rabort Rtype_error = err) ∨
                  (∃v978. v965 = CodePtr v978 ∧ Rabort Rtype_error = err) ∨
                  ∃v979 v980. v965 = RefPtr v979 v980 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateBit ∧
           ((∃v996. v = Number v996 ∧ Rabort Rtype_error = err) ∨ (∃v997. v = Word64 v997 ∧ Rabort Rtype_error = err) ∨
            (∃v998 v999. v = Block v998 v999 ∧ Rabort Rtype_error = err) ∨
            (∃v1000. v = CodePtr v1000 ∧ Rabort Rtype_error = err) ∨
            ∃v1001 ptr'⁸'.
              v = RefPtr v1001 ptr'⁸' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1005 v1006.
                 vs1 = v1005::v1006 ∧
                 (v1006 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v'' v1010.
                    v1006 = v''::v1010 ∧
                    ((∃i'⁸'.
                        v1005 = Number i'⁸' ∧
                        (v1010 = [] ∧
                         (FLOOKUP s.refs ptr'⁸' = NONE ∧ Rabort Rtype_error = err ∨
                          ∃v2.
                            FLOOKUP s.refs ptr'⁸' = SOME v2 ∧
                            ((∃v13. v2 = ValueArray v13 ∧ Rabort Rtype_error = err) ∨
                             (∃f bs.
                                v2 = ByteArray f bs ∧
                                (¬(0 ≤ i'⁸') ∨ ¬(i'⁸' < &(8 * LENGTH bs)) ∨ v'' ≠ Boolv T ∧ v'' ≠ Boolv F) ∧
                                Rabort Rtype_error = err) ∨ (∃v16 v17. v2 = Thunk v16 v17 ∧ Rabort Rtype_error = err) ∨
                             ∃v18 v19 v20 v21 v22. v2 = MutBlock v18 v19 v20 v21 v22 ∧ Rabort Rtype_error = err)) ∨
                         ∃v1027 v1028. v1010 = v1027::v1028 ∧ Rabort Rtype_error = err)) ∨
                     (∃v1019. v1005 = Word64 v1019 ∧ Rabort Rtype_error = err) ∨
                     (∃v1020 v1021. v1005 = Block v1020 v1021 ∧ Rabort Rtype_error = err) ∨
                     (∃v1022. v1005 = CodePtr v1022 ∧ Rabort Rtype_error = err) ∨
                     ∃v1023 v1024. v1005 = RefPtr v1023 v1024 ∧ Rabort Rtype_error = err)))) ∨
           v64 = ConcatByteVec ∧
           (vs1 = [] ∧
            (some wss. ∃ps.
               v_to_list v = SOME (MAP (RefPtr T) ps) ∧ MAP (FLOOKUP s.refs) ps = MAP (SOME ∘ ByteArray T) wss) = NONE ∧
            Rabort Rtype_error = err ∨ ∃v1035 v1036. vs1 = v1035::v1036 ∧ Rabort Rtype_error = err) ∨
           (∃v570.
              v64 = CopyWord v570 ∧
              (v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v1043 v1044.
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1047 v1048.
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃len''.
                          v1047 = Number len'' ∧
                          ((∃srcoff'.
                              v1043 = Number srcoff' ∧
                              ((∃v1088. v = Number v1088 ∧ Rabort Rtype_error = err) ∨
                               (∃v1089. v = Word64 v1089 ∧ Rabort Rtype_error = err) ∨
                               (∃tag'⁶' ws'.
                                  v = Block tag'⁶' ws' ∧ copy_array (ws',srcoff') len'' NONE = NONE ∧
                                  Rabort Rtype_error = err) ∨ (∃v1092. v = CodePtr v1092 ∧ Rabort Rtype_error = err) ∨
                               ∃v1093 src'.
                                 v = RefPtr v1093 src' ∧
                                 (FLOOKUP s.refs src' = NONE ∧ Rabort Rtype_error = err ∨
                                  ∃v1.
                                    FLOOKUP s.refs src' = SOME v1 ∧
                                    ((∃ws.
                                        v1 = ValueArray ws ∧ copy_array (ws,srcoff') len'' NONE = NONE ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                     (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                           (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃v1051 v1052.
                        v1048 = v1051::v1052 ∧
                        ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃v1107 dst.
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v1111 v1112.
                              v1052 = v1111::v1112 ∧
                              ((∃dstoff.
                                  v1111 = Number dstoff ∧
                                  ((∃len'.
                                      v1047 = Number len' ∧
                                      ((∃srcoff.
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧ Rabort Rtype_error = err ∨
                                           ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))) ∨
               ¬v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃v1043 v1044.
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1047 v1048.
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃len''.
                          v1047 = Number len'' ∧
                          ((∃srcoff'. v1043 = Number srcoff' ∧ Rabort Rtype_error = err) ∨
                           (∃v1075. v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃v1076 v1077. v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃v1078. v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃v1079 v1080. v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃v1061. v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃v1062 v1063. v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃v1064. v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃v1065 v1066. v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃v1051 v1052.
                        v1048 = v1051::v1052 ∧
                        ((∃v1102. v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃v1103. v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃v1104 v1105. v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃v1106. v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃v1107 dst.
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃v1111 v1112.
                              v1052 = v1111::v1112 ∧
                              ((∃dstoff.
                                  v1111 = Number dstoff ∧
                                  ((∃len'.
                                      v1047 = Number len' ∧
                                      ((∃srcoff.
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧
                                           ((∃v1166. v = Number v1166 ∧ Rabort Rtype_error = err) ∨
                                            (∃v1167. v = Word64 v1167 ∧ Rabort Rtype_error = err) ∨
                                            (∃tag'⁵' ws.
                                               v = Block tag'⁵' ws ∧
                                               (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                ∃v1.
                                                  FLOOKUP s.refs dst = SOME v1 ∧
                                                  ((∃ds.
                                                      v1 = ValueArray ds ∧
                                                      copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                      Rabort Rtype_error = err) ∨
                                                   (∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                                   ∃v17 v18 v19 v20 v21.
                                                     v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                                            (∃v1170. v = CodePtr v1170 ∧ Rabort Rtype_error = err) ∨
                                            ∃v1171 src.
                                              v = RefPtr v1171 src ∧
                                              (FLOOKUP s.refs src = NONE ∧ Rabort Rtype_error = err ∨
                                               ∃v5.
                                                 FLOOKUP s.refs src = SOME v5 ∧
                                                 ((∃ws.
                                                     v5 = ValueArray ws ∧
                                                     (FLOOKUP s.refs dst = NONE ∧ Rabort Rtype_error = err ∨
                                                      ∃v27.
                                                        FLOOKUP s.refs dst = SOME v27 ∧
                                                        ((∃ds.
                                                            v27 = ValueArray ds ∧
                                                            copy_array (ws,srcoff) len' (SOME (ds,dstoff)) = NONE ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃v39 v40. v27 = ByteArray v39 v40 ∧ Rabort Rtype_error = err) ∨
                                                         (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃v43 v44 v45 v46 v47.
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃v17 v18. v5 = ByteArray v17 v18 ∧ Rabort Rtype_error = err) ∨
                                                  (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃v21 v22 v23 v24 v25.
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err))) ∨
                                           ∃v1157 v1158. v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃v1149. v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1150 v1151. v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃v1152. v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃v1153 v1154. v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃v1135. v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1136 v1137. v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃v1138. v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃v1139 v1140. v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃v1121. v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃v1122 v1123. v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃v1124. v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃v1125 v1126. v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))))) ∨
           (∃v571.
              v64 = CopyByte v571 ∧
              (v571 ∧
               ((∃v1184. v = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃v1185. v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃v1186 v1187. v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃v1188. v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃v1189 src''.
                  v = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1193 v1194.
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v1197 v1198.
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃len'⁴'.
                             v1197 = Number len'⁴' ∧
                             ((∃srcoff'³'.
                                 v1193 = Number srcoff'³' ∧
                                 (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                  ∃v1.
                                    FLOOKUP s.refs src'' = SOME v1 ∧
                                    ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                     (∃v13 ws.
                                        v1 = ByteArray v13 ws ∧ copy_array (ws,srcoff'³') len'⁴' NONE = NONE ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                              (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃v1201 v1202.
                           v1198 = v1201::v1202 ∧
                           ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃v1243 dst'.
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃v1247 v1248.
                                 v1202 = v1247::v1248 ∧
                                 ((∃dstoff'.
                                     v1247 = Number dstoff' ∧
                                     ((∃len'³'.
                                         v1197 = Number len'³' ∧
                                         ((∃srcoff''.
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧ Rabort Rtype_error = err ∨
                                              ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))) ∨
               ¬v571 ∧
               ((∃v1184. v = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃v1185. v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃v1186 v1187. v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃v1188. v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃v1189 src''.
                  v = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃v1193 v1194.
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃v1197 v1198.
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃len'⁴'.
                             v1197 = Number len'⁴' ∧
                             ((∃srcoff'³'. v1193 = Number srcoff'³' ∧ Rabort Rtype_error = err) ∨
                              (∃v1225. v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃v1226 v1227. v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃v1228. v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃v1229 v1230. v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃v1211. v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃v1212 v1213. v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃v1214. v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃v1215 v1216. v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃v1201 v1202.
                           v1198 = v1201::v1202 ∧
                           ((∃v1238. v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃v1239. v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃v1240 v1241. v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃v1242. v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃v1243 dst'.
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃v1247 v1248.
                                 v1202 = v1247::v1248 ∧
                                 ((∃dstoff'.
                                     v1247 = Number dstoff' ∧
                                     ((∃len'³'.
                                         v1197 = Number len'³' ∧
                                         ((∃srcoff''.
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧
                                              (FLOOKUP s.refs src'' = NONE ∧ Rabort Rtype_error = err ∨
                                               ∃v5.
                                                 FLOOKUP s.refs src'' = SOME v5 ∧
                                                 ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                                                  (∃v17 ws.
                                                     v5 = ByteArray v17 ws ∧
                                                     (FLOOKUP s.refs dst' = NONE ∧ Rabort Rtype_error = err ∨
                                                      ∃v27.
                                                        FLOOKUP s.refs dst' = SOME v27 ∧
                                                        ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                                         (∃fl ds.
                                                            v27 = ByteArray fl ds ∧
                                                            copy_array (ws,srcoff'') len'³' (SOME (ds,dstoff')) = NONE ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃v43 v44 v45 v46 v47.
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃v21 v22 v23 v24 v25.
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                                              ∃v1293 v1294. v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃v1285. v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1286 v1287. v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃v1288. v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃v1289 v1290. v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃v1271. v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1272 v1273. v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃v1274. v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃v1275 v1276. v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃v1257. v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1258 v1259. v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃v1260. v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃v1261 v1262. v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))))) ∨
           v64 = FromListByte ∧
           (vs1 = [] ∧ (some ns. v_to_list v = SOME (MAP (Number ∘ $&) ns) ∧ EVERY (λn. n < 256) ns) = NONE ∧
            Rabort Rtype_error = err ∨ ∃v1301 v1302. vs1 = v1301::v1302 ∧ Rabort Rtype_error = err) ∨
           v64 = ToListByte ∧
           ((∃v1314. v = Number v1314 ∧ Rabort Rtype_error = err) ∨
            (∃v1315. v = Word64 v1315 ∧ Rabort Rtype_error = err) ∨
            (∃v1316 v1317. v = Block v1316 v1317 ∧ Rabort Rtype_error = err) ∨
            (∃v1318. v = CodePtr v1318 ∧ Rabort Rtype_error = err) ∨
            ∃v1319 ptr'⁹'.
              v = RefPtr v1319 ptr'⁹' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'⁹' = NONE ∧ Rabort Rtype_error = err ∨
                ∃v1.
                  FLOOKUP s.refs ptr'⁹' = SOME v1 ∧
                  ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃v1323 v1324. vs1 = v1323::v1324 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨ v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
           (∃b'³' cmp.
              v64 = StringCmp b'³' cmp ∧
              ((∃v1336. v = Number v1336 ∧ Rabort Rtype_error = err) ∨
               (∃v1337. v = Word64 v1337 ∧ Rabort Rtype_error = err) ∨
               (∃v1338 v1339. v = Block v1338 v1339 ∧ Rabort Rtype_error = err) ∨
               (∃v1340. v = CodePtr v1340 ∧ Rabort Rtype_error = err) ∨
               ∃v1341 s1.
                 v = RefPtr v1341 s1 ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v1345 v1346.
                    vs1 = v1345::v1346 ∧
                    ((∃v1354. v1345 = Number v1354 ∧ Rabort Rtype_error = err) ∨
                     (∃v1355. v1345 = Word64 v1355 ∧ Rabort Rtype_error = err) ∨
                     (∃v1356 v1357. v1345 = Block v1356 v1357 ∧ Rabort Rtype_error = err) ∨
                     (∃v1358. v1345 = CodePtr v1358 ∧ Rabort Rtype_error = err) ∨
                     ∃v1359 s2.
                       v1345 = RefPtr v1359 s2 ∧
                       (v1346 = [] ∧
                        (FLOOKUP s.refs s1 = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v5.
                           FLOOKUP s.refs s1 = SOME v5 ∧
                           ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                            (∃v17 ws1.
                               v5 = ByteArray v17 ws1 ∧
                               (FLOOKUP s.refs s2 = NONE ∧ Rabort Rtype_error = err ∨
                                ∃v27.
                                  FLOOKUP s.refs s2 = SOME v27 ∧
                                  ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                   (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                   ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                            (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                            ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                        ∃v1363 v1364. v1346 = v1363::v1364 ∧ Rabort Rtype_error = err))))) ∨
           v64 = XorByte ∧
           ((∃v1376. v = Number v1376 ∧ Rabort Rtype_error = err) ∨
            (∃v1377. v = Word64 v1377 ∧ Rabort Rtype_error = err) ∨
            (∃v1378 v1379. v = Block v1378 v1379 ∧ Rabort Rtype_error = err) ∨
            (∃v1380. v = CodePtr v1380 ∧ Rabort Rtype_error = err) ∨
            ∃v1381 dst''.
              v = RefPtr v1381 dst'' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v1385 v1386.
                 vs1 = v1385::v1386 ∧
                 ((∃v1394. v1385 = Number v1394 ∧ Rabort Rtype_error = err) ∨
                  (∃v1395. v1385 = Word64 v1395 ∧ Rabort Rtype_error = err) ∨
                  (∃v1396 v1397. v1385 = Block v1396 v1397 ∧ Rabort Rtype_error = err) ∨
                  (∃v1398. v1385 = CodePtr v1398 ∧ Rabort Rtype_error = err) ∨
                  ∃v1399 src'³'.
                    v1385 = RefPtr v1399 src'³' ∧
                    (v1386 = [] ∧
                     (FLOOKUP s.refs src'³' = NONE ∧ Rabort Rtype_error = err ∨
                      ∃v5.
                        FLOOKUP s.refs src'³' = SOME v5 ∧
                        ((∃v16. v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                         (∃v17 ws.
                            v5 = ByteArray v17 ws ∧
                            (FLOOKUP s.refs dst'' = NONE ∧ Rabort Rtype_error = err ∨
                             ∃v27.
                               FLOOKUP s.refs dst'' = SOME v27 ∧
                               ((∃v38. v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                (∃fl ds. v27 = ByteArray fl ds ∧ xor_bytes ws ds = NONE ∧ Rabort Rtype_error = err) ∨
                                (∃v41 v42. v27 = Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                ∃v43 v44 v45 v46 v47. v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                         (∃v19 v20. v5 = Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                         ∃v21 v22 v23 v24 v25. v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                     ∃v1403 v1404. v1386 = v1403::v1404 ∧ Rabort Rtype_error = err)))) ∨
           v64 = BoundsCheckArray ∧
           ((∃v12. v = Number v12 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃v26 ptr.
              v = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v30 v31.
                 vs1 = v30::v31 ∧
                 ((∃i. v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v1.
                           FLOOKUP s.refs ptr = SOME v1 ∧
                           ((∃v13 v14. v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                            (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           v64 = BoundsCheckBit ∧
           ((∃v14. v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃v26 ptr.
              v = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃v30 v31.
                 vs1 = v30::v31 ∧
                 ((∃i. v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                         ∃v1.
                           FLOOKUP s.refs ptr = SOME v1 ∧
                           ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                            (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           (∃v574.
              v64 = BoundsCheckByte v574 ∧
              ((∃v14. v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃v22. v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
               (∃v23 v24. v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
               (∃v25. v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
               ∃v26 ptr.
                 v = RefPtr v26 ptr ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃v30 v31.
                    vs1 = v30::v31 ∧
                    ((∃i. v30 = Number i ∧
                          (v31 = [] ∧
                           (FLOOKUP s.refs ptr = NONE ∧ Rabort Rtype_error = err ∨
                            ∃v1.
                              FLOOKUP s.refs ptr = SOME v1 ∧
                              ((∃v12. v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                               (∃v15 v16. v1 = Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                               ∃v17 v18 v19 v20 v21. v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                           ∃v48 v49. v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                     (∃v40. v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                     (∃v41 v42. v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                     (∃v43. v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                     ∃v44 v45. v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err)))) ∨
           (∃v575 v576. v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨
           v64 = UpdateCons ∧ Rabort Rtype_error = err ∨ v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨
           v64 = ConfigGC ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃v1411 v1412.
              vs1 = v1411::v1412 ∧
              ((∃v1420.
                  v1411 = Number v1420 ∧
                  ((∃v1434 v1443 v1444. v = Number v1434 ∧ v1412 = v1443::v1444 ∧ Rabort Rtype_error = err) ∨
                   (∃v1435. v = Word64 v1435 ∧ Rabort Rtype_error = err) ∨
                   (∃v1436 v1437. v = Block v1436 v1437 ∧ Rabort Rtype_error = err) ∨
                   (∃v1438. v = CodePtr v1438 ∧ Rabort Rtype_error = err) ∨
                   ∃v1439 v1440. v = RefPtr v1439 v1440 ∧ Rabort Rtype_error = err)) ∨
               (∃v1421. v1411 = Word64 v1421 ∧ Rabort Rtype_error = err) ∨
               (∃v1422 v1423. v1411 = Block v1422 v1423 ∧ Rabort Rtype_error = err) ∨
               (∃v1424. v1411 = CodePtr v1424 ∧ Rabort Rtype_error = err) ∨
               ∃v1425 v1426. v1411 = RefPtr v1425 v1426 ∧ Rabort Rtype_error = err)))) ∨
       op = Install ∧ do_install (v::vs1) s = Rerr err ∨
       ∃v65.
         op = ThunkOp v65 ∧
         (case v65 of
            AllocThunk m =>
              if bad_thunk_update m v s.refs then
                case vs1 of [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (case vs1 of
                   [] =>
                     Rval
                       (RefPtr F (LEAST ptr. ptr ∉ FDOM s.refs),
                        s with refs := s.refs⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ Thunk m v⟩)
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (λv' v31.
                 v_CASE v (λv39. Rerr (Rabort Rtype_error)) (λv40. Rerr (Rabort Rtype_error))
                   (λv41 v42. Rerr (Rabort Rtype_error)) (λv43. Rerr (Rabort Rtype_error))
                   (λv44.
                      if v44 then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v' s.refs then
                        (λptr. case v31 of [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (λptr.
                           case v31 of
                             [] =>
                               (case FLOOKUP s.refs ptr of
                                  NONE => Rerr (Rabort Rtype_error)
                                | SOME (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | SOME (ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | SOME (Thunk NotEvaluated v17) => Rval (Unit,s with refs := s.refs⟨ptr ↦ Thunk m' v'⟩)
                                | SOME (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ForceThunk => Rerr (Rabort Rtype_error)) = Rerr err))) -/
theorem do_app_cases_err {κ φ : Type} :
    ∀ op vs (s : state κ φ) err,
    let nonemptyCases (v : bvlSem.v) (vs1 : List bvlSem.v)
        (onBool : closLang.block_op → Prop → Prop) : Prop :=
      (∃ n'6', op = Label n'6' ∧ Rabort Rtype_error = err) ∨
       (∃ n'7',
          op = FFI n'7' ∧
          ((∃ v81, v = Number v81 ∧ Rabort Rtype_error = err) ∨ (∃ v82, v = Word64 v82 ∧ Rabort Rtype_error = err) ∨
           (∃ v83 v84, v = Block v83 v84 ∧ Rabort Rtype_error = err) ∨ (∃ v85, v = CodePtr v85 ∧ Rabort Rtype_error = err) ∨
           ∃ v86 cptr,
             v = RefPtr v86 cptr ∧
             (vs1 = [] ∧ Rabort Rtype_error = err ∨
              ∃ v90 v91,
                vs1 = v90::v91 ∧
                ((∃ v99, v90 = Number v99 ∧ Rabort Rtype_error = err) ∨
                 (∃ v100, v90 = Word64 v100 ∧ Rabort Rtype_error = err) ∨
                 (∃ v101 v102, v90 = Block v101 v102 ∧ Rabort Rtype_error = err) ∨
                 (∃ v103, v90 = CodePtr v103 ∧ Rabort Rtype_error = err) ∨
                 ∃ v104 ptr'11',
                   v90 = RefPtr v104 ptr'11' ∧
                   (v91 = [] ∧
                    (FLOOKUP s.refs cptr = none ∧ Rabort Rtype_error = err ∨
                     ∃ v5,
                       FLOOKUP s.refs cptr = some v5 ∧
                       ((∃ v16, v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                        (∃ v17 l,
                           v5 = ByteArray v17 l ∧
                           (¬v17 ∨ FLOOKUP s.refs ptr'11' = none ∧ Rabort Rtype_error = err ∨
                            ∃ v27,
                              FLOOKUP s.refs ptr'11' = some v27 ∧
                              ((∃ v38, v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃ v39 l',
                                  v27 = ByteArray v39 l' ∧ (¬v39 ∨ Rabort Rtype_error = err) ∧
                                  (v39 ∨
                                   ∃ outcome,
                                     call_FFI s.ffi (ExtCall n'7') l l' = FFI_final outcome ∧
                                     Rabort (Rffi_error outcome) = err)) ∨
                               (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃ v43 v44 v45 v46 v47, v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err)) ∧
                           (v17 ∨ FLOOKUP s.refs ptr'11' = none ∧ Rabort Rtype_error = err ∨
                            ∃ v27,
                              FLOOKUP s.refs ptr'11' = some v27 ∧
                              ((∃ v38, v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                               (∃ v39 ws, v27 = ByteArray v39 ws ∧ Rabort Rtype_error = err) ∨
                               (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                               ∃ v43 v44 v45 v46 v47, v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                        (∃ v19 v20, v5 = bvlSem.Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                        ∃ v21 v22 v23 v24 v25, v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                    ∃ v108 v109, v91 = v108::v109 ∧ Rabort Rtype_error = err))))) ∨
       (∃ v60,
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [v] = none ∧ Rabort Rtype_error = err ∨
           ∃ v120 v121,
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [v, v120] = none ∧ Rabort Rtype_error = err ∨
              ∃ witness v127,
                v121 = witness::v127 ∧
                ((∃ j, v120 = Number j ∧
                      ((∃ i'10',
                          v = Number i'10' ∧
                          ((∃ v176,
                              v60 = Const v176 ∧ do_int_app (Const v176) (Number i'10'::Number j::witness::v127) = none ∧
                              Rabort Rtype_error = err) ∨
                           v60 = closLang.int_op.Add ∧ do_int_app closLang.int_op.Add (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = closLang.int_op.Sub ∧ do_int_app closLang.int_op.Sub (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = closLang.int_op.Div ∧ do_int_app closLang.int_op.Div (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = closLang.int_op.Mod ∧ do_int_app closLang.int_op.Mod (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = closLang.Less ∧ do_int_app closLang.Less (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = closLang.Greater ∧ do_int_app closLang.Greater (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'10'::Number j::witness::v127) = none ∧
                           Rabort Rtype_error = err ∨
                           (∃ v177,
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'10'::Number j::witness::v127) = none ∧
                              Rabort Rtype_error = err) ∨
                           ∃ smallop,
                             v60 = Smallnum smallop ∧
                             (v127 = [] ∧
                              (smallnum_witness_length s.refs witness = none ∧ Rabort Rtype_error = err ∨
                               ∃ len,
                                 smallnum_witness_length s.refs witness = some len ∧
                                 backendProps.bounded_smallnum_app (some len) smallop i'10' j = none ∧ Rabort Rtype_error = err) ∨
                              ∃ v183 v184,
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'10'::Number j::witness::v183::v184) = none ∧
                                Rabort Rtype_error = err))) ∨
                       (∃ v164,
                          v = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = none ∧
                          Rabort Rtype_error = err) ∨
                       (∃ v165 v166,
                          v = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = none ∧
                          Rabort Rtype_error = err) ∨
                       (∃ v167,
                          v = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = none ∧
                          Rabort Rtype_error = err) ∨
                       ∃ v168 v169,
                         v = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = none ∧
                         Rabort Rtype_error = err)) ∨
                 (∃ v143,
                    v120 = Word64 v143 ∧ do_int_app v60 (v::Word64 v143::witness::v127) = none ∧ Rabort Rtype_error = err) ∨
                 (∃ v144 v145,
                    v120 = Block v144 v145 ∧ do_int_app v60 (v::Block v144 v145::witness::v127) = none ∧
                    Rabort Rtype_error = err) ∨
                 (∃ v146,
                    v120 = CodePtr v146 ∧ do_int_app v60 (v::CodePtr v146::witness::v127) = none ∧
                    Rabort Rtype_error = err) ∨
                 ∃ v147 v148,
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (v::RefPtr v147 v148::witness::v127) = none ∧
                   Rabort Rtype_error = err)))) ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop (v::vs1) = none ∧ Rabort Rtype_error = err) ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ n'',
              v62 = ElemAt n'' ∧
              (vs1 = [] ∧
               ((∃ v224, v = Number v224 ∧ Rabort Rtype_error = err) ∨
                (∃ v225, v = Word64 v225 ∧ Rabort Rtype_error = err) ∨
                (∃ tag'3' xs'3', v = Block tag'3' xs'3' ∧ ¬(n'' < List.length xs'3') ∧ Rabort Rtype_error = err) ∨
                (∃ v228, v = CodePtr v228 ∧ Rabort Rtype_error = err) ∨
                ∃ v229 ptr',
                  v = RefPtr v229 ptr' ∧
                  (FLOOKUP s.refs ptr' = none ∧ Rabort Rtype_error = err ∨
                   ∃ v1,
                     FLOOKUP s.refs ptr' = some v1 ∧
                     ((∃ xs, v1 = ValueArray xs ∧ ¬(n'' < List.length xs) ∧ Rabort Rtype_error = err) ∨
                      (∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                      (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                      ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
               ∃ v215 v216, vs1 = v215::v216 ∧ Rabort Rtype_error = err)) ∨
           (∃ n'5' l',
              v62 = TagLenEq n'5' l' ∧
              ((∃ v242, v = Number v242 ∧ Rabort Rtype_error = err) ∨ (∃ v243, v = Word64 v243 ∧ Rabort Rtype_error = err) ∨
               (∃ tag'9' xs'7' v251 v252, v = Block tag'9' xs'7' ∧ vs1 = v251::v252 ∧ Rabort Rtype_error = err) ∨
               (∃ v246, v = CodePtr v246 ∧ Rabort Rtype_error = err) ∨
               ∃ v247 v248, v = RefPtr v247 v248 ∧ Rabort Rtype_error = err)) ∨
           (∃ l, v62 = LenEq l ∧
                ((∃ v264, v = Number v264 ∧ Rabort Rtype_error = err) ∨
                 (∃ v265, v = Word64 v265 ∧ Rabort Rtype_error = err) ∨
                 (∃ tag'8' xs'6' v273 v274, v = Block tag'8' xs'6' ∧ vs1 = v273::v274 ∧ Rabort Rtype_error = err) ∨
                 (∃ v268, v = CodePtr v268 ∧ Rabort Rtype_error = err) ∨
                 ∃ v269 v270, v = RefPtr v269 v270 ∧ Rabort Rtype_error = err)) ∨
           (∃ n'4',
              v62 = TagEq n'4' ∧
              ((∃ v286, v = Number v286 ∧ Rabort Rtype_error = err) ∨ (∃ v287, v = Word64 v287 ∧ Rabort Rtype_error = err) ∨
               (∃ tag'7' xs'5' v295 v296, v = Block tag'7' xs'5' ∧ vs1 = v295::v296 ∧ Rabort Rtype_error = err) ∨
               (∃ v290, v = CodePtr v290 ∧ Rabort Rtype_error = err) ∨
               ∃ v291 v292, v = RefPtr v291 v292 ∧ Rabort Rtype_error = err)) ∨
           v62 = LengthBlock ∧
           ((∃ v308, v = Number v308 ∧ Rabort Rtype_error = err) ∨ (∃ v309, v = Word64 v309 ∧ Rabort Rtype_error = err) ∨
            (∃ tag'4' xs'4' v317 v318, v = Block tag'4' xs'4' ∧ vs1 = v317::v318 ∧ Rabort Rtype_error = err) ∨
            (∃ v312, v = CodePtr v312 ∧ Rabort Rtype_error = err) ∨
            ∃ v313 v314, v = RefPtr v313 v314 ∧ Rabort Rtype_error = err) ∨
           onBool v62 (v62 = BoundsCheckBlock ∧
           ((∃ v11, v = Number v11 ∧ Rabort Rtype_error = err) ∨ (∃ v12, v = Word64 v12 ∧ Rabort Rtype_error = err) ∨
            (∃ tag ys,
               v = Block tag ys ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃ v20 v21,
                  vs1 = v20::v21 ∧
                  ((∃ i v38 v39, v20 = Number i ∧ v21 = v38::v39 ∧ Rabort Rtype_error = err) ∨
                   (∃ v30, v20 = Word64 v30 ∧ Rabort Rtype_error = err) ∨
                   (∃ v31 v32, v20 = Block v31 v32 ∧ Rabort Rtype_error = err) ∨
                   (∃ v33, v20 = CodePtr v33 ∧ Rabort Rtype_error = err) ∨
                   ∃ v34 v35, v20 = RefPtr v34 v35 ∧ Rabort Rtype_error = err))) ∨
            (∃ v15, v = CodePtr v15 ∧ Rabort Rtype_error = err) ∨ ∃ v16 v17, v = RefPtr v16 v17 ∧ Rabort Rtype_error = err) ∨
           (∃ tag',
              v62 = ConsExtend tag' ∧
              ((∃ v359, v = Number v359 ∧ Rabort Rtype_error = err) ∨ (∃ v360, v = Word64 v360 ∧ Rabort Rtype_error = err) ∨
               (∃ v361 xs',
                  v = Block v361 xs' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v370 v371,
                     vs1 = v370::v371 ∧
                     (v371 = [] ∧ Rabort Rtype_error = err ∨
                      ∃ v376 v377,
                        v371 = v376::v377 ∧
                        (v377 = [] ∧ Rabort Rtype_error = err ∨
                         ∃ v382 xs,
                           v377 = v382::xs ∧
                           ((∃ tot,
                               v382 = Number tot ∧
                               ((∃ len,
                                   v376 = Number len ∧
                                   ((∃ lower,
                                       v370 = Number lower ∧
                                       (lower < 0 ∨ len < 0 ∨ lower + len > int_of_num (List.length xs') ∨ tot = 0 ∨ tot ≠ int_of_num (List.length xs) + len) ∧
                                       Rabort Rtype_error = err) ∨
                                    (∃ v441, v370 = Word64 v441 ∧ Rabort Rtype_error = err) ∨
                                    (∃ v442 v443, v370 = Block v442 v443 ∧ Rabort Rtype_error = err) ∨
                                    (∃ v444, v370 = CodePtr v444 ∧ Rabort Rtype_error = err) ∨
                                    ∃ v445 v446, v370 = RefPtr v445 v446 ∧ Rabort Rtype_error = err)) ∨
                                (∃ v420, v376 = Word64 v420 ∧ Rabort Rtype_error = err) ∨
                                (∃ v421 v422, v376 = Block v421 v422 ∧ Rabort Rtype_error = err) ∨
                                (∃ v423, v376 = CodePtr v423 ∧ Rabort Rtype_error = err) ∨
                                ∃ v424 v425, v376 = RefPtr v424 v425 ∧ Rabort Rtype_error = err)) ∨
                            (∃ v399, v382 = Word64 v399 ∧ Rabort Rtype_error = err) ∨
                            (∃ v400 v401, v382 = Block v400 v401 ∧ Rabort Rtype_error = err) ∨
                            (∃ v402, v382 = CodePtr v402 ∧ Rabort Rtype_error = err) ∨
                            ∃ v403 v404, v382 = RefPtr v403 v404 ∧ Rabort Rtype_error = err))))) ∨
               (∃ v363, v = CodePtr v363 ∧ Rabort Rtype_error = err) ∨
               ∃ v364 v365, v = RefPtr v364 v365 ∧ Rabort Rtype_error = err)) ∨
           (∃ n'3',
              v62 = FromList n'3' ∧
              (vs1 = [] ∧ v_to_list v = none ∧ Rabort Rtype_error = err ∨
               ∃ v453 v454, vs1 = v453::v454 ∧ Rabort Rtype_error = err)) ∨
           v62 = ListAppend ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ x2 v462,
              vs1 = x2::v462 ∧
              (v462 = [] ∧
               (v_to_list v = none ∧ Rabort Rtype_error = err ∨
                ∃ xs, v_to_list v = some xs ∧ v_to_list x2 = none ∧ Rabort Rtype_error = err) ∨
               ∃ v465 v466, v462 = v465::v466 ∧ Rabort Rtype_error = err)) ∨
           (∃ v206, v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨
           v62 = closLang.Equal ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ x2'' v474,
              vs1 = x2''::v474 ∧
              (v474 = [] ∧ do_cmp s.refs v x2'' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃ v477 v478, v474 = v477::v478 ∧ Rabort Rtype_error = err)) ∨
           v62 = PolyCompare ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ x2' v486,
              vs1 = x2'::v486 ∧
              (v486 = [] ∧ do_cmp s.refs v x2' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃ v489 v490, v486 = v489::v490 ∧ Rabort Rtype_error = err)) ∨
           v62 = PtrEqual ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ x2'3' v498,
              vs1 = x2'3'::v498 ∧
              (v498 = [] ∧ do_cmp s.refs v x2'3' = Cmp_type_error ∧ Rabort Rtype_error = err ∨
               ∃ v501 v502, v498 = v501::v502 ∧ Rabort Rtype_error = err)) ∨
           (∃ v207,
              v62 = EqualConst v207 ∧
              (vs1 = [] ∧
               ((∃ v6 v23, v207 = Con v6 v23 ∧ Rabort Rtype_error = err) ∨
                (∃ i, v207 = closLang.const_part.Int i ∧
                     ((∃ v8, v = Word64 v8 ∧ Rabort Rtype_error = err) ∨
                      (∃ v9 v10, v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                      (∃ v11, v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                      ∃ v12 v13, v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
                (∃ i'',
                   v207 = Str i'' ∧
                   ((∃ v8, v = Number v8 ∧ Rabort Rtype_error = err) ∨ (∃ v9, v = Word64 v9 ∧ Rabort Rtype_error = err) ∨
                    (∃ v10 v11, v = Block v10 v11 ∧ Rabort Rtype_error = err) ∨
                    (∃ v14, v = CodePtr v14 ∧ Rabort Rtype_error = err) ∨
                    ∃ v22 p,
                      v = RefPtr v22 p ∧
                      (FLOOKUP s.refs p = none ∧ Rabort Rtype_error = err ∨
                       ∃ v1,
                         FLOOKUP s.refs p = some v1 ∧
                         ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃ l, v1 = ByteArray False l ∧ Rabort Rtype_error = err) ∨
                          (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                ∃ i',
                  v207 = W64 i' ∧
                  ((∃ v7, v = Number v7 ∧ Rabort Rtype_error = err) ∨
                   (∃ v9 v10, v = Block v9 v10 ∧ Rabort Rtype_error = err) ∨
                   (∃ v11, v = CodePtr v11 ∧ Rabort Rtype_error = err) ∨
                   ∃ v12 v13, v = RefPtr v12 v13 ∧ Rabort Rtype_error = err)) ∨
               ∃ v509 v510, vs1 = v509::v510 ∧ Rabort Rtype_error = err)) ∨
           ∃ parts, v62 = Build parts ∧ Rabort Rtype_error = err))) ∨
       (∃ v63,
          op = GlobOp v63 ∧
          (vs1 = [] ∧
           ((∃ v529,
               v63 = Global v529 ∧
               ((∃ i, v = Number i ∧
                     (i < 0 ∧ Rabort Rtype_error = err ∨
                      ¬(i < 0) ∧
                      (closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals = none ∧ Rabort Rtype_error = err ∨
                       closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals = some none ∧ Rabort Rtype_error = err))) ∨
                (∃ v539, v = Word64 v539 ∧ Rabort Rtype_error = err) ∨
                (∃ v540 v541, v = Block v540 v541 ∧ Rabort Rtype_error = err) ∨
                (∃ v542, v = CodePtr v542 ∧ Rabort Rtype_error = err) ∨
                ∃ v543 v544, v = RefPtr v543 v544 ∧ Rabort Rtype_error = err)) ∨
            (∃ n', v63 = SetGlobal n' ∧ closSem.get_global n' s.globals = none ∧ Rabort Rtype_error = err) ∨
            v63 = AllocGlobal ∧
            ((∃ i', v = Number i' ∧ i' < 0 ∧ Rabort Rtype_error = err) ∨
             (∃ v553, v = Word64 v553 ∧ Rabort Rtype_error = err) ∨
             (∃ v554 v555, v = Block v554 v555 ∧ Rabort Rtype_error = err) ∨
             (∃ v556, v = CodePtr v556 ∧ Rabort Rtype_error = err) ∨
             ∃ v557 v558, v = RefPtr v557 v558 ∧ Rabort Rtype_error = err) ∨ v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨
            v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err) ∨ ∃ v525 v526, vs1 = v525::v526 ∧ Rabort Rtype_error = err)) ∨
       (∃ v64,
          op = MemOp v64 ∧
          (v64 = Update ∧
           ((∃ v588, v = Number v588 ∧ Rabort Rtype_error = err) ∨ (∃ v589, v = Word64 v589 ∧ Rabort Rtype_error = err) ∨
            (∃ v590 v591, v = Block v590 v591 ∧ Rabort Rtype_error = err) ∨
            (∃ v592, v = CodePtr v592 ∧ Rabort Rtype_error = err) ∨
            ∃ v593 ptr'10',
              v = RefPtr v593 ptr'10' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v597 v598,
                 vs1 = v597::v598 ∧
                 (v598 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ x v602,
                    v598 = x::v602 ∧
                    ((∃ i'9',
                        v597 = Number i'9' ∧
                        (v602 = [] ∧
                         (FLOOKUP s.refs ptr'10' = none ∧ Rabort Rtype_error = err ∨
                          ∃ v1,
                            FLOOKUP s.refs ptr'10' = some v1 ∧
                            ((∃ xs, v1 = ValueArray xs ∧ (¬(0 ≤ i'9') ∨ ¬(i'9' < int_of_num (List.length xs))) ∧ Rabort Rtype_error = err) ∨
                             (∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                             (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                             ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                         ∃ v619 v620, v602 = v619::v620 ∧ Rabort Rtype_error = err)) ∨
                     (∃ v611, v597 = Word64 v611 ∧ Rabort Rtype_error = err) ∨
                     (∃ v612 v613, v597 = Block v612 v613 ∧ Rabort Rtype_error = err) ∨
                     (∃ v614, v597 = CodePtr v614 ∧ Rabort Rtype_error = err) ∨
                     ∃ v615 v616, v597 = RefPtr v615 v616 ∧ Rabort Rtype_error = err)))) ∨
           v64 = El ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ v627 v628,
              vs1 = v627::v628 ∧
              ((∃ i'',
                  v627 = Number i'' ∧
                  (v628 = [] ∧
                   ((∃ v654, v = Number v654 ∧ Rabort Rtype_error = err) ∨
                    (∃ v655, v = Word64 v655 ∧ Rabort Rtype_error = err) ∨
                    (∃ tag'' xs'',
                       v = Block tag'' xs'' ∧ (¬(0 ≤ i'') ∨ ¬(Num i'' < List.length xs'')) ∧ Rabort Rtype_error = err) ∨
                    (∃ v658, v = CodePtr v658 ∧ Rabort Rtype_error = err) ∨
                    ∃ v659 ptr,
                      v = RefPtr v659 ptr ∧
                      (FLOOKUP s.refs ptr = none ∧ Rabort Rtype_error = err ∨
                       ∃ v1,
                         FLOOKUP s.refs ptr = some v1 ∧
                         ((∃ xs, v1 = ValueArray xs ∧ (¬(0 ≤ i'') ∨ ¬(i'' < int_of_num (List.length xs))) ∧ Rabort Rtype_error = err) ∨
                          (∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                          (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                   ∃ v645 v646, v628 = v645::v646 ∧ Rabort Rtype_error = err)) ∨
               (∃ v637, v627 = Word64 v637 ∧ Rabort Rtype_error = err) ∨
               (∃ v638 v639, v627 = Block v638 v639 ∧ Rabort Rtype_error = err) ∨
               (∃ v640, v627 = CodePtr v640 ∧ Rabort Rtype_error = err) ∨
               ∃ v641 v642, v627 = RefPtr v641 v642 ∧ Rabort Rtype_error = err)) ∨
           v64 = Length ∧
           ((∃ v672, v = Number v672 ∧ Rabort Rtype_error = err) ∨ (∃ v673, v = Word64 v673 ∧ Rabort Rtype_error = err) ∨
            (∃ v674 v675, v = Block v674 v675 ∧ Rabort Rtype_error = err) ∨
            (∃ v676, v = CodePtr v676 ∧ Rabort Rtype_error = err) ∨
            ∃ v677 ptr'',
              v = RefPtr v677 ptr'' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'' = none ∧ Rabort Rtype_error = err ∨
                ∃ v1,
                  FLOOKUP s.refs ptr'' = some v1 ∧
                  ((∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                   (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃ v681 v682, vs1 = v681::v682 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByte ∧
           ((∃ v694, v = Number v694 ∧ Rabort Rtype_error = err) ∨ (∃ v695, v = Word64 v695 ∧ Rabort Rtype_error = err) ∨
            (∃ v696 v697, v = Block v696 v697 ∧ Rabort Rtype_error = err) ∨
            (∃ v698, v = CodePtr v698 ∧ Rabort Rtype_error = err) ∨
            ∃ v699 ptr'3',
              v = RefPtr v699 ptr'3' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'3' = none ∧ Rabort Rtype_error = err ∨
                ∃ v1,
                  FLOOKUP s.refs ptr'3' = some v1 ∧
                  ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃ v703 v704, vs1 = v703::v704 ∧ Rabort Rtype_error = err)) ∨
           (∃ v568,
              v64 = RefByte v568 ∧
              (v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃ v711 v712,
                  vs1 = v711::v712 ∧
                  ((∃ b, v711 = Number b ∧
                        ((∃ i'3',
                            v = Number i'3' ∧
                            (v712 = [] ∧ Rabort Rtype_error = err ∨
                             ∃ v743 v744, v712 = v743::v744 ∧ Rabort Rtype_error = err)) ∨
                         (∃ v735, v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃ v736 v737, v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃ v738, v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃ v739 v740, v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃ v721, v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃ v722 v723, v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃ v724, v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃ v725 v726, v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)) ∨
               ¬v568 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃ v711 v712,
                  vs1 = v711::v712 ∧
                  ((∃ b, v711 = Number b ∧
                        ((∃ i'3',
                            v = Number i'3' ∧
                            ((∃ w : word8, (0 ≤ i'3' ∧ b = int_of_num (w2n w)) ∧ ∃ v743 v744, v712 = v743::v744 ∧ Rabort Rtype_error = err) ∨
                             (∀ w : word8, ¬(0 ≤ i'3') ∨ b ≠ int_of_num (w2n w)) ∧
                             (v712 = [] ∧ Rabort Rtype_error = err ∨
                              ∃ v743 v744, v712 = v743::v744 ∧ Rabort Rtype_error = err))) ∨
                         (∃ v735, v = Word64 v735 ∧ Rabort Rtype_error = err) ∨
                         (∃ v736 v737, v = Block v736 v737 ∧ Rabort Rtype_error = err) ∨
                         (∃ v738, v = CodePtr v738 ∧ Rabort Rtype_error = err) ∨
                         ∃ v739 v740, v = RefPtr v739 v740 ∧ Rabort Rtype_error = err)) ∨
                   (∃ v721, v711 = Word64 v721 ∧ Rabort Rtype_error = err) ∨
                   (∃ v722 v723, v711 = Block v722 v723 ∧ Rabort Rtype_error = err) ∨
                   (∃ v724, v711 = CodePtr v724 ∧ Rabort Rtype_error = err) ∨
                   ∃ v725 v726, v711 = RefPtr v725 v726 ∧ Rabort Rtype_error = err)))) ∨
           v64 = RefArray ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ v' v752,
              vs1 = v'::v752 ∧
              ((∃ i'4',
                  v = Number i'4' ∧
                  (0 ≤ i'4' ∧ (∃ v769 v770, v752 = v769::v770 ∧ Rabort Rtype_error = err) ∨
                   ¬(0 ≤ i'4') ∧
                   (v752 = [] ∧ Rabort Rtype_error = err ∨ ∃ v769 v770, v752 = v769::v770 ∧ Rabort Rtype_error = err))) ∨
               (∃ v761, v = Word64 v761 ∧ Rabort Rtype_error = err) ∨
               (∃ v762 v763, v = Block v762 v763 ∧ Rabort Rtype_error = err) ∨
               (∃ v764, v = CodePtr v764 ∧ Rabort Rtype_error = err) ∨
               ∃ v765 v766, v = RefPtr v765 v766 ∧ Rabort Rtype_error = err)) ∨
           (∃ neq,
              v64 = ScanByte neq ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v777 v778,
                 vs1 = v777::v778 ∧
                 (v778 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v781 v782,
                    v778 = v781::v782 ∧
                    (v782 = [] ∧ Rabort Rtype_error = err ∨
                     ∃ v785 v786,
                       v782 = v785::v786 ∧
                       ((∃ v794, v785 = Number v794 ∧ Rabort Rtype_error = err) ∨
                        (∃ v795, v785 = Word64 v795 ∧ Rabort Rtype_error = err) ∨
                        (∃ v796 v797, v785 = Block v796 v797 ∧ Rabort Rtype_error = err) ∨
                        (∃ v798, v785 = CodePtr v798 ∧ Rabort Rtype_error = err) ∨
                        ∃ v799 ptr'4',
                          v785 = RefPtr v799 ptr'4' ∧
                          ((∃ b',
                              v781 = Number b' ∧
                              ((∃ stop,
                                  v777 = Number stop ∧
                                  ((∃ start,
                                      v = Number start ∧
                                      (v786 = [] ∧
                                       (FLOOKUP s.refs ptr'4' = none ∧ Rabort Rtype_error = err ∨
                                        ∃ v1,
                                          FLOOKUP s.refs ptr'4' = some v1 ∧
                                          ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                           (∃ v13 ws,
                                              v1 = ByteArray v13 ws ∧
                                              (¬(0 ≤ start) ∨ ¬(start ≤ int_of_num (List.length ws)) ∨ ¬(0 ≤ stop) ∨ ¬(stop ≤ int_of_num (List.length ws)) ∨
                                               ¬(0 ≤ b') ∨ ¬(b' < 256)) ∧ Rabort Rtype_error = err) ∨
                                           (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                           ∃ v17 v18 v19 v20 v21,
                                             v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                                       ∃ v845 v846, v786 = v845::v846 ∧ Rabort Rtype_error = err)) ∨
                                   (∃ v837, v = Word64 v837 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v838 v839, v = Block v838 v839 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v840, v = CodePtr v840 ∧ Rabort Rtype_error = err) ∨
                                   ∃ v841 v842, v = RefPtr v841 v842 ∧ Rabort Rtype_error = err)) ∨
                               (∃ v823, v777 = Word64 v823 ∧ Rabort Rtype_error = err) ∨
                               (∃ v824 v825, v777 = Block v824 v825 ∧ Rabort Rtype_error = err) ∨
                               (∃ v826, v777 = CodePtr v826 ∧ Rabort Rtype_error = err) ∨
                               ∃ v827 v828, v777 = RefPtr v827 v828 ∧ Rabort Rtype_error = err)) ∨
                           (∃ v809, v781 = Word64 v809 ∧ Rabort Rtype_error = err) ∨
                           (∃ v810 v811, v781 = Block v810 v811 ∧ Rabort Rtype_error = err) ∨
                           (∃ v812, v781 = CodePtr v812 ∧ Rabort Rtype_error = err) ∨
                           ∃ v813 v814, v781 = RefPtr v813 v814 ∧ Rabort Rtype_error = err)))))) ∨
           v64 = DerefByte ∧
           ((∃ v858, v = Number v858 ∧ Rabort Rtype_error = err) ∨ (∃ v859, v = Word64 v859 ∧ Rabort Rtype_error = err) ∨
            (∃ v860 v861, v = Block v860 v861 ∧ Rabort Rtype_error = err) ∨
            (∃ v862, v = CodePtr v862 ∧ Rabort Rtype_error = err) ∨
            ∃ v863 ptr'5',
              v = RefPtr v863 ptr'5' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v867 v868,
                 vs1 = v867::v868 ∧
                 ((∃ i'5',
                     v867 = Number i'5' ∧
                     (v868 = [] ∧
                      (FLOOKUP s.refs ptr'5' = none ∧ Rabort Rtype_error = err ∨
                       ∃ v1,
                         FLOOKUP s.refs ptr'5' = some v1 ∧
                         ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃ v13 ws,
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'5') ∨ ¬(i'5' < int_of_num (List.length ws))) ∧ Rabort Rtype_error = err) ∨
                          (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃ v885 v886, v868 = v885::v886 ∧ Rabort Rtype_error = err)) ∨
                  (∃ v877, v867 = Word64 v877 ∧ Rabort Rtype_error = err) ∨
                  (∃ v878 v879, v867 = Block v878 v879 ∧ Rabort Rtype_error = err) ∨
                  (∃ v880, v867 = CodePtr v880 ∧ Rabort Rtype_error = err) ∨
                  ∃ v881 v882, v867 = RefPtr v881 v882 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateByte ∧
           ((∃ v898, v = Number v898 ∧ Rabort Rtype_error = err) ∨ (∃ v899, v = Word64 v899 ∧ Rabort Rtype_error = err) ∨
            (∃ v900 v901, v = Block v900 v901 ∧ Rabort Rtype_error = err) ∨
            (∃ v902, v = CodePtr v902 ∧ Rabort Rtype_error = err) ∨
            ∃ v903 ptr'6',
              v = RefPtr v903 ptr'6' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v907 v908,
                 vs1 = v907::v908 ∧
                 (v908 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v911 v912,
                    v908 = v911::v912 ∧
                    ((∃ b'',
                        v911 = Number b'' ∧
                        ((∃ i'6',
                            v907 = Number i'6' ∧
                            (v912 = [] ∧
                             (FLOOKUP s.refs ptr'6' = none ∧ Rabort Rtype_error = err ∨
                              ∃ v1,
                                FLOOKUP s.refs ptr'6' = some v1 ∧
                                ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                 (∃ f bs,
                                    v1 = ByteArray f bs ∧ (∀ w : word8, ¬(0 ≤ i'6') ∨ ¬(i'6' < int_of_num (List.length bs)) ∨ b'' ≠ int_of_num (w2n w)) ∧
                                    Rabort Rtype_error = err) ∨
                                 (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                 ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                             ∃ v943 v944, v912 = v943::v944 ∧ Rabort Rtype_error = err)) ∨
                         (∃ v935, v907 = Word64 v935 ∧ Rabort Rtype_error = err) ∨
                         (∃ v936 v937, v907 = Block v936 v937 ∧ Rabort Rtype_error = err) ∨
                         (∃ v938, v907 = CodePtr v938 ∧ Rabort Rtype_error = err) ∨
                         ∃ v939 v940, v907 = RefPtr v939 v940 ∧ Rabort Rtype_error = err)) ∨
                     (∃ v921, v911 = Word64 v921 ∧ Rabort Rtype_error = err) ∨
                     (∃ v922 v923, v911 = Block v922 v923 ∧ Rabort Rtype_error = err) ∨
                     (∃ v924, v911 = CodePtr v924 ∧ Rabort Rtype_error = err) ∨
                     ∃ v925 v926, v911 = RefPtr v925 v926 ∧ Rabort Rtype_error = err)))) ∨
           v64 = DerefBit ∧
           ((∃ v956, v = Number v956 ∧ Rabort Rtype_error = err) ∨ (∃ v957, v = Word64 v957 ∧ Rabort Rtype_error = err) ∨
            (∃ v958 v959, v = Block v958 v959 ∧ Rabort Rtype_error = err) ∨
            (∃ v960, v = CodePtr v960 ∧ Rabort Rtype_error = err) ∨
            ∃ v961 ptr'7',
              v = RefPtr v961 ptr'7' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v965 v966,
                 vs1 = v965::v966 ∧
                 ((∃ i'7',
                     v965 = Number i'7' ∧
                     (v966 = [] ∧
                      (FLOOKUP s.refs ptr'7' = none ∧ Rabort Rtype_error = err ∨
                       ∃ v1,
                         FLOOKUP s.refs ptr'7' = some v1 ∧
                         ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                          (∃ v13 ws,
                             v1 = ByteArray v13 ws ∧ (¬(0 ≤ i'7') ∨ ¬(i'7' < int_of_num (8 * List.length ws))) ∧ Rabort Rtype_error = err) ∨
                          (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                          ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                      ∃ v983 v984, v966 = v983::v984 ∧ Rabort Rtype_error = err)) ∨
                  (∃ v975, v965 = Word64 v975 ∧ Rabort Rtype_error = err) ∨
                  (∃ v976 v977, v965 = Block v976 v977 ∧ Rabort Rtype_error = err) ∨
                  (∃ v978, v965 = CodePtr v978 ∧ Rabort Rtype_error = err) ∨
                  ∃ v979 v980, v965 = RefPtr v979 v980 ∧ Rabort Rtype_error = err))) ∨
           v64 = UpdateBit ∧
           ((∃ v996, v = Number v996 ∧ Rabort Rtype_error = err) ∨ (∃ v997, v = Word64 v997 ∧ Rabort Rtype_error = err) ∨
            (∃ v998 v999, v = Block v998 v999 ∧ Rabort Rtype_error = err) ∨
            (∃ v1000, v = CodePtr v1000 ∧ Rabort Rtype_error = err) ∨
            ∃ v1001 ptr'8',
              v = RefPtr v1001 ptr'8' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v1005 v1006,
                 vs1 = v1005::v1006 ∧
                 (v1006 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v'' v1010,
                    v1006 = v''::v1010 ∧
                    ((∃ i'8',
                        v1005 = Number i'8' ∧
                        (v1010 = [] ∧
                         (FLOOKUP s.refs ptr'8' = none ∧ Rabort Rtype_error = err ∨
                          ∃ v2,
                            FLOOKUP s.refs ptr'8' = some v2 ∧
                            ((∃ v13, v2 = ValueArray v13 ∧ Rabort Rtype_error = err) ∨
                             (∃ f bs,
                                v2 = ByteArray f bs ∧
                                (¬(0 ≤ i'8') ∨ ¬(i'8' < int_of_num (8 * List.length bs)) ∨ v'' ≠ Boolv True ∧ v'' ≠ Boolv False) ∧
                                Rabort Rtype_error = err) ∨ (∃ v16 v17, v2 = bvlSem.Thunk v16 v17 ∧ Rabort Rtype_error = err) ∨
                             ∃ v18 v19 v20 v21 v22, v2 = MutBlock v18 v19 v20 v21 v22 ∧ Rabort Rtype_error = err)) ∨
                         ∃ v1027 v1028, v1010 = v1027::v1028 ∧ Rabort Rtype_error = err)) ∨
                     (∃ v1019, v1005 = Word64 v1019 ∧ Rabort Rtype_error = err) ∨
                     (∃ v1020 v1021, v1005 = Block v1020 v1021 ∧ Rabort Rtype_error = err) ∨
                     (∃ v1022, v1005 = CodePtr v1022 ∧ Rabort Rtype_error = err) ∨
                     ∃ v1023 v1024, v1005 = RefPtr v1023 v1024 ∧ Rabort Rtype_error = err)))) ∨
           v64 = ConcatByteVec ∧
           (vs1 = [] ∧
            (option_some fun wss => ∃ ps,
               v_to_list v = some (List.map (RefPtr True) ps) ∧ List.map (FLOOKUP s.refs) ps = List.map (some ∘ ByteArray True) wss) = none ∧
            Rabort Rtype_error = err ∨ ∃ v1035 v1036, vs1 = v1035::v1036 ∧ Rabort Rtype_error = err) ∨
           (∃ v570,
              v64 = CopyWord v570 ∧
              (v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃ v1043 v1044,
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v1047 v1048,
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃ len'',
                          v1047 = Number len'' ∧
                          ((∃ srcoff',
                              v1043 = Number srcoff' ∧
                              ((∃ v1088, v = Number v1088 ∧ Rabort Rtype_error = err) ∨
                               (∃ v1089, v = Word64 v1089 ∧ Rabort Rtype_error = err) ∨
                               (∃ tag'6' ws',
                                  v = Block tag'6' ws' ∧ copy_array (ws',srcoff') len'' none = none ∧
                                  Rabort Rtype_error = err) ∨ (∃ v1092, v = CodePtr v1092 ∧ Rabort Rtype_error = err) ∨
                               ∃ v1093 src',
                                 v = RefPtr v1093 src' ∧
                                 (FLOOKUP s.refs src' = none ∧ Rabort Rtype_error = err ∨
                                  ∃ v1,
                                    FLOOKUP s.refs src' = some v1 ∧
                                    ((∃ ws,
                                        v1 = ValueArray ws ∧ copy_array (ws,srcoff') len'' none = none ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                     (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)))) ∨
                           (∃ v1075, v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃ v1076 v1077, v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃ v1078, v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃ v1079 v1080, v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃ v1061, v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃ v1062 v1063, v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃ v1064, v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃ v1065 v1066, v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃ v1051 v1052,
                        v1048 = v1051::v1052 ∧
                        ((∃ v1102, v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1103, v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1104 v1105, v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1106, v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃ v1107 dst,
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃ v1111 v1112,
                              v1052 = v1111::v1112 ∧
                              ((∃ dstoff,
                                  v1111 = Number dstoff ∧
                                  ((∃ len',
                                      v1047 = Number len' ∧
                                      ((∃ srcoff,
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧ Rabort Rtype_error = err ∨
                                           ∃ v1157 v1158, v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃ v1149, v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃ v1150 v1151, v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃ v1152, v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃ v1153 v1154, v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃ v1135, v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v1136 v1137, v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v1138, v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃ v1139 v1140, v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃ v1121, v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃ v1122 v1123, v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃ v1124, v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃ v1125 v1126, v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))) ∨
               ¬v570 ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨
                ∃ v1043 v1044,
                  vs1 = v1043::v1044 ∧
                  (v1044 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v1047 v1048,
                     v1044 = v1047::v1048 ∧
                     (v1048 = [] ∧
                      ((∃ len'',
                          v1047 = Number len'' ∧
                          ((∃ srcoff', v1043 = Number srcoff' ∧ Rabort Rtype_error = err) ∨
                           (∃ v1075, v1043 = Word64 v1075 ∧ Rabort Rtype_error = err) ∨
                           (∃ v1076 v1077, v1043 = Block v1076 v1077 ∧ Rabort Rtype_error = err) ∨
                           (∃ v1078, v1043 = CodePtr v1078 ∧ Rabort Rtype_error = err) ∨
                           ∃ v1079 v1080, v1043 = RefPtr v1079 v1080 ∧ Rabort Rtype_error = err)) ∨
                       (∃ v1061, v1047 = Word64 v1061 ∧ Rabort Rtype_error = err) ∨
                       (∃ v1062 v1063, v1047 = Block v1062 v1063 ∧ Rabort Rtype_error = err) ∨
                       (∃ v1064, v1047 = CodePtr v1064 ∧ Rabort Rtype_error = err) ∨
                       ∃ v1065 v1066, v1047 = RefPtr v1065 v1066 ∧ Rabort Rtype_error = err) ∨
                      ∃ v1051 v1052,
                        v1048 = v1051::v1052 ∧
                        ((∃ v1102, v1051 = Number v1102 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1103, v1051 = Word64 v1103 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1104 v1105, v1051 = Block v1104 v1105 ∧ Rabort Rtype_error = err) ∨
                         (∃ v1106, v1051 = CodePtr v1106 ∧ Rabort Rtype_error = err) ∨
                         ∃ v1107 dst,
                           v1051 = RefPtr v1107 dst ∧
                           (v1052 = [] ∧ Rabort Rtype_error = err ∨
                            ∃ v1111 v1112,
                              v1052 = v1111::v1112 ∧
                              ((∃ dstoff,
                                  v1111 = Number dstoff ∧
                                  ((∃ len',
                                      v1047 = Number len' ∧
                                      ((∃ srcoff,
                                          v1043 = Number srcoff ∧
                                          (v1112 = [] ∧
                                           ((∃ v1166, v = Number v1166 ∧ Rabort Rtype_error = err) ∨
                                            (∃ v1167, v = Word64 v1167 ∧ Rabort Rtype_error = err) ∨
                                            (∃ tag'5' ws,
                                               v = Block tag'5' ws ∧
                                               (FLOOKUP s.refs dst = none ∧ Rabort Rtype_error = err ∨
                                                ∃ v1,
                                                  FLOOKUP s.refs dst = some v1 ∧
                                                  ((∃ ds,
                                                      v1 = ValueArray ds ∧
                                                      copy_array (ws,srcoff) len' (some (ds,dstoff)) = none ∧
                                                      Rabort Rtype_error = err) ∨
                                                   (∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                                                   (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                                   ∃ v17 v18 v19 v20 v21,
                                                     v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                                            (∃ v1170, v = CodePtr v1170 ∧ Rabort Rtype_error = err) ∨
                                            ∃ v1171 src,
                                              v = RefPtr v1171 src ∧
                                              (FLOOKUP s.refs src = none ∧ Rabort Rtype_error = err ∨
                                               ∃ v5,
                                                 FLOOKUP s.refs src = some v5 ∧
                                                 ((∃ ws,
                                                     v5 = ValueArray ws ∧
                                                     (FLOOKUP s.refs dst = none ∧ Rabort Rtype_error = err ∨
                                                      ∃ v27,
                                                        FLOOKUP s.refs dst = some v27 ∧
                                                        ((∃ ds,
                                                            v27 = ValueArray ds ∧
                                                            copy_array (ws,srcoff) len' (some (ds,dstoff)) = none ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃ v39 v40, v27 = ByteArray v39 v40 ∧ Rabort Rtype_error = err) ∨
                                                         (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃ v43 v44 v45 v46 v47,
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃ v17 v18, v5 = ByteArray v17 v18 ∧ Rabort Rtype_error = err) ∨
                                                  (∃ v19 v20, v5 = bvlSem.Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃ v21 v22 v23 v24 v25,
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err))) ∨
                                           ∃ v1157 v1158, v1112 = v1157::v1158 ∧ Rabort Rtype_error = err)) ∨
                                       (∃ v1149, v1043 = Word64 v1149 ∧ Rabort Rtype_error = err) ∨
                                       (∃ v1150 v1151, v1043 = Block v1150 v1151 ∧ Rabort Rtype_error = err) ∨
                                       (∃ v1152, v1043 = CodePtr v1152 ∧ Rabort Rtype_error = err) ∨
                                       ∃ v1153 v1154, v1043 = RefPtr v1153 v1154 ∧ Rabort Rtype_error = err)) ∨
                                   (∃ v1135, v1047 = Word64 v1135 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v1136 v1137, v1047 = Block v1136 v1137 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v1138, v1047 = CodePtr v1138 ∧ Rabort Rtype_error = err) ∨
                                   ∃ v1139 v1140, v1047 = RefPtr v1139 v1140 ∧ Rabort Rtype_error = err)) ∨
                               (∃ v1121, v1111 = Word64 v1121 ∧ Rabort Rtype_error = err) ∨
                               (∃ v1122 v1123, v1111 = Block v1122 v1123 ∧ Rabort Rtype_error = err) ∨
                               (∃ v1124, v1111 = CodePtr v1124 ∧ Rabort Rtype_error = err) ∨
                               ∃ v1125 v1126, v1111 = RefPtr v1125 v1126 ∧ Rabort Rtype_error = err)))))))) ∨
           (∃ v571,
              v64 = CopyByte v571 ∧
              (v571 ∧
               ((∃ v1184, v = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃ v1185, v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃ v1186 v1187, v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃ v1188, v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃ v1189 src'',
                  v = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v1193 v1194,
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃ v1197 v1198,
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃ len'4',
                             v1197 = Number len'4' ∧
                             ((∃ srcoff'3',
                                 v1193 = Number srcoff'3' ∧
                                 (FLOOKUP s.refs src'' = none ∧ Rabort Rtype_error = err ∨
                                  ∃ v1,
                                    FLOOKUP s.refs src'' = some v1 ∧
                                    ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                                     (∃ v13 ws,
                                        v1 = ByteArray v13 ws ∧ copy_array (ws,srcoff'3') len'4' none = none ∧
                                        Rabort Rtype_error = err) ∨
                                     (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                                     ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err))) ∨
                              (∃ v1225, v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃ v1226 v1227, v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃ v1228, v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃ v1229 v1230, v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃ v1211, v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃ v1212 v1213, v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃ v1214, v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃ v1215 v1216, v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃ v1201 v1202,
                           v1198 = v1201::v1202 ∧
                           ((∃ v1238, v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1239, v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1240 v1241, v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1242, v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃ v1243 dst',
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃ v1247 v1248,
                                 v1202 = v1247::v1248 ∧
                                 ((∃ dstoff',
                                     v1247 = Number dstoff' ∧
                                     ((∃ len'3',
                                         v1197 = Number len'3' ∧
                                         ((∃ srcoff'',
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧ Rabort Rtype_error = err ∨
                                              ∃ v1293 v1294, v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃ v1285, v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃ v1286 v1287, v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃ v1288, v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃ v1289 v1290, v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃ v1271, v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃ v1272 v1273, v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃ v1274, v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃ v1275 v1276, v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃ v1257, v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃ v1258 v1259, v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃ v1260, v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃ v1261 v1262, v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))) ∨
               ¬v571 ∧
               ((∃ v1184, v = Number v1184 ∧ Rabort Rtype_error = err) ∨
                (∃ v1185, v = Word64 v1185 ∧ Rabort Rtype_error = err) ∨
                (∃ v1186 v1187, v = Block v1186 v1187 ∧ Rabort Rtype_error = err) ∨
                (∃ v1188, v = CodePtr v1188 ∧ Rabort Rtype_error = err) ∨
                ∃ v1189 src'',
                  v = RefPtr v1189 src'' ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v1193 v1194,
                     vs1 = v1193::v1194 ∧
                     (v1194 = [] ∧ Rabort Rtype_error = err ∨
                      ∃ v1197 v1198,
                        v1194 = v1197::v1198 ∧
                        (v1198 = [] ∧
                         ((∃ len'4',
                             v1197 = Number len'4' ∧
                             ((∃ srcoff'3', v1193 = Number srcoff'3' ∧ Rabort Rtype_error = err) ∨
                              (∃ v1225, v1193 = Word64 v1225 ∧ Rabort Rtype_error = err) ∨
                              (∃ v1226 v1227, v1193 = Block v1226 v1227 ∧ Rabort Rtype_error = err) ∨
                              (∃ v1228, v1193 = CodePtr v1228 ∧ Rabort Rtype_error = err) ∨
                              ∃ v1229 v1230, v1193 = RefPtr v1229 v1230 ∧ Rabort Rtype_error = err)) ∨
                          (∃ v1211, v1197 = Word64 v1211 ∧ Rabort Rtype_error = err) ∨
                          (∃ v1212 v1213, v1197 = Block v1212 v1213 ∧ Rabort Rtype_error = err) ∨
                          (∃ v1214, v1197 = CodePtr v1214 ∧ Rabort Rtype_error = err) ∨
                          ∃ v1215 v1216, v1197 = RefPtr v1215 v1216 ∧ Rabort Rtype_error = err) ∨
                         ∃ v1201 v1202,
                           v1198 = v1201::v1202 ∧
                           ((∃ v1238, v1201 = Number v1238 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1239, v1201 = Word64 v1239 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1240 v1241, v1201 = Block v1240 v1241 ∧ Rabort Rtype_error = err) ∨
                            (∃ v1242, v1201 = CodePtr v1242 ∧ Rabort Rtype_error = err) ∨
                            ∃ v1243 dst',
                              v1201 = RefPtr v1243 dst' ∧
                              (v1202 = [] ∧ Rabort Rtype_error = err ∨
                               ∃ v1247 v1248,
                                 v1202 = v1247::v1248 ∧
                                 ((∃ dstoff',
                                     v1247 = Number dstoff' ∧
                                     ((∃ len'3',
                                         v1197 = Number len'3' ∧
                                         ((∃ srcoff'',
                                             v1193 = Number srcoff'' ∧
                                             (v1248 = [] ∧
                                              (FLOOKUP s.refs src'' = none ∧ Rabort Rtype_error = err ∨
                                               ∃ v5,
                                                 FLOOKUP s.refs src'' = some v5 ∧
                                                 ((∃ v16, v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                                                  (∃ v17 ws,
                                                     v5 = ByteArray v17 ws ∧
                                                     (FLOOKUP s.refs dst' = none ∧ Rabort Rtype_error = err ∨
                                                      ∃ v27,
                                                        FLOOKUP s.refs dst' = some v27 ∧
                                                        ((∃ v38, v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                                         (∃ fl ds,
                                                            v27 = ByteArray fl ds ∧
                                                            copy_array (ws,srcoff'') len'3' (some (ds,dstoff')) = none ∧
                                                            Rabort Rtype_error = err) ∨
                                                         (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                                         ∃ v43 v44 v45 v46 v47,
                                                           v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                                                  (∃ v19 v20, v5 = bvlSem.Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                                                  ∃ v21 v22 v23 v24 v25,
                                                    v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                                              ∃ v1293 v1294, v1248 = v1293::v1294 ∧ Rabort Rtype_error = err)) ∨
                                          (∃ v1285, v1193 = Word64 v1285 ∧ Rabort Rtype_error = err) ∨
                                          (∃ v1286 v1287, v1193 = Block v1286 v1287 ∧ Rabort Rtype_error = err) ∨
                                          (∃ v1288, v1193 = CodePtr v1288 ∧ Rabort Rtype_error = err) ∨
                                          ∃ v1289 v1290, v1193 = RefPtr v1289 v1290 ∧ Rabort Rtype_error = err)) ∨
                                      (∃ v1271, v1197 = Word64 v1271 ∧ Rabort Rtype_error = err) ∨
                                      (∃ v1272 v1273, v1197 = Block v1272 v1273 ∧ Rabort Rtype_error = err) ∨
                                      (∃ v1274, v1197 = CodePtr v1274 ∧ Rabort Rtype_error = err) ∨
                                      ∃ v1275 v1276, v1197 = RefPtr v1275 v1276 ∧ Rabort Rtype_error = err)) ∨
                                  (∃ v1257, v1247 = Word64 v1257 ∧ Rabort Rtype_error = err) ∨
                                  (∃ v1258 v1259, v1247 = Block v1258 v1259 ∧ Rabort Rtype_error = err) ∨
                                  (∃ v1260, v1247 = CodePtr v1260 ∧ Rabort Rtype_error = err) ∨
                                  ∃ v1261 v1262, v1247 = RefPtr v1261 v1262 ∧ Rabort Rtype_error = err))))))))) ∨
           v64 = FromListByte ∧
           (vs1 = [] ∧ (option_some fun ns => v_to_list v = some (List.map (Number ∘ int_of_num) ns) ∧ EVERY (fun n => n < 256) ns) = none ∧
            Rabort Rtype_error = err ∨ ∃ v1301 v1302, vs1 = v1301::v1302 ∧ Rabort Rtype_error = err) ∨
           v64 = ToListByte ∧
           ((∃ v1314, v = Number v1314 ∧ Rabort Rtype_error = err) ∨
            (∃ v1315, v = Word64 v1315 ∧ Rabort Rtype_error = err) ∨
            (∃ v1316 v1317, v = Block v1316 v1317 ∧ Rabort Rtype_error = err) ∨
            (∃ v1318, v = CodePtr v1318 ∧ Rabort Rtype_error = err) ∨
            ∃ v1319 ptr'9',
              v = RefPtr v1319 ptr'9' ∧
              (vs1 = [] ∧
               (FLOOKUP s.refs ptr'9' = none ∧ Rabort Rtype_error = err ∨
                ∃ v1,
                  FLOOKUP s.refs ptr'9' = some v1 ∧
                  ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                   (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                   ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
               ∃ v1323 v1324, vs1 = v1323::v1324 ∧ Rabort Rtype_error = err)) ∨
           v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨ v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
           (∃ b'3' cmp,
              v64 = StringCmp b'3' cmp ∧
              ((∃ v1336, v = Number v1336 ∧ Rabort Rtype_error = err) ∨
               (∃ v1337, v = Word64 v1337 ∧ Rabort Rtype_error = err) ∨
               (∃ v1338 v1339, v = Block v1338 v1339 ∧ Rabort Rtype_error = err) ∨
               (∃ v1340, v = CodePtr v1340 ∧ Rabort Rtype_error = err) ∨
               ∃ v1341 s1,
                 v = RefPtr v1341 s1 ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v1345 v1346,
                    vs1 = v1345::v1346 ∧
                    ((∃ v1354, v1345 = Number v1354 ∧ Rabort Rtype_error = err) ∨
                     (∃ v1355, v1345 = Word64 v1355 ∧ Rabort Rtype_error = err) ∨
                     (∃ v1356 v1357, v1345 = Block v1356 v1357 ∧ Rabort Rtype_error = err) ∨
                     (∃ v1358, v1345 = CodePtr v1358 ∧ Rabort Rtype_error = err) ∨
                     ∃ v1359 s2,
                       v1345 = RefPtr v1359 s2 ∧
                       (v1346 = [] ∧
                        (FLOOKUP s.refs s1 = none ∧ Rabort Rtype_error = err ∨
                         ∃ v5,
                           FLOOKUP s.refs s1 = some v5 ∧
                           ((∃ v16, v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                            (∃ v17 ws1,
                               v5 = ByteArray v17 ws1 ∧
                               (FLOOKUP s.refs s2 = none ∧ Rabort Rtype_error = err ∨
                                ∃ v27,
                                  FLOOKUP s.refs s2 = some v27 ∧
                                  ((∃ v38, v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                   (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                   ∃ v43 v44 v45 v46 v47, v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                            (∃ v19 v20, v5 = bvlSem.Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                            ∃ v21 v22 v23 v24 v25, v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                        ∃ v1363 v1364, v1346 = v1363::v1364 ∧ Rabort Rtype_error = err))))) ∨
           v64 = XorByte ∧
           ((∃ v1376, v = Number v1376 ∧ Rabort Rtype_error = err) ∨
            (∃ v1377, v = Word64 v1377 ∧ Rabort Rtype_error = err) ∨
            (∃ v1378 v1379, v = Block v1378 v1379 ∧ Rabort Rtype_error = err) ∨
            (∃ v1380, v = CodePtr v1380 ∧ Rabort Rtype_error = err) ∨
            ∃ v1381 dst'',
              v = RefPtr v1381 dst'' ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v1385 v1386,
                 vs1 = v1385::v1386 ∧
                 ((∃ v1394, v1385 = Number v1394 ∧ Rabort Rtype_error = err) ∨
                  (∃ v1395, v1385 = Word64 v1395 ∧ Rabort Rtype_error = err) ∨
                  (∃ v1396 v1397, v1385 = Block v1396 v1397 ∧ Rabort Rtype_error = err) ∨
                  (∃ v1398, v1385 = CodePtr v1398 ∧ Rabort Rtype_error = err) ∨
                  ∃ v1399 src'3',
                    v1385 = RefPtr v1399 src'3' ∧
                    (v1386 = [] ∧
                     (FLOOKUP s.refs src'3' = none ∧ Rabort Rtype_error = err ∨
                      ∃ v5,
                        FLOOKUP s.refs src'3' = some v5 ∧
                        ((∃ v16, v5 = ValueArray v16 ∧ Rabort Rtype_error = err) ∨
                         (∃ v17 ws,
                            v5 = ByteArray v17 ws ∧
                            (FLOOKUP s.refs dst'' = none ∧ Rabort Rtype_error = err ∨
                             ∃ v27,
                               FLOOKUP s.refs dst'' = some v27 ∧
                               ((∃ v38, v27 = ValueArray v38 ∧ Rabort Rtype_error = err) ∨
                                (∃ fl ds, v27 = ByteArray fl ds ∧ xor_bytes ws ds = none ∧ Rabort Rtype_error = err) ∨
                                (∃ v41 v42, v27 = bvlSem.Thunk v41 v42 ∧ Rabort Rtype_error = err) ∨
                                ∃ v43 v44 v45 v46 v47, v27 = MutBlock v43 v44 v45 v46 v47 ∧ Rabort Rtype_error = err))) ∨
                         (∃ v19 v20, v5 = bvlSem.Thunk v19 v20 ∧ Rabort Rtype_error = err) ∨
                         ∃ v21 v22 v23 v24 v25, v5 = MutBlock v21 v22 v23 v24 v25 ∧ Rabort Rtype_error = err)) ∨
                     ∃ v1403 v1404, v1386 = v1403::v1404 ∧ Rabort Rtype_error = err)))) ∨
           v64 = BoundsCheckArray ∧
           ((∃ v12, v = Number v12 ∧ Rabort Rtype_error = err) ∨ (∃ v22, v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃ v23 v24, v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃ v25, v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃ v26 ptr,
              v = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v30 v31,
                 vs1 = v30::v31 ∧
                 ((∃ i, v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = none ∧ Rabort Rtype_error = err ∨
                         ∃ v1,
                           FLOOKUP s.refs ptr = some v1 ∧
                           ((∃ v13 v14, v1 = ByteArray v13 v14 ∧ Rabort Rtype_error = err) ∨
                            (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃ v48 v49, v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃ v40, v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃ v41 v42, v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃ v43, v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃ v44 v45, v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           v64 = BoundsCheckBit ∧
           ((∃ v14, v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃ v22, v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
            (∃ v23 v24, v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
            (∃ v25, v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
            ∃ v26 ptr,
              v = RefPtr v26 ptr ∧
              (vs1 = [] ∧ Rabort Rtype_error = err ∨
               ∃ v30 v31,
                 vs1 = v30::v31 ∧
                 ((∃ i, v30 = Number i ∧
                       (v31 = [] ∧
                        (FLOOKUP s.refs ptr = none ∧ Rabort Rtype_error = err ∨
                         ∃ v1,
                           FLOOKUP s.refs ptr = some v1 ∧
                           ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                            (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                            ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                        ∃ v48 v49, v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                  (∃ v40, v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                  (∃ v41 v42, v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                  (∃ v43, v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                  ∃ v44 v45, v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err))) ∨
           (∃ v574,
              v64 = BoundsCheckByte v574 ∧
              ((∃ v14, v = Number v14 ∧ Rabort Rtype_error = err) ∨ (∃ v22, v = Word64 v22 ∧ Rabort Rtype_error = err) ∨
               (∃ v23 v24, v = Block v23 v24 ∧ Rabort Rtype_error = err) ∨
               (∃ v25, v = CodePtr v25 ∧ Rabort Rtype_error = err) ∨
               ∃ v26 ptr,
                 v = RefPtr v26 ptr ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v30 v31,
                    vs1 = v30::v31 ∧
                    ((∃ i, v30 = Number i ∧
                          (v31 = [] ∧
                           (FLOOKUP s.refs ptr = none ∧ Rabort Rtype_error = err ∨
                            ∃ v1,
                              FLOOKUP s.refs ptr = some v1 ∧
                              ((∃ v12, v1 = ValueArray v12 ∧ Rabort Rtype_error = err) ∨
                               (∃ v15 v16, v1 = bvlSem.Thunk v15 v16 ∧ Rabort Rtype_error = err) ∨
                               ∃ v17 v18 v19 v20 v21, v1 = MutBlock v17 v18 v19 v20 v21 ∧ Rabort Rtype_error = err)) ∨
                           ∃ v48 v49, v31 = v48::v49 ∧ Rabort Rtype_error = err)) ∨
                     (∃ v40, v30 = Word64 v40 ∧ Rabort Rtype_error = err) ∨
                     (∃ v41 v42, v30 = Block v41 v42 ∧ Rabort Rtype_error = err) ∨
                     (∃ v43, v30 = CodePtr v43 ∧ Rabort Rtype_error = err) ∨
                     ∃ v44 v45, v30 = RefPtr v44 v45 ∧ Rabort Rtype_error = err)))) ∨
           (∃ v575 v576, v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨
           v64 = UpdateCons ∧ Rabort Rtype_error = err ∨ v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨
           v64 = ConfigGC ∧
           (vs1 = [] ∧ Rabort Rtype_error = err ∨
            ∃ v1411 v1412,
              vs1 = v1411::v1412 ∧
              ((∃ v1420,
                  v1411 = Number v1420 ∧
                  ((∃ v1434 v1443 v1444, v = Number v1434 ∧ v1412 = v1443::v1444 ∧ Rabort Rtype_error = err) ∨
                   (∃ v1435, v = Word64 v1435 ∧ Rabort Rtype_error = err) ∨
                   (∃ v1436 v1437, v = Block v1436 v1437 ∧ Rabort Rtype_error = err) ∨
                   (∃ v1438, v = CodePtr v1438 ∧ Rabort Rtype_error = err) ∨
                   ∃ v1439 v1440, v = RefPtr v1439 v1440 ∧ Rabort Rtype_error = err)) ∨
               (∃ v1421, v1411 = Word64 v1421 ∧ Rabort Rtype_error = err) ∨
               (∃ v1422 v1423, v1411 = Block v1422 v1423 ∧ Rabort Rtype_error = err) ∨
               (∃ v1424, v1411 = CodePtr v1424 ∧ Rabort Rtype_error = err) ∨
               ∃ v1425 v1426, v1411 = RefPtr v1425 v1426 ∧ Rabort Rtype_error = err)))) ∨
       op = Install ∧ do_install (α := bvlSem.v) (v::vs1) s = Rerr err ∨
       ∃ v65,
         op = ThunkOp v65 ∧
         (match v65 with
          | ast.AllocThunk m =>
              if bad_thunk_update m v s.refs then
                match vs1 with | [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (match vs1 with
                 | [] =>
                     Rval
                       (RefPtr False (LEAST (fun ptr => ptr ∉ FDOM s.refs)),
                        { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), bvlSem.Thunk m v) })
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | ast.UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (fun v' v31 =>
                 v_CASE v (fun v39 => Rerr (Rabort Rtype_error)) (fun v40 => Rerr (Rabort Rtype_error))
                   (fun v41 v42 => Rerr (Rabort Rtype_error)) (fun v43 => Rerr (Rabort Rtype_error))
                   (fun v44 =>
                      if v44 then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v' s.refs then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (fun ptr =>
                           match v31 with
                           | [] =>
                               (match FLOOKUP s.refs ptr with
                                | none => Rerr (Rabort Rtype_error)
                                | some (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk NotEvaluated v17) => Rval (bvlSem.Unit,{ s with refs := FUPDATE s.refs (ptr, bvlSem.Thunk m' v') })
                                | some (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ast.ForceThunk => Rerr (Rabort Rtype_error)) = Rerr err
    do_app op vs s = Rerr err ↔
      vs = [] ∧
      ((∃ n'6', op = Label n'6' ∧ n'6' ∉ sptree.domain s.code ∧ Rabort Rtype_error = err) ∨
       (∃ n'7', op = FFI n'7' ∧ Rabort Rtype_error = err) ∨
       (∃ v60, op = IntOp v60 ∧ do_int_app v60 [] = none ∧ Rabort Rtype_error = err) ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop [] = none ∧ Rabort Rtype_error = err) ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ n'', v62 = ElemAt n'' ∧ Rabort Rtype_error = err) ∨
           (∃ n'5' l', v62 = TagLenEq n'5' l' ∧ Rabort Rtype_error = err) ∨ (∃ l, v62 = LenEq l ∧ Rabort Rtype_error = err) ∨
           (∃ n'4', v62 = TagEq n'4' ∧ Rabort Rtype_error = err) ∨ v62 = LengthBlock ∧ Rabort Rtype_error = err ∨
           (∃ test, v62 = BoolTest test ∧ Rabort Rtype_error = err) ∨ v62 = BoolNot ∧ Rabort Rtype_error = err ∨
           v62 = BoundsCheckBlock ∧ Rabort Rtype_error = err ∨ (∃ tag', v62 = ConsExtend tag' ∧ Rabort Rtype_error = err) ∨
           (∃ n'3', v62 = FromList n'3' ∧ Rabort Rtype_error = err) ∨ v62 = ListAppend ∧ Rabort Rtype_error = err ∨
           (∃ v206, v62 = Constant v206 ∧ Rabort Rtype_error = err) ∨ v62 = closLang.Equal ∧ Rabort Rtype_error = err ∨
           v62 = PolyCompare ∧ Rabort Rtype_error = err ∨ v62 = PtrEqual ∧ Rabort Rtype_error = err ∨
           ∃ v207, v62 = EqualConst v207 ∧ Rabort Rtype_error = err)) ∨
       (∃ v63,
          op = GlobOp v63 ∧
          ((∃ n, v63 = Global n ∧
                (closSem.get_global n s.globals = none ∧ Rabort Rtype_error = err ∨
                 closSem.get_global n s.globals = some none ∧ Rabort Rtype_error = err)) ∨
           (∃ v522, v63 = SetGlobal v522 ∧ Rabort Rtype_error = err) ∨ v63 = AllocGlobal ∧ Rabort Rtype_error = err ∨
           v63 = GlobalsPtr ∧ Rabort Rtype_error = err ∨ v63 = SetGlobalsPtr ∧ Rabort Rtype_error = err)) ∨
       (∃ v64,
          op = MemOp v64 ∧
          (v64 = Update ∧ Rabort Rtype_error = err ∨ v64 = El ∧ Rabort Rtype_error = err ∨
           v64 = Length ∧ Rabort Rtype_error = err ∨ v64 = LengthByte ∧ Rabort Rtype_error = err ∨
           (∃ v568, v64 = RefByte v568 ∧ Rabort Rtype_error = err) ∨ v64 = RefArray ∧ Rabort Rtype_error = err ∨
           (∃ neq, v64 = ScanByte neq ∧ Rabort Rtype_error = err) ∨ v64 = DerefByte ∧ Rabort Rtype_error = err ∨
           v64 = UpdateByte ∧ Rabort Rtype_error = err ∨ v64 = DerefBit ∧ Rabort Rtype_error = err ∨
           v64 = UpdateBit ∧ Rabort Rtype_error = err ∨ v64 = ConcatByteVec ∧ Rabort Rtype_error = err ∨
           (∃ v570, v64 = CopyWord v570 ∧ Rabort Rtype_error = err) ∨
           (∃ v571, v64 = CopyByte v571 ∧ Rabort Rtype_error = err) ∨ v64 = FromListByte ∧ Rabort Rtype_error = err ∨
           v64 = ToListByte ∧ Rabort Rtype_error = err ∨ v64 = LengthByteVec ∧ Rabort Rtype_error = err ∨
           v64 = DerefByteVec ∧ Rabort Rtype_error = err ∨
           (∃ b'3' cmp, v64 = StringCmp b'3' cmp ∧ Rabort Rtype_error = err) ∨ v64 = XorByte ∧ Rabort Rtype_error = err ∨
           v64 = BoundsCheckArray ∧ Rabort Rtype_error = err ∨ v64 = BoundsCheckBit ∧ Rabort Rtype_error = err ∨
           (∃ v574, v64 = BoundsCheckByte v574 ∧ Rabort Rtype_error = err) ∨
           (∃ v575 v576, v64 = MutCons v575 v576 ∧ Rabort Rtype_error = err) ∨ v64 = UpdateCons ∧ Rabort Rtype_error = err ∨
           v64 = FinaliseCons ∧ Rabort Rtype_error = err ∨ v64 = ConfigGC ∧ Rabort Rtype_error = err)) ∨
       op = Install ∧ do_install (α := bvlSem.v) [] s = Rerr err ∨ ∃ v65, op = ThunkOp v65 ∧ Rabort Rtype_error = err) ∨
      ∃ v vs1,
        vs = v::vs1 ∧
        ((v = Boolv True ∨ v = Boolv False) ∨ nonemptyCases v vs1
            (fun v62 rest => (∃ test,
                v62 = BoolTest test ∧
                (vs1 = [] ∧ Rabort Rtype_error = err ∨
                 ∃ v2 v326,
                   vs1 = v2::v326 ∧
                   (v326 = [] ∧ Rabort Rtype_error = err ∨ ∃ v329 v330, v326 = v329::v330 ∧ Rabort Rtype_error = err))) ∨
             v62 = BoolNot ∧ (vs1 = [] ∧ Rabort Rtype_error = err ∨ ∃ v337 v338, vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨ rest)) ∧
        (v ≠ Boolv True ∧ v ≠ Boolv False ∨
         (v ≠ Boolv False ∨ nonemptyCases (Boolv False) vs1
            (fun v62 rest => (∃ test,
                 v62 = BoolTest test ∧
                 (vs1 = [] ∧ Rabort Rtype_error = err ∨
                  ∃ v2 l,
                    vs1 = v2::l ∧
                    ((v2 = Boolv True ∨ v2 = Boolv False) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                     ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                    (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
              (∃ v337 v338, v62 = BoolNot ∧ vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨ rest)) ∧
         (v = Boolv False ∨
          (v ≠ Boolv True ∨ nonemptyCases (Boolv True) vs1
            (fun v62 rest => (∃ test,
                  v62 = BoolTest test ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v2 l,
                     vs1 = v2::l ∧
                     ((v2 = Boolv True ∨ v2 = Boolv False) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                      ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                     (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
               (∃ v337 v338, v62 = BoolNot ∧ vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨ rest)) ∧
          (v = Boolv True ∨ nonemptyCases v vs1
            (fun v62 rest => (∃ test,
                  v62 = BoolTest test ∧
                  (vs1 = [] ∧ Rabort Rtype_error = err ∨
                   ∃ v2 l,
                     vs1 = v2::l ∧
                     ((v2 = Boolv True ∨ v2 = Boolv False) ∨ l = [] ∧ Rabort Rtype_error = err ∨
                      ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err) ∧
                     (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ ∃ v329 v330, l = v329::v330 ∧ Rabort Rtype_error = err))) ∨
               v62 = BoolNot ∧
               (vs1 = [] ∧ Rabort Rtype_error = err ∨ ∃ v337 v338, vs1 = v337::v338 ∧ Rabort Rtype_error = err) ∨ rest)))) := by
  open Aux.M10PartC in
  intro op vs s err nc
  have key : ∀ x xs P Q, nc x xs (valBool P Q) ↔
      if ∃ test, op = BlockOp (BoolTest test) then P else
      if op = BlockOp BoolNot then Q else do_app op (x::xs) s = Rerr err := by
    intro x xs P Q
    simp only [nc]
    clear nc
    cases op
    case FFI n =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.FFI.injEq,exists_eq_left',if_false]
      errVal x
      rename_i b p
      rcases xs with _|⟨y,ys⟩
      · errSimp
      · errVal y
        rename_i c q
        rcases ys with _|⟨z,zs⟩
        · errSimp
          generalize FLOOKUP s.refs p = r
          rcases r with _|(_|⟨f,l⟩|_|_) <;> simp [-eq_iff_iff,and_assoc]
          generalize FLOOKUP s.refs q = r
          rcases r with _|(_|⟨g,k⟩|_|_) <;> by_cases f <;> simp_all [-eq_iff_iff,and_assoc]
          by_cases g <;> simp_all
          cases call_FFI s.ffi (ExtCall n) l k <;> simp
        · errSimp
    case GlobOp m =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.GlobOp.injEq,exists_eq_left',if_false]
      rcases xs with _|⟨y,ys⟩
      · cases m
        case Global n =>
          errVal x
          errSimp
          rename_i i
          rcases closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals with _|_|_ <;> simp <;> try grind
        case SetGlobal n =>
          errSimp
          cases closSem.get_global n s.globals <;> simp
        case AllocGlobal => errVal x
        all_goals errSimp
      · cases m <;> errSimp
    case Label n =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.Label.injEq,exists_eq_left',if_false]
      simp [do_app,bvlSem.Error]
    case WordOp w =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.WordOp.injEq,exists_eq_left',if_false]
      simp [do_app,bvlSem.Error]
      split <;> simp_all
    case Install =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,true_and,if_false]
      simp [do_app]
    case ThunkOp t =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.ThunkOp.injEq,exists_eq_left',if_false]
      cases t
      case ForceThunk => simp [do_app,bvlSem.Error]
      case AllocThunk m =>
        cases xs <;> simp [do_app,bvlSem.Error]
      case UpdateThunk m =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩ <;> cases x <;> simp [do_app,bvlSem.Error,list_CASE,v_CASE]
        · rename_i b p
          by_cases hb : b <;> simp [hb]
          split <;> simp
          generalize FLOOKUP s.refs p = r
          rcases r with _|(_|_|⟨_|_,_⟩|_) <;> simp
    case IntOp m =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.IntOp.injEq,exists_eq_left',if_false]
      have plain (m : int_op) (l : List bvlSem.v)
          (h : ∀ op i j y, m = Smallnum op → l = [Number i,Number j,y] → False) :
          do_app (IntOp m) l s = Rerr err ↔ do_int_app m l = none ∧ Rabort Rtype_error = err := by
        cases m <;> simp only [do_app]
        all_goals first
          | (split <;> simp_all [bvlSem.Error]; done)
          | skip
        rename_i so
        split
        · exact False.elim (h so _ _ _ rfl rfl)
        · split <;> simp_all [bvlSem.Error]
      rcases xs with _|⟨y,_|⟨z,zs⟩⟩
      · rw [plain m _ (by simp)]; simp
      · rw [plain m _ (by simp)]; simp [and_assoc]
      · cases y
        all_goals try (rw [plain m _ (by simp)]; simp [-eq_iff_iff,and_assoc]; done)
        cases x
        all_goals try (rw [plain m _ (by simp)]; simp [-eq_iff_iff,and_assoc]; done)
        cases m
        all_goals try (rw [plain _ _ (by simp)]; simp [-eq_iff_iff,and_assoc]; done)
        rename_i j i so
        cases zs
        · errSimp
          rcases smallnum_witness_length s.refs z with _|n <;> simp
          rcases backendProps.bounded_smallnum_app (some n) so i j with _|_|_ <;> simp
        · rw [plain _ _ (by simp)]
          simp [and_assoc]
    case BlockOp m =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.BlockOp.injEq,exists_eq_left',valBool]
      cases m
      all_goals simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,true_and,if_false]
      case BoolTest => simp
      case BoolNot => simp
      case Cons => errSimp
      case ElemAt n =>
        rcases xs with _|⟨y,ys⟩
        · errVal x
          rename_i b p
          errSimp
          errLook (FLOOKUP s.refs p)
        · errSimp
      case TagLenEq => errVal x; cases xs <;> errSimp
      case LenEq => errVal x; cases xs <;> errSimp
      case TagEq => errVal x; cases xs <;> errSimp
      case LengthBlock => errVal x; cases xs <;> errSimp
      case BoundsCheckBlock =>
        errVal x
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          cases ys <;> errSimp
      case ConsExtend =>
        errVal x
        rcases xs with _|⟨y,_|⟨z,_|⟨w,ws⟩⟩⟩
        · errSimp
        · errSimp
        · errSimp
        · errVal w
          errVal z
          errVal y
      case FromList =>
        cases xs
        · errSimp
          errOpt (v_to_list x)
        · errSimp
      case ListAppend =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
          errOpt (v_to_list x)
          errOpt (v_to_list y)
        · errSimp
      case Constant => errSimp
      case Equal =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
          cases do_cmp s.refs x y <;> simp
        · errSimp
      case PolyCompare =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
          cases do_cmp s.refs x y <;> simp
        · errSimp
      case PtrEqual =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
          cases do_cmp s.refs x y <;> simp
        · errSimp
      case EqualConst c =>
        rcases xs with _|⟨y,ys⟩
        · cases c
          case Str =>
            errVal x
            rename_i b p
            errSimp
            generalize FLOOKUP s.refs p = r
            rcases r with _|(_|⟨f,l⟩|_|_) <;> simp [-eq_iff_iff,and_assoc]
            by_cases f <;> simp_all
          all_goals errVal x
        · errSimp
      case Build => errSimp
    case MemOp m =>
      simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,op.MemOp.injEq,exists_eq_left',if_false]
      cases m
      all_goals simp only [reduceCtorEq,false_and,exists_false,false_or,or_false,true_and,
        mem_op.RefByte.injEq,mem_op.CopyWord.injEq,mem_op.CopyByte.injEq,exists_eq_left']
      case Ref => errSimp
      case LengthByteVec => errSimp
      case DerefByteVec => errSimp
      case MutCons => errSimp
      case UpdateCons => errSimp
      case FinaliseCons => errSimp
      case Update =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
        · errVal y
          rcases zs with _|⟨w,ws⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case El =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errVal y
          errVal x
          · errSimp
            try grind
          · rename_i b p
            errSimp
            errLook (FLOOKUP s.refs p)
            try grind
        · errVal y
      case Length =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
          errLook (FLOOKUP s.refs p)
        · errSimp
      case LengthByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
          errLook (FLOOKUP s.refs p)
        · errSimp
      case RefArray =>
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errVal x
          all_goals (errSimp; try grind)
        · errVal x
          all_goals (errSimp; try grind)
      case DerefByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          rcases ys with _|⟨z,zs⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case DerefBit =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          rcases ys with _|⟨z,zs⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case ToListByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
          errLook (FLOOKUP s.refs p)
        · errSimp
      case BoundsCheckArray =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          rcases ys with _|⟨z,zs⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
          · errSimp
      case RefByte f =>
        by_cases hf : f <;> simp only [hf,true_and,false_and,false_or,or_false,not_true_eq_false,not_false_eq_true]
        · rcases xs with _|⟨y,ys⟩
          · errSimp
          · errVal y
            errVal x
            cases ys <;> errSimp
        · rcases xs with _|⟨y,ys⟩
          · errSimp
          · errVal y
            errVal x
            rename_i b i
            rcases ys with _|⟨z,zs⟩
            · errSimp
              try grind
            · errSimp
              by_cases h : ∃ w : word8, 0 ≤ i ∧ b = (w2n w : Int) <;> grind
      case ScanByte neq =>
        rcases xs with _|⟨y,_|⟨z,_|⟨w,ws⟩⟩⟩
        · errSimp
        · errSimp
        · errSimp
        · errVal w
          rename_i b p
          errVal z
          errVal y
          errVal x
          rcases ws with _|⟨u,us⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case UpdateByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
        · errVal z
          errVal y
          rcases zs with _|⟨w,ws⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case UpdateBit =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩
        · errSimp
        · errSimp
        · errVal y
          rcases zs with _|⟨w,ws⟩
          · errSimp
            errLook (FLOOKUP s.refs p)
            try grind
          · errSimp
      case ConcatByteVec =>
        cases xs
        · simp [do_app,bvlSem.Error]
          split <;> simp_all
        · errSimp
      case FromListByte =>
        cases xs
        · simp [do_app,bvlSem.Error,int_of_num]
          split <;> simp_all [Function.comp_def]
        · errSimp
      case StringCmp =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          rename_i c q
          cases ys
          · errSimp
            errLook (FLOOKUP s.refs p)
            errLook (FLOOKUP s.refs q)
          · errSimp
      case XorByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          rename_i c q
          cases ys
          · errSimp
            errLook (FLOOKUP s.refs q)
            errLook (FLOOKUP s.refs p)
            split <;> simp_all
          · errSimp
      case BoundsCheckBit =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          cases ys
          · errSimp
            errLook (FLOOKUP s.refs p)
          · errSimp
      case BoundsCheckByte =>
        errVal x
        rename_i b p
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          cases ys
          · errSimp
            errLook (FLOOKUP s.refs p)
          · errSimp
      case ConfigGC =>
        rcases xs with _|⟨y,ys⟩
        · errSimp
        · errVal y
          errVal x
          cases ys <;> errSimp
      case CopyWord f =>
        by_cases hf : f <;> simp only [hf]
        · rcases xs with _|⟨y,_|⟨z,_|⟨w,_|⟨u,us⟩⟩⟩⟩
          errPrune
          · errSimp
          · errSimp
          · errVal z
            errVal y
            errVal x
            · errSimp
              split <;> simp_all
            · rename_i b p
              errSimp
              errLook (FLOOKUP s.refs p)
              split <;> simp_all
          · errVal w
          · errVal w
            errVal u
            errVal z
            errVal y
            cases us
            · errVal x
            · errSimp
        · rcases xs with _|⟨y,_|⟨z,_|⟨w,_|⟨u,us⟩⟩⟩⟩
          errPrune
          · errSimp
          · errSimp
          · errVal z
            errVal y
            errVal x
          · errVal w
          · errVal w
            rename_i c q
            errVal u
            errVal z
            errVal y
            cases us
            · errVal x
              · errSimp
                errLook (FLOOKUP s.refs q)
                split <;> simp_all
              · rename_i b p
                errSimp
                errLook (FLOOKUP s.refs p)
                errLook (FLOOKUP s.refs q)
                split <;> simp_all
            · errSimp
      case CopyByte f =>
        by_cases hf : f <;> simp only [hf]
        · errPrune
          errVal x
          rename_i b p
          rcases xs with _|⟨y,_|⟨z,_|⟨w,_|⟨u,us⟩⟩⟩⟩
          errPrune
          · errSimp
          · errSimp
          · errVal z
            errVal y
            errSimp
            errLook (FLOOKUP s.refs p)
            try (split <;> simp_all)
          · errVal w
          · errVal w
            errVal u
            errVal z
            errVal y
            try (cases us <;> errSimp)
        · errPrune
          errVal x
          rename_i b p
          rcases xs with _|⟨y,_|⟨z,_|⟨w,_|⟨u,us⟩⟩⟩⟩
          errPrune
          · errSimp
          · errSimp
          · errVal z
            errVal y
          · errVal w
          · errVal w
            rename_i c q
            errVal u
            errVal z
            errVal y
            cases us
            · errSimp
              errLook (FLOOKUP s.refs p)
              errLook (FLOOKUP s.refs q)
              try (split <;> simp_all)
            · errSimp
  clear_value nc
  cases vs with
  | nil =>
    simp only [reduceCtorEq,false_and,exists_false,or_false,true_and]
    clear key nc
    cases op
    case IntOp i => cases i <;> simp [do_app,bvlSem.Error] <;> split <;> simp_all
    case BlockOp b => cases b <;> simp [do_app,bvlSem.Error]
    case MemOp m => cases m <;> simp [do_app,bvlSem.Error,-eq_iff_iff]
    case GlobOp g =>
      cases g <;> simp [do_app,bvlSem.Error]
      rename_i n
      rcases closSem.get_global n s.globals with _|_|_ <;> simp
    case ThunkOp m => cases m <;> simp [do_app,bvlSem.Error]
    all_goals simp [do_app,bvlSem.Error]
    all_goals split <;> simp_all
  | cons x xs =>
    simp only [reduceCtorEq,false_and,false_or,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left']
    have yes (P Q : Prop) :
        (fun (m : block_op) (rest : Prop) => (∃ test, m = BoolTest test ∧ P) ∨ m = BoolNot ∧ Q ∨ rest)
          = valBool P Q := by
      funext m rest
      simp only [valBool,exists_and_right]
    by_cases hf : x = Boolv False
    · subst x
      simp only [ne_eq,not_true_eq_false,valBools.symm,and_false,false_or,true_or,true_and,or_true,and_true]
      rw [yes,key]
      split
      · rename_i ht
        obtain ⟨test,rfl⟩ := ht
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩ <;> simp [do_app,bvlSem.Error,and_assoc]
        all_goals by_cases h1 : y = Boolv True <;> by_cases h2 : y = Boolv False <;> simp [h1,h2]
      split
      · subst op; cases xs <;> simp [do_app,bvlSem.Error,valBools.symm]
      · rfl
    by_cases ht : x = Boolv True
    · subst x
      simp only [ne_eq,not_true_eq_false,valBools,false_or,true_or,true_and,and_true,not_false_eq_true]
      rw [yes,key]
      split
      · rename_i ht
        obtain ⟨test,rfl⟩ := ht
        rcases xs with _|⟨y,_|⟨z,zs⟩⟩ <;> simp [do_app,bvlSem.Error,and_assoc]
        all_goals by_cases h1 : y = Boolv True <;> by_cases h2 : y = Boolv False <;> simp [h1,h2]
      split
      · subst op; cases xs <;> simp [do_app,bvlSem.Error]
      · rfl
    simp only [ne_eq,ht,hf,false_or,true_or,true_and,and_true,not_false_eq_true]
    rw [yes,key]
    split
    · rename_i htest
      obtain ⟨test,rfl⟩ := htest
      rcases xs with _|⟨y,_|⟨z,ys⟩⟩ <;> simp [do_app,bvlSem.Error,ht,hf,and_assoc]
    split
    · subst op; cases xs <;> simp [do_app,bvlSem.Error,ht,hf]
    · rfl
set_option maxHeartbeats 4000000

/- HOL4: do_app op a (s1:('a,'b) bvlSem$state) = Rval (x0,x1) /\ op <> Install /\
    (domain s1.code) SUBSET (domain t1.code) ==>
    do_app op a
      ((t1:('c,'d) bvlSem$state) with
       <| globals := s1.globals; refs := s1.refs;
          clock := s1.clock; ffi := s1.ffi;
          ptr_eq_oracle := s1.ptr_eq_oracle |>) =
    Rval
      (x0,t1 with
       <| globals := x1.globals; refs := x1.refs;
          clock := x1.clock; ffi := x1.ffi;
          ptr_eq_oracle := x1.ptr_eq_oracle |>) -/
theorem do_app_Rval_swap {κ φ μ ψ : Type} :
    ∀ op a (s1 : state κ φ) x0 (x1 : state κ φ) (t1 : state μ ψ),
      do_app op a s1 = Rval (x0,x1) ∧ op ≠ Install ∧ sptree.domain s1.code ⊆ₛ sptree.domain t1.code →
      do_app op a
      ({ t1 with globals := s1.globals, refs := s1.refs, clock := s1.clock, ffi := s1.ffi, ptr_eq_oracle := s1.ptr_eq_oracle }) =
      Rval
      (x0,
      { t1 with globals := x1.globals, refs := x1.refs, clock := x1.clock, ffi := x1.ffi, ptr_eq_oracle := x1.ptr_eq_oracle }) := by
  rintro op args s x y t ⟨h,hop,hs⟩
  by_cases lab : ∃ n, op = Label n
  · obtain ⟨n,rfl⟩ := lab
    simp only [do_app,bvlSem.Error] at h ⊢
    split at h <;> try contradiction
    rename_i hn
    rw [if_pos ⟨hn.1,hs n hn.2⟩]
    cases h; rfl
  · cases op <;> try contradiction
    all_goals simp only [do_app,bvlSem.Error] at h ⊢
    all_goals
      repeat' first | contradiction | split at h
    all_goals
      cases h
      first | rfl | (simp only [*,ite_true,ite_false,and_self,true_and,and_true,false_and,and_false]; done) | (simp_all <;> grind)

/- HOL4: bvlSem$do_app op vs s = Rval (r,s') /\ op <> Install ⇒
   domain s.code ⊆ domain c ⇒
   do_app op vs (s with <| code := c
                         ; compile := cc
                         ; compile_oracle := co |>) =
        Rval (r,s' with <| code := c
                         ; compile := cc
                         ; compile_oracle := co |>) -/
theorem do_app_with_code {κ φ : Type} :
    ∀ op vs (s s' : state κ φ) r c (cc : CC κ) (co : CO κ),
      do_app op vs s = Rval (r,s') ∧ op ≠ Install →
      sptree.domain s.code ⊆ₛ sptree.domain c →
      do_app op vs ({ s with code := c, compile := cc, compile_oracle := co }) =
      Rval (r,{ s' with code := c, compile := cc, compile_oracle := co }) := by
  intro op vs s t r c cc co h hsub
  exact do_app_Rval_swap op vs s r t { s with code := c, compile := cc, compile_oracle := co }
    ⟨h.1, h.2, hsub⟩

/- HOL4: do_app op a (s1:('a,'b) bvlSem$state) = Rerr e /\ op <> Install /\
    (domain t1.code) SUBSET (domain s1.code) ==>
    do_app op a
     ((t1:('c,'d) bvlSem$state) with
       <| globals := s1.globals; refs := s1.refs; clock := s1.clock;
          ffi := s1.ffi|> ) = Rerr e -/
theorem do_app_Rerr_swap {κ φ μ ψ : Type} :
    ∀ op a (s1 : state κ φ) e (t1 : state μ ψ),
      do_app op a s1 = Rerr e ∧ op ≠ Install ∧ sptree.domain t1.code ⊆ₛ sptree.domain s1.code →
      do_app op a ({ t1 with globals := s1.globals, refs := s1.refs, clock := s1.clock, ffi := s1.ffi }) = Rerr e := by
  rintro op args s e t ⟨h,hop,hs⟩
  by_cases lab : ∃ n, op = Label n
  · obtain ⟨n,rfl⟩ := lab
    simp only [do_app,bvlSem.Error] at h ⊢
    split at h <;> try contradiction
    rename_i hn
    rw [if_neg (fun a => hn ⟨a.1,hs n a.2⟩)]
    cases h; rfl
  · cases op <;> try contradiction
    all_goals simp only [do_app,bvlSem.Error] at h ⊢
    all_goals
      repeat' first | contradiction | split at h
    all_goals
      cases h
      first | rfl | (simp_all; done)

/- HOL4: bvlSem$do_app op vs s = Rerr e /\ op <> Install ⇒
   (domain c ⊆ domain s.code ∨ e ≠ Rabort Rtype_error) ⇒
   do_app op vs (s with <| code := c
                         ; compile := cc
                         ; compile_oracle := co |>) = Rerr e -/
theorem do_app_with_code_err_not_Install {κ φ : Type} :
    ∀ op vs (s : state κ φ) e c (cc : CC κ) (co : CO κ),
      do_app op vs s = Rerr e ∧ op ≠ Install →
      sptree.domain c ⊆ₛ sptree.domain s.code ∨ e ≠ Rabort Rtype_error →
      do_app op vs ({ s with code := c, compile := cc, compile_oracle := co }) = Rerr e := by
  rintro op vs s e c cc co ⟨h,hn⟩ he
  rcases he with hs|he
  · exact do_app_Rerr_swap op vs s e {s with code := c, compile := cc, compile_oracle := co} ⟨h,hn,hs⟩
  · rcases Aux.M10PartC.appError _ _ _ _ h with k|⟨i,x,rfl,_⟩
    · contradiction
    · simp only [do_app,bvlSem.Error] at h ⊢
      (repeat' split at h) <;> try contradiction
      all_goals cases h; simp_all

/- HOL4: bvlSem$do_app op vs s = Rerr e ⇒
   (domain c = domain s.code ∨ e ≠ Rabort Rtype_error) ⇒
   do_app op vs (s with code := c) = Rerr e -/
theorem do_app_with_code_err {κ φ : Type} :
    ∀ op vs (s : state κ φ) e c,
      do_app op vs s = Rerr e → sptree.domain c = sptree.domain s.code ∨ e ≠ Rabort Rtype_error → do_app op vs ({ s with code := c }) = Rerr e := by
  intro op vs s e c h he
  by_cases hi : op = Install
  · subst op
    rcases he with he|he
    · simp only [do_app,do_install,he] at h ⊢
      (repeat' split at h) <;> try contradiction
      all_goals cases h; simp_all
    · rcases Aux.M10PartC.appError _ _ _ _ h with h|⟨i,x,h,_⟩ <;> contradiction
  · apply do_app_with_code_err_not_Install op vs s e c s.compile s.compile_oracle ⟨h,hi⟩
    exact he.imp_left (fun eq => by rw [eq]; exact fun _ hx => hx)

/- HOL4: (initial_state f c co cc pe k).code = c ∧
   (initial_state f c co cc pe k).ffi = f ∧
   (initial_state f c co cc pe k).clock = k ∧
   (initial_state f c co cc pe k).compile = cc ∧
   (initial_state f c co cc pe k).compile_oracle = co ∧
   (initial_state f c co cc pe k).refs = FEMPTY ∧
   (initial_state f c co cc pe k).globals = [] ∧
   (initial_state f c co cc pe k).ptr_eq_oracle = pe -/
theorem initial_state_simp {κ φ : Type} :
    ∀ (f : ffi.ffi_state φ) c (co : CO κ) cc pe k,
      (initial_state f c co cc pe k).code = c ∧ (initial_state f c co cc pe k).ffi = f ∧
      (initial_state f c co cc pe k).clock = k ∧ (initial_state f c co cc pe k).compile = cc ∧
      (initial_state f c co cc pe k).compile_oracle = co ∧ (initial_state f c co cc pe k).refs = FEMPTY ∧
      (initial_state f c co cc pe k).globals = [] ∧ (initial_state f c co cc pe k).ptr_eq_oracle = pe := by
  simp [initial_state]

/- HOL4: initial_state f c co cc pe k with clock := k1 = initial_state f c co cc pe k1 ∧
   initial_state f c co cc pe k with code := c1 = initial_state f c1 co cc pe k -/
theorem initial_state_with_simp {κ φ : Type} :
    ∀ (f : ffi.ffi_state φ) c (co : CO κ) cc pe k k1 c1,
      { initial_state f c co cc pe k with clock := k1 } = initial_state f c co cc pe k1 ∧
      { initial_state f c co cc pe k with code := c1 } = initial_state f c1 co cc pe k := by
  simp [initial_state]

/- HOL4: bool_to_tag b1 = bool_to_tag b2 ⇔ (b1 = b2) -/
theorem bool_to_tag_11 :
    ∀ b1 b2,
      backend_common.bool_to_tag b1 = backend_common.bool_to_tag b2 ↔ (b1 ↔ b2) := by
  intro b c
  by_cases hb : b <;> by_cases hc : c <;>
    simp [backend_common.bool_to_tag, backend_common.true_tag, backend_common.false_tag, hb, hc]

/- HOL4: bvlSem$Boolv b1 = Boolv b2 ⇔ b1 = b2 -/
theorem Boolv_11 :
    ∀ b1 b2,
      Boolv b1 = Boolv b2 ↔ (b1 ↔ b2) := by
  simp [Boolv, bool_to_tag_11]

/- HOL4: (find_code dest a (r:('c,'ffi) bvlSem$state).code = SOME (q,t)) ==>
    EVERY P a ==> EVERY P q -/
theorem find_code_EVERY_IMP {κ φ : Type} :
    ∀ dest a (r : state κ φ) q t (P : bvlSem.v → Prop),
      find_code dest a r.code = some (q,t) → EVERY P a → EVERY P q := by
  intro d a r q t P h ha
  have front (xs : List bvlSem.v) (h : EVERY P xs) : EVERY P (FRONT xs) := by
    induction xs using FRONT.induct <;> simp_all [FRONT, EVERY]
  unfold find_code at h
  split at h <;> (repeat' split at h) <;> cases h <;> first | exact ha | exact front a ha

/- HOL4: do_app op vs s = Rerr e ⇒ (e = Rabort Rtype_error)
                            \/
                            (?i x. op = FFI i /\ e = Rabort (Rffi_error x)) -/
theorem do_app_err {κ φ : Type} :
    ∀ op vs (s : state κ φ) e,
      do_app op vs s = Rerr e → e = Rabort Rtype_error ∨ ∃ i x, op = FFI i ∧ e = Rabort (Rffi_error x) := by
  exact Aux.M10PartC.appError

/- HOL4: ∀xs s env. case evaluate (xs,s,env) of (Rval res,s1) => LENGTH xs = LENGTH res | (Rerr v7,s1) => T -/
theorem evaluate_LENGTH {κ φ : Type} :
    ∀ xs s (env : state κ φ), match evaluate (xs,s,env) with | (Rval res,s1) => List.length xs = List.length res | (Rerr v7,s1) => True := by
  intro xs env s
  suffices h : ∀ p : List exp × List bvlSem.v × state κ φ, ∀ vs t,
      evaluate p = (Rval vs,t) → p.1.length = vs.length by
    split <;> first | trivial | exact h _ _ _ (by assumption)
  intro p
  induction p using evaluate.induct <;> intro vs' t' hv <;> rw [evaluate] at hv <;>
    (repeat' split at hv) <;> simp_all only [Prod.mk.injEq, result.Rval.injEq,
      List.length_cons, List.length_nil, reduceCtorEq, false_and, and_true] <;>
    try grind
  all_goals
    first
    | (exact (‹∀ vs t, vs' = vs ∧ t' = t → 0 + 1 = List.length vs› vs' t' ⟨rfl,rfl⟩))
    | (apply_assumption <;> exact ⟨rfl,rfl⟩)
    | (rw [hv.1.symm, List.length_cons]; congr 1; apply_assumption; exact ⟨rfl,rfl⟩)
    | (rw [fix_clock_evaluate] at hv; exact (by apply_assumption; exact hv))
    | (split at hv
       · grind
       · rename_i f he
         exact False.elim ((‹∀ f, dest_thunk _ _ = IsThunk NotEvaluated f → False›) f he)
       · cases hv)

/- HOL4: (evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res) -/
theorem evaluate_IMP_LENGTH {κ φ : Type} :
    ∀ xs s (env : state κ φ) res s1,
      evaluate (xs,s,env) = (Rval res,s1) → List.length xs = List.length res := by
  intro xs env s vs t h
  have l := evaluate_LENGTH xs env s
  rw [h] at l
  exact l

/- HOL4: evaluate (x::xs,env,s) =
      case evaluate ([x],env,s) of
      | (Rval v,s2) =>
         (case evaluate (xs,env,s2) of
          | (Rval vs,s1) => (Rval (HD v::vs),s1)
          | t => t)
      | t => t -/
theorem evaluate_CONS {κ φ : Type} :
    ∀ x xs env (s : state κ φ),
      evaluate (x::xs,env,s) =
      match evaluate ([x],env,s) with
      | (Rval v,s2) => (match evaluate (xs,env,s2) with | (Rval vs,s1) => (Rval (HD v::vs),s1) | (Rerr v8,s1) => (Rerr v8,s1))
      | (Rerr v10,s2) => (Rerr v10,s2) := by
  intro x xs env s
  cases xs with
  | nil =>
    cases h : evaluate ([x],env,s) with
    | mk r t =>
      cases r with
      | Rerr => rfl
      | Rval vs =>
        have l := evaluate_IMP_LENGTH _ _ _ _ _ h
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l.symm
        simp only
        rw [evaluate]
        rfl
  | cons y ys =>
    rw [evaluate, fix_clock_evaluate]
    cases evaluate ([x],env,s) with
    | mk r t =>
      cases r <;> simp only
      cases evaluate (y::ys,env,t) with
      | mk r u => cases r <;> rfl

/- HOL4: !xs env s x.
      evaluate (SNOC x xs,env,s) =
      case evaluate (xs,env,s) of
      | (Rval vs,s2) =>
         (case evaluate ([x],env,s2) of
          | (Rval v,s1) => (Rval (vs ++ v),s1)
          | t => t)
      | t => t -/
theorem evaluate_SNOC {κ φ : Type} :
    ∀ xs env (s : state κ φ) x,
      evaluate (SNOC x xs,env,s) =
      match evaluate (xs,env,s) with
      | (Rval vs,s2) => (match evaluate ([x],env,s2) with | (Rval v,s1) => (Rval (vs ++ v),s1) | (Rerr v8,s1) => (Rerr v8,s1))
      | (Rerr v10,s2) => (Rerr v10,s2) := by
  intro xs env s ys
  induction xs generalizing s with
  | nil =>
      rw [SNOC, evaluate]
      simp only
      cases evaluate ([ys],env,s) with
      | mk r t => cases r <;> rfl
  | cons x xs ih =>
    rw [SNOC, evaluate_CONS, evaluate_CONS x xs]
    cases h : evaluate ([x],env,s) with
    | mk r t =>
      cases r <;> simp only
      rw [ih]
      cases h' : evaluate (xs,env,t) with
      | mk r u =>
        cases r <;> simp only
        cases evaluate ([ys],env,u) with
        | mk r w => cases r <;> rfl

/- HOL4: !xs env s ys.
      evaluate (xs ++ ys,env,s) =
      case evaluate (xs,env,s) of
        (Rval vs,s2) =>
          (case evaluate (ys,env,s2) of
             (Rval ws,s1) => (Rval (vs ++ ws),s1)
           | res => res)
      | res => res -/
theorem evaluate_APPEND {κ φ : Type} :
    ∀ xs env (s : state κ φ) ys,
      evaluate (xs ++ ys,env,s) =
      match evaluate (xs,env,s) with
      | (Rval vs,s2) => (match evaluate (ys,env,s2) with | (Rval ws,s1) => (Rval (vs ++ ws),s1) | (Rerr v7,s1) => (Rerr v7,s1))
      | (Rerr v9,s2) => (Rerr v9,s2) := by
  intro xs env s ys
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append, evaluate]
    simp only
    cases evaluate (ys,env,s) with
    | mk r t => cases r <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, evaluate_CONS, evaluate_CONS x xs]
    cases h : evaluate ([x],env,s) with
    | mk r t =>
      cases r <;> simp only
      rw [ih]
      cases h' : evaluate (xs,env,t) with
      | mk r u =>
        cases r <;> simp only
        cases evaluate (ys,env,u) with
        | mk r w => cases r <;> rfl

/- HOL4: (evaluate ([x],env,s) = (Rval a,p1)) ==> ?d1. a = [d1] -/
theorem evaluate_SING {κ φ : Type} :
    ∀ x env (s : state κ φ) a p1,
      evaluate ([x],env,s) = (Rval a,p1) → ∃ d1, a = [d1] := by
  intro x env s a t h
  have l := evaluate_IMP_LENGTH _ _ _ _ _ h
  exact List.length_eq_one_iff.mp l.symm

/- HOL4: !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==>
     ∃n.
       s2.compile_oracle = shift_seq n s1.compile_oracle ∧
       s2.code = FOLDL union s1.code (MAP (fromAList o SND)
         (GENLIST s1.compile_oracle n)) -/
theorem evaluate_code {κ φ : Type} :
    ∀ xs env (s1 : state κ φ) vs s2,
      evaluate (xs,env,s1) = (vs,s2) →
      ∃ n, s2.compile_oracle = misc.shift_seq n s1.compile_oracle ∧
      s2.code = FOLDL sptree.union s1.code (List.map (sptree.fromAList ∘ Prod.snd) (GENLIST s1.compile_oracle n)) := by
  intro xs env s r t e
  let R (a b : state κ φ) := ∃ n, b.compile_oracle = misc.shift_seq n a.compile_oracle ∧
    b.code = FOLDL sptree.union a.code (List.map (sptree.fromAList ∘ Prod.snd) (GENLIST a.compile_oracle n))
  have refl (a) : R a a := ⟨0,rfl,rfl⟩
  have tr (a b d) (h : R a b) (k : R b d) : R a d := by
    obtain ⟨m,hm,cm⟩ := h
    obtain ⟨n,hn,cn⟩ := k
    have gen : GENLIST a.compile_oracle (m+n) =
        GENLIST a.compile_oracle m ++ GENLIST b.compile_oracle n := by
      have sn {α : Type} (l : List α) (x : α) : SNOC x l = l ++ [x] := by
        induction l <;> simp [SNOC, *]
      clear cn hn
      induction n with
      | zero => simp [GENLIST]
      | succ n ih =>
        rw [Nat.add_succ, GENLIST,ih,GENLIST,sn,sn,List.append_assoc,hm]
        simp [misc.shift_seq,Nat.add_comm]
    refine ⟨m+n,?_,?_⟩
    · rw [hn,hm]; funext i; simp [misc.shift_seq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · rw [cn,cm,gen,List.map_append]
      exact (List.foldl_append ..).symm
  have app (op args a v b) (h : do_app op args a = Rval (v,b)) : R a b := by
    by_cases hop : op = Install
    · subst op
      simp only [do_app,do_install] at h
      (repeat' first | contradiction | split at h)
      all_goals cases h; exact ⟨1,rfl,rfl⟩
    · obtain ⟨hc,_,ho⟩ := (do_app_const _ _ _ _ _ h).2 hop
      exact ⟨0,ho,hc⟩
  have k := Aux.M10PartC.evalPreserve R refl tr (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) app (xs,env,s)
  rw [e] at k; exact k

/- HOL4: !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==>
     subspt s1.code s2.code -/
theorem evaluate_mono {κ φ : Type} :
    ∀ xs env (s1 : state κ φ) vs s2, evaluate (xs,env,s1) = (vs,s2) → sptree.subspt s1.code s2.code := by
  intro xs env s r t e
  obtain ⟨n,_,h⟩ := evaluate_code xs env s r t e
  rw [h]
  have basic {α : Type} (a : spt α) : sptree.subspt a a := by
    induction a <;> simp [sptree.subspt,sptree.spt_center,sptree.spt_left,sptree.spt_right, *]
  have grow {α : Type} (a b d : spt α) (h : sptree.subspt a b) :
      sptree.subspt a (sptree.union b d) := by
    have bot (x y : spt α) : sptree.subspt x LN → sptree.subspt x y := by
      induction x generalizing y <;>
        simp [sptree.subspt,sptree.spt_center,sptree.spt_left,sptree.spt_right] <;> grind
    induction a generalizing b d <;> cases b <;> cases d <;>
      simp_all [sptree.subspt,sptree.union,sptree.spt_left,sptree.spt_right,sptree.spt_center] <;> grind
  have go (ls : List Code) (b : Code) (h : sptree.subspt s.code b) :
      sptree.subspt s.code (FOLDL sptree.union b ls) := by
    induction ls generalizing b with
    | nil => exact h
    | cons x xs ih => exact ih _ (grow _ _ x h)
  exact go _ _ (basic _)

/- HOL4: !exp env s n.
    evaluate ([mk_tick n exp], env, s) =
    if s.clock < n then
      (Rerr(Rabort Rtimeout_error), s with clock := 0)
    else
      evaluate ([exp], env, dec_clock n s) -/
theorem evaluate_mk_tick {κ φ : Type} :
    ∀ exp env (s : state κ φ) n,
      evaluate ([mk_tick n exp],env,s) =
      if s.clock < n then (Rerr (Rabort Rtimeout_error),{ s with clock := 0 }) else evaluate ([exp],env,dec_clock n s) := by
  intro e env s n
  unfold mk_tick
  induction n generalizing e with
  | zero => simp [FUNPOW, dec_clock]
  | succ n ih =>
    rw [FUNPOW, ih]
    split
    · rw [if_pos (by omega)]
    · rw [evaluate]
      simp only [dec_clock, Nat.sub_sub]
      split <;> split <;> first | rfl | omega | (congr 2 <;> omega)

/- HOL4: !exps.
    evaluate (MAP (K (Op (IntOp (Const i)) [])) (exps:'a list),env,t1) =
    (Rval (MAP (K (Number i)) exps),t1) -/
theorem evaluate_MAP_Const {α κ φ : Type} :
    ∀ i env (t1 : state κ φ),
      ∀ exps : List α, evaluate (List.map (K (Op (IntOp (Const i)) [])) exps,env,t1) = (Rval (List.map (K (Number i)) exps),t1) := by
  intro i env s es
  induction es with
  | nil => rw [List.map_nil, evaluate]; rfl
  | cons x xs ih =>
    rw [List.map_cons, evaluate_CONS]
    have c : evaluate ([Op (IntOp (Const i)) []],env,s) = (Rval [Number i],s) := by
      rw [evaluate, evaluate]
      simp only [fix_clock, Nat.min_self]
      rfl
    simp only [K, c, ih, List.map_cons, HD]

/- HOL4: evaluate ([Bool b],env,s) = (Rval [Boolv b],s) -/
theorem evaluate_Bool {κ φ : Type} :
    ∀ b env (s : state κ φ),
      evaluate ([bvl.Bool b],env,s) = (Rval [Boolv b],s) := by
  intro b env s
  unfold bvl.Bool
  rw [evaluate, evaluate]
  simp only [fix_clock, Nat.min_self]
  rfl

/- HOL4: !xs a s env.
    FST (evaluate (xs,a,s)) <> Rerr(Rabort Rtype_error) ==>
    (evaluate (xs,a ++ env,s) = evaluate (xs,a,s)) -/
theorem evaluate_expand_env {κ φ : Type} :
    ∀ xs a (s : state κ φ) env, Prod.fst (evaluate (xs,a,s)) ≠ Rerr (Rabort Rtype_error) → evaluate (xs,a ++ env,s) = evaluate (xs,a,s) := by
  intro xs a s env
  exact Aux.M10PartC.extendEval env (xs,a,s)

/- HOL4: !n ^s. (inc_clock n s).code = s.code -/
theorem inc_clock_code {κ φ : Type} :
    ∀ n (s : state κ φ), (inc_clock n s).code = s.code := by
  intros; rfl

/- HOL4: !n ^s. (inc_clock n s).refs = s.refs -/
theorem inc_clock_refs {κ φ : Type} :
    ∀ n (s : state κ φ), (inc_clock n s).refs = s.refs := by
  intros; rfl

/- HOL4: !n ^s. (inc_clock n s).ffi = s.ffi -/
theorem inc_clock_ffi {κ φ : Type} :
    ∀ n (s : state κ φ), (inc_clock n s).ffi = s.ffi := by
  intros; rfl

/- HOL4: !n ^s. (inc_clock n s).clock = s.clock + n -/
theorem inc_clock_clock {κ φ : Type} :
    ∀ n (s : state κ φ), (inc_clock n s).clock = s.clock + n := by
  intros; rfl

/- HOL4: !n ^s. inc_clock 0 s = s -/
theorem inc_clock0 {α κ φ : Type} :
    ∀ (_n : α) (s : state κ φ), inc_clock 0 s = s := by
  intros; rfl

/- HOL4: inc_clock k1 (inc_clock k2 s) = inc_clock (k1 + k2) s -/
theorem inc_clock_add {κ φ : Type} :
    ∀ k1 k2 (s : state κ φ),
      inc_clock k1 (inc_clock k2 s) = inc_clock (k1 + k2) s := by
  intros
  simp [inc_clock]
  omega

/- HOL4: !n ^s. (dec_clock n s).code = s.code -/
theorem dec_clock_code {κ φ : Type} :
    ∀ n (s : state κ φ), (dec_clock n s).code = s.code := by
  intros; rfl

/- HOL4: !n ^s. (dec_clock n s).refs = s.refs -/
theorem dec_clock_refs {κ φ : Type} :
    ∀ n (s : state κ φ), (dec_clock n s).refs = s.refs := by
  intros; rfl

/- HOL4: !n ^s. (dec_clock n s).ffi = s.ffi -/
theorem dec_clock_ffi {κ φ : Type} :
    ∀ n (s : state κ φ), (dec_clock n s).ffi = s.ffi := by
  intros; rfl

/- HOL4: !n ^s. dec_clock 0 s = s -/
theorem dec_clock0 {α κ φ : Type} :
    ∀ (_n : α) (s : state κ φ), dec_clock 0 s = s := by
  simp [dec_clock]

/- HOL4: (do_app op args s1 = Rval (res,s2)) ==>
  (do_app op args (s1 with clock := ck) = Rval (res,s2 with clock := ck)) -/
theorem do_app_change_clock {κ φ : Type} :
    ∀ op args (s1 s2 : state κ φ) res ck,
      do_app op args s1 = Rval (res,s2) → do_app op args ({ s1 with clock := ck }) = Rval (res,{ s2 with clock := ck }) := by
  intro op args s u x ck h
  cases op <;> simp only [do_app,do_install,bvlSem.Error] at h ⊢
  all_goals
    repeat' first | contradiction | split at h
  all_goals
    cases h
    first | rfl | (simp only [*,ite_true,ite_false,and_self,true_and,and_true,false_and,and_false]; done) | (simp_all <;> grind)

/- HOL4: (do_app op args s1 = Rerr e) ==>
  (do_app op args (s1 with clock := ck) = Rerr e) -/
theorem do_app_change_clock_err {κ φ : Type} :
    ∀ op args (s1 : state κ φ) e ck,
      do_app op args s1 = Rerr e → do_app op args ({ s1 with clock := ck }) = Rerr e := by
  intro op args s e ck h
  cases op <;> simp only [do_app,do_install,bvlSem.Error] at h ⊢
  all_goals
    repeat' first | contradiction | split at h
  all_goals
    cases h
    first | rfl | (simp_all; done)

/- HOL4: ∀exps env s1 res s2.
    evaluate (exps,env,s1) = (res, s2) ∧
    res ≠ Rerr(Rabort Rtimeout_error)
    ⇒
    !ck. evaluate (exps,env,inc_clock ck s1) = (res, inc_clock ck s2) -/
theorem evaluate_add_clock {κ φ : Type} :
    ∀ exps env (s1 : state κ φ) res s2,
      evaluate (exps,env,s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
      ∀ ck, evaluate (exps,env,inc_clock ck s1) = (res,inc_clock ck s2) := by
  rintro xs env s r t ⟨h,hr⟩ k
  have hv (op args) (a b : state κ φ) x (ha : do_app op args a = Rval (x,b)) :
      do_app op args (Aux.M10PartC.boost k a) = Rval (x,Aux.M10PartC.boost k b) := by
    unfold Aux.M10PartC.boost
    rw [(do_app_const _ _ _ _ _ ha).1]
    exact do_app_change_clock _ _ _ _ _ _ ha
  have hb := Aux.M10PartC.boostEval k hv
    (fun _ _ _ _ he => do_app_change_clock_err _ _ _ _ _ he) (xs,env,s) (by rw [h]; exact hr)
  rw [h] at hb
  exact hb

/- HOL4: evaluate (es,env,initial_state ffi code co cc pe k) = (r,s') ∧
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra.
      evaluate (es,env,initial_state ffi code co cc pe (k + extra)) =
      (r,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock_initial_state {κ φ : Type} :
    ∀ es env (ffi : ffi.ffi_state φ) code (co : CO κ) cc pe k r (s' : state κ φ),
      evaluate (es,env,initial_state ffi code co cc pe k) = (r,s') ∧ r ≠ Rerr (Rabort Rtimeout_error) →
      ∀ extra, evaluate (es,env,initial_state ffi code co cc pe (k + extra)) = (r,{ s' with clock := s'.clock + extra }) := by
  intro es env ffi code co cc pe k r t h extra
  exact evaluate_add_clock _ _ _ _ _ h extra

/- HOL4: do_app op vs s1 = Rval (x,s2) ⇒
   s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem do_app_io_events_mono {κ φ : Type} :
    ∀ op vs (s1 : state κ φ) x s2,
      do_app op vs s1 = Rval (x,s2) → isPREFIX s1.ffi.io_events s2.ffi.io_events := by
  intro op vs s x u h
  cases op <;> simp only [do_app,do_install] at h
  all_goals
    repeat' first
      | contradiction
      | (cases h; exact (Aux.isPREFIX_iff _ _).mpr (List.prefix_refl _))
      | split at h
  all_goals
    cases h
    rename_i h
    unfold call_FFI at h
    (repeat' split at h) <;> cases h <;> rw [Aux.isPREFIX_iff] <;>
        first | exact ⟨[_],rfl⟩ | exact List.prefix_refl _

/- HOL4: ∀exps env s1 res s2.
    evaluate (exps,env,s1) = (res, s2)
    ⇒
    s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono {κ φ : Type} :
    ∀ exps env (s1 : state κ φ) res s2, evaluate (exps,env,s1) = (res,s2) → isPREFIX s1.ffi.io_events s2.ffi.io_events := by
  intro xs env s res u e
  have h := Aux.M10PartC.evalPreserve (κ := κ) (φ := φ)
    (fun a b => isPREFIX a.ffi.io_events b.ffi.io_events)
    (fun _ => (Aux.isPREFIX_iff _ _).mpr (List.prefix_refl _))
    (by intros; simp only [Aux.isPREFIX_iff] at *; exact List.IsPrefix.trans (by assumption) (by assumption))
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) do_app_io_events_mono (xs,env,s)
  rw [e] at h; exact h

/- HOL4: do_app op vs (inc_clock x y) =
   map_result (λ(v,s). (v,s with clock := x + y.clock)) I (do_app op vs y) -/
theorem do_app_inc_clock {κ φ : Type} :
    ∀ op vs x (y : state κ φ),
      do_app op vs (inc_clock x y) =
      semanticPrimitivesProps.map_result (fun (v,s) => (v,{ s with clock := x + y.clock })) I (do_app op vs y) := by
  intro op vs x y
  cases h : do_app op vs y with
  | Rval p =>
    cases p
    rw [Nat.add_comm]
    exact do_app_change_clock _ _ _ _ _ _ h
  | Rerr e => cases e <;> exact do_app_change_clock_err _ _ _ _ _ h

/- HOL4: x ≠ 0 ⇒ dec_clock 1 (inc_clock x s) = inc_clock (x-1) s -/
theorem dec_clock_1_inc_clock {κ φ : Type} :
    ∀ x (s : state κ φ),
      x ≠ 0 → dec_clock 1 (inc_clock x s) = inc_clock (x-1) s := by
  intros
  simp only [dec_clock, inc_clock]
  congr 1
  omega

/- HOL4: s.clock ≠ 0 ⇒ dec_clock 1 (inc_clock x s) = inc_clock x (dec_clock 1 s) -/
theorem dec_clock_1_inc_clock2 {κ φ : Type} :
    ∀ x (s : state κ φ),
      s.clock ≠ 0 → dec_clock 1 (inc_clock x s) = inc_clock x (dec_clock 1 s) := by
  intros
  simp only [dec_clock, inc_clock]
  congr 1
  omega

/- HOL4: ¬(s.clock < n) ⇒ dec_clock n (inc_clock x s) = inc_clock x (dec_clock n s) -/
theorem dec_clock_inc_clock {κ φ : Type} :
    ∀ (s : state κ φ) n x,
      ¬(s.clock < n) → dec_clock n (inc_clock x s) = inc_clock x (dec_clock n s) := by
  intros
  simp only [dec_clock, inc_clock]
  congr 1
  omega

/- HOL4: ∀exps env s extra.
    (SND(evaluate(exps,env,s))).ffi.io_events ≼
    (SND(evaluate(exps,env,inc_clock extra s))).ffi.io_events -/
theorem evaluate_add_to_clock_io_events_mono {κ φ : Type} :
    ∀ exps env (s : state κ φ) extra,
      isPREFIX (Prod.snd (evaluate (exps,env,s))).ffi.io_events (Prod.snd (evaluate (exps,env,inc_clock extra s))).ffi.io_events := by
  intro xs env s k
  have hv (op args) (a b : state κ φ) x (ha : do_app op args a = Rval (x,b)) :
      do_app op args (Aux.M10PartC.boost k a) = Rval (x,Aux.M10PartC.boost k b) := by
    unfold Aux.M10PartC.boost
    rw [(do_app_const _ _ _ _ _ ha).1]
    exact do_app_change_clock _ _ _ _ _ _ ha
  exact Aux.M10PartC.boostIO (κ := κ) (φ := φ) k
    (fun a b => isPREFIX a.ffi.io_events b.ffi.io_events)
    (fun _ => (Aux.isPREFIX_iff _ _).mpr (List.prefix_refl _))
    (by intros; simp only [Aux.isPREFIX_iff] at *; exact List.IsPrefix.trans (by assumption) (by assumption))
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => evaluate_io_events_mono _ _ _ _ _ rfl)
    do_app_io_events_mono hv (fun _ _ _ _ h => do_app_change_clock_err _ _ _ _ _ h)
    (fun p h => evaluate_add_clock _ _ _ _ _ ⟨rfl,h⟩ k) (xs,env,s)

/- HOL4: !skip env.
    skip < LENGTH env ∧
    skip + SUC n ≤ LENGTH env ∧
    DROP skip env ≠ [] ⇒
    EL skip env::TAKE n (DROP (1 + skip) env) = TAKE (n + 1) (DROP skip env) -/
theorem take_drop_lem {α : Type} [Nonempty α] :
    ∀ n,
      ∀ skip (env : List α),
      skip < List.length env ∧
      skip + Nat.succ n ≤ List.length env ∧
      DROP skip env ≠ [] →
      EL skip env::TAKE n (DROP (1 + skip) env) = TAKE (n + 1) (DROP skip env) := by
  intro n skip env h
  induction skip generalizing env with
  | zero => cases env <;> simp_all [TAKE, DROP, EL, HD]
  | succ k ih =>
    cases env with
    | nil => simp at h
    | cons a xs =>
      rw [show 1 + (k+1) = (1+k)+1 by omega]
      simp only [DROP, List.drop_succ_cons, EL, TL]
      apply ih
      simp only [List.length_cons, DROP, List.drop_succ_cons] at h ⊢
      exact ⟨by omega, by omega, h.2.2⟩

/- HOL4: !skip env n st.
    n + skip ≤ LENGTH env ⇒
    evaluate (GENLIST (λarg. Var (arg + skip)) n, env, st)
    =
    (Rval (TAKE n (DROP skip env)), st) -/
theorem evaluate_genlist_vars {κ φ : Type} :
    ∀ skip env n (st : state κ φ),
      n + skip ≤ List.length env → evaluate (GENLIST (fun arg => Var (arg + skip)) n,env,st) = (Rval (TAKE n (DROP skip env)),st) := by
  intro skip env n st h
  have gen (f : Nat → exp) (k : Nat) :
      GENLIST f (k+1) = f 0 :: GENLIST (fun i => f (i+1)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [GENLIST, ih, SNOC, GENLIST]
  induction n generalizing skip with
  | zero => rw [GENLIST, evaluate]; rfl
  | succ n ih =>
    rw [gen, evaluate_CONS, evaluate, Nat.zero_add, if_pos (show skip < env.length from by omega)]
    simp only [Nat.add_assoc, Nat.add_comm 1 skip]
    rw [ih (skip+1) (by omega)]
    have ne : DROP skip env ≠ [] := by
      simp [DROP]; omega
    rw [← take_drop_lem n skip env ⟨by omega, by omega, ne⟩, Nat.add_comm 1 skip]
    rfl

/- HOL4: !xs env ys (st:('c,'ffi) bvlSem$state).
   evaluate (MAP Var xs, env, st) = (Rval ys, st)
   ⇒
   evaluate (REVERSE (MAP Var xs), env, st) = (Rval (REVERSE ys), st) -/
theorem evaluate_var_reverse {κ φ : Type} :
    ∀ xs env ys (st : state κ φ),
      evaluate (List.map Var xs,env,st) = (Rval ys,st) → evaluate (List.reverse (List.map Var xs),env,st) = (Rval (List.reverse ys),st) := by
  intro xs env ys st h
  induction xs generalizing ys with
  | nil =>
    rw [List.map_nil, evaluate] at h
    cases h; simp [evaluate]
  | cons n xs ih =>
    rw [List.map_cons, evaluate_CONS, evaluate] at h
    by_cases hn : n < LENGTH env
    · rw [if_pos hn] at h
      simp only at h
      split at h <;> cases h
      rename_i vs he
      rw [List.map_cons, List.reverse_cons, evaluate_APPEND, ih vs he]
      simp only
      rw [evaluate, if_pos hn]
      simp [HD]
    · rw [if_neg hn] at h
      cases h

/- HOL4: ∀skip env n st.
    n + skip ≤ LENGTH env ⇒
    evaluate (REVERSE (GENLIST (λarg. Var (arg + skip)) n), env, st) =
    (Rval (REVERSE (TAKE n (DROP skip env))), st) -/
theorem evaluate_genlist_vars_rev {κ φ : Type} :
    ∀ skip env n (st : state κ φ),
      n + skip ≤ List.length env →
      evaluate (List.reverse (GENLIST (fun arg => Var (arg + skip)) n),env,st) = (Rval (List.reverse (TAKE n (DROP skip env))),st) := by
  intro skip env n st h
  have gen (k : Nat) : GENLIST (fun i => Var (i + skip)) k =
      (GENLIST (fun i => i + skip) k).map Var := by
    have sn (x : Nat) (xs : List Nat) : (SNOC x xs).map Var = SNOC (Var x) (xs.map Var) := by
      induction xs <;> simp [SNOC, *]
    induction k <;> simp [GENLIST, sn, *]
  have he := evaluate_genlist_vars _ _ _ st h
  rw [gen] at he ⊢
  exact evaluate_var_reverse _ _ _ _ he

/- HOL4: ∀m n parts refs q rs.
    do_build m n parts refs = (q,rs) ⇒ FDOM refs SUBSET FDOM rs -/
theorem do_build_SUBSET :
    ∀ m n parts refs q rs,
      do_build m n parts refs = (q,rs) → FDOM refs ⊆ₛ FDOM rs := by
  intro m n parts refs q rs h
  induction parts generalizing m n refs with
  | nil =>
    rw [do_build] at h
    cases h; exact fun _ hx => hx
  | cons p ps ih =>
    rw [do_build] at h
    intro x hx
    apply ih _ _ _ h x
    cases p <;> try exact hx
    simp only [FDOM, FUPDATE]
    split <;> first | exact hx | rfl

/- HOL4: (do_app op a r = Rval (q,t)) ==> FDOM r.refs SUBSET FDOM t.refs -/
theorem do_app_refs_SUBSET {κ φ : Type} :
    ∀ op a (r : state κ φ) q t,
      do_app op a r = Rval (q,t) → FDOM r.refs ⊆ₛ FDOM t.refs := by
  intro op a s q t h
  have upd (k : Nat) (r : ref bvlSem.v) : FDOM s.refs ⊆ₛ FDOM (FUPDATE s.refs (k,r)) := by
    intro i hi
    simp only [FDOM,FUPDATE]
    split <;> first | rfl | exact hi
  cases op <;> simp only [do_app,do_install] at h
  all_goals
    repeat' first
      | contradiction
      | (cases h; first | exact fun _ hi => hi | exact upd _ _)
      | split at h
  all_goals
    cases h
    exact do_build_SUBSET _ _ _ _ _ _ rfl

/- HOL4: !xs env s. FDOM s.refs SUBSET FDOM (SND (evaluate (xs,env,s))).refs -/
theorem evaluate_refs_SUBSET_lemma {κ φ : Type} :
    ∀ xs env (s : state κ φ), FDOM s.refs ⊆ₛ FDOM (Prod.snd (evaluate (xs,env,s))).refs := by
  intro xs env s
  exact Aux.M10PartC.evalPreserve (κ := κ) (φ := φ)
    (fun a b => SUBSET (FDOM a.refs) (FDOM b.refs))
    (fun _ _ hx => hx) (fun _ _ _ h k i hi => k i (h i hi))
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) do_app_refs_SUBSET (xs,env,s)

/- HOL4: (evaluate (xs,env,s) = (res,t)) ==> FDOM s.refs SUBSET FDOM t.refs -/
theorem evaluate_refs_SUBSET {κ φ : Type} :
    ∀ xs env (s : state κ φ) res t,
      evaluate (xs,env,s) = (res,t) → FDOM s.refs ⊆ₛ FDOM t.refs := by
  intro xs env s res t h
  have hs := evaluate_refs_SUBSET_lemma xs env s
  rw [h] at hs
  exact hs

/- HOL4: !l. EVERY isVar l ==>
       (evaluate (l,env,s) = (Rerr(Rabort Rtype_error),s)) \/
       ?vs. (evaluate (l,env,s) = (Rval vs,s)) /\
            (get_vars (MAP destVar l) env = SOME vs) /\
            (LENGTH vs = LENGTH l) -/
theorem evaluate_Var_list {κ φ : Type} :
    ∀ env (s : state κ φ),
      ∀ l, EVERY isVar l →
      evaluate (l,env,s) = (Rerr (Rabort Rtype_error),s) ∨
      ∃ vs, evaluate (l,env,s) = (Rval vs,s) ∧ get_vars (List.map destVar l) env = some vs ∧ List.length vs = List.length l := by
  intro env s l h
  induction l with
  | nil => exact Or.inr ⟨[], by rw [evaluate], rfl, rfl⟩
  | cons x xs ih =>
    cases x <;> simp only [EVERY, isVar, false_and, true_and] at h <;> try contradiction
    rename_i n
    rw [evaluate_CONS, evaluate]
    by_cases hn : n < LENGTH env <;> simp only [hn, if_true, if_false]
    · rcases ih h with he | ⟨vs, he, hg, hl⟩
      · rw [he]; exact Or.inl rfl
      · rw [he]
        exact Or.inr ⟨_, rfl, by simp [destVar, get_vars, hg, show n < env.length from hn, HD], by simp [hl]⟩
    · exact Or.inl trivial

/- HOL4: ∀ls. bVarBound P ls ⇔ EVERY (λe. bVarBound P [e]) ls -/
theorem bVarBound_EVERY :
    ∀ P,
      ∀ ls, bVarBound P ls ↔ EVERY (fun e => bVarBound P [e]) ls := by
  intro P xs
  induction xs <;> simp [EVERY, bVarBound, *]

/- HOL4: ∀ls. bEvery P ls ⇔ EVERY (λe. bEvery P [e]) ls -/
theorem bEvery_EVERY :
    ∀ P,
      ∀ ls, bEvery P ls ↔ EVERY (fun e => bEvery P [e]) ls := by
  intro P xs
  induction xs <;> simp [EVERY, bEvery, *]

/- HOL4: (∀v0. get_code_labels (Var v0) = ∅) ∧
  (∀e1 e2 e3. get_code_labels (If e1 e2 e3) = get_code_labels e1 ∪ get_code_labels e2 ∪ get_code_labels e3) ∧
  (∀es e. get_code_labels (Let es e) = BIGUNION (set (MAP get_code_labels es)) ∪ get_code_labels e) ∧
  (∀e. get_code_labels (Raise e) = get_code_labels e) ∧
  (∀e1 e2. get_code_labels (Handle e1 e2) = get_code_labels e1 ∪ get_code_labels e2) ∧
  (∀e. get_code_labels (Tick e) = get_code_labels e) ∧ (∀loc v. get_code_labels (Force loc v) = {loc}) ∧
  (∀v1 d es.
     get_code_labels (Call v1 d es) = (case d of NONE => ∅ | SOME n => {n}) ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  ∀op es. get_code_labels (Op op es) = assign_get_code_label op ∪ BIGUNION (set (MAP get_code_labels es)) -/
theorem get_code_labels_def :
    (∀ v0, get_code_labels (Var v0) = EMPTY) ∧
      (∀ e1 e2 e3, get_code_labels (If e1 e2 e3) = get_code_labels e1 ∪ₛ get_code_labels e2 ∪ₛ get_code_labels e3) ∧
      (∀ es e, get_code_labels (Let es e) = BIGUNION (LIST_TO_SET (List.map get_code_labels es)) ∪ₛ get_code_labels e) ∧
      (∀ e, get_code_labels (Raise e) = get_code_labels e) ∧
      (∀ e1 e2, get_code_labels (Handle e1 e2) = get_code_labels e1 ∪ₛ get_code_labels e2) ∧
      (∀ e, get_code_labels (Tick e) = get_code_labels e) ∧ (∀ loc v, get_code_labels (Force loc v) = INSERT loc EMPTY) ∧
      (∀ v1 d es,
      get_code_labels (Call v1 d es) = (match d with | none => EMPTY | some n => INSERT n EMPTY) ∪ₛ BIGUNION (LIST_TO_SET (List.map get_code_labels es))) ∧
      ∀ op es, get_code_labels (Op op es) = assign_get_code_label op ∪ₛ BIGUNION (LIST_TO_SET (List.map get_code_labels es)) := by
  have eq (xs : List exp) : Aux.labels xs = BIGUNION (LIST_TO_SET (xs.map get_code_labels)) := by
    induction xs with
    | nil => funext x; simp [Aux.labels, EMPTY, BIGUNION, LIST_TO_SET]
    | cons a xs ih =>
      funext x
      rw [Aux.labels, ih]
      simp [UNION, BIGUNION, LIST_TO_SET, or_and_right, exists_or]
  simp [get_code_labels, eq]

/- HOL4: !n x. get_code_labels (mk_tick n x) = get_code_labels x -/
theorem mk_tick_code_labels :
    ∀ n x, get_code_labels (mk_tick n x) = get_code_labels x := by
  intro n x
  unfold mk_tick
  induction n generalizing x <;> simp [FUNPOW, *, get_code_labels]

end bvlProps
