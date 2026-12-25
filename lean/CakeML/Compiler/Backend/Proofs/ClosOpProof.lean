import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosOp
import CakeML.Prelude.BagImage
import CakeML.Aux.M10PartD.Relations

open Classical
noncomputable section
namespace clos_opProof
open HOL closLang closSem
set_option maxHeartbeats 4000000

/- HOL4: Inductive simple_exp:
  (∀t i. simple_exp (Var t i)) ∧
  (∀t x y z. simple_exp x ∧ simple_exp y ∧ simple_exp z ⇒ simple_exp (If t x y z)) ∧
  (∀t i. simple_exp (Op t (IntOp (Const i)) [])) ∧
  (∀t i. simple_exp (Op t (BlockOp (Constant (ConstInt i))) [])) ∧
  (∀t i. simple_exp (Op t (BlockOp (Constant (ConstStr i))) [])) ∧
  (∀t i. simple_exp (Op t (BlockOp (Constant (ConstWord64 i))) [])) ∧
  (∀t i xs. EVERY simple_exp xs ⇒ simple_exp (Op t (BlockOp (Cons i)) xs)) ∧
  (∀t i x. simple_exp x ⇒ simple_exp (Op t (BlockOp (EqualConst (Int i))) [x])) ∧
  (∀t i x. simple_exp x ⇒ simple_exp (Op t (BlockOp (EqualConst (Str i))) [x])) ∧
  (∀t i x. simple_exp x ⇒ simple_exp (Op t (BlockOp (EqualConst (W64 i))) [x])) ∧
  (∀t i x. simple_exp x ⇒ simple_exp (Op t (BlockOp (ElemAt i)) [x])) ∧
  (∀t x y. simple_exp x ∧ simple_exp y ⇒ simple_exp (Op t (BlockOp Equal) [x;y])) ∧
  (∀t l y x. simple_exp x ⇒ simple_exp (Op t (BlockOp (TagLenEq l y)) [x])) -/
inductive simple_exp : exp → Prop where
  | var (t i) : simple_exp (.Var t i)
  | branch {x y z} (t) : simple_exp x → simple_exp y → simple_exp z → simple_exp (.If t x y z)
  | int (t i) : simple_exp (.Op t (.IntOp (.Const i)) [])
  | cint (t i) : simple_exp (.Op t (.BlockOp (.Constant (.ConstInt i))) [])
  | str (t i) : simple_exp (.Op t (.BlockOp (.Constant (.ConstStr i))) [])
  | word (t i) : simple_exp (.Op t (.BlockOp (.Constant (.ConstWord64 i))) [])
  | cons (t i) {xs : List exp} : (∀ x, x ∈ xs → simple_exp x) → simple_exp (.Op t (.BlockOp (.Cons i)) xs)
  | eqInt (t i) {x} : simple_exp x → simple_exp (.Op t (.BlockOp (.EqualConst (.Int i))) [x])
  | eqStr (t i) {x} : simple_exp x → simple_exp (.Op t (.BlockOp (.EqualConst (.Str i))) [x])
  | eqWord (t i) {x} : simple_exp x → simple_exp (.Op t (.BlockOp (.EqualConst (.W64 i))) [x])
  | elemAt (t i) {x} : simple_exp x → simple_exp (.Op t (.BlockOp (.ElemAt i)) [x])
  | equal (t) {x y} : simple_exp x → simple_exp y → simple_exp (.Op t (.BlockOp .Equal) [x,y])
  | tagLen (t l n) {x} : simple_exp x → simple_exp (.Op t (.BlockOp (.TagLenEq l n)) [x])
/- HOL4: Overload eq_cmp[local] =
  “λx y. case do_cmp x y of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error” -/
def eq_cmp (x y : v) :=
  match closSem.do_cmp x y with
  | .Cmp_val n => semanticPrimitives.Eq_val (n = 0)
  | _ => semanticPrimitives.Eq_type_error
/- HOL4: Overload eq_cmp_list[local] =
  “λxs ys. case do_cmp_list xs ys of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error” -/
def eq_cmp_list (x y : List v) :=
  match closSem.do_cmp_list x y with
  | .Cmp_val n => semanticPrimitives.Eq_val (n = 0)
  | _ => semanticPrimitives.Eq_type_error
/- HOL4: Inductive red_rel:
[red_rel_Op:]
  (∀xs ys t op iop i tag t1 t2 s w.
    red_rel xs ys ∧
    MEM op [
      IntOp iop;
      BlockOp Equal; BlockOp (Cons tag); BlockOp (ElemAt t1);
      BlockOp (TagLenEq t1 t2); BlockOp (LenEq n); BlockOp (TagEq tag);
      BlockOp (EqualConst (Str s));
      BlockOp (EqualConst (W64 w));
      BlockOp (EqualConst (Int i));
      BlockOp (Constant (ConstInt i));
      BlockOp (Constant (ConstStr s));
      BlockOp (Constant (ConstWord64 w))] ⇒
    red_rel [Op t op xs] ys)
[∧]
  (red_rel [] [])
[∧]
  (∀x. red_rel [x] [x])
[∧]
  (∀v t. red_rel [Var t v] [])
[red_rel_multi:]
  (∀x y zs x1 x2.
    red_rel [x] x1 ∧ red_rel (y::zs) x2 ⇒
    red_rel (x::y::zs) (x1 ++ x2))
[red_rel_Let:]
  (∀xs x x1 t.
    red_rel xs x1 ∧ red_rel [x] [] ⇒
    red_rel [Let t xs x] x1)
[∧]
  (∀x y z x1 x2 x3.
    red_rel [x] x1 ∧ red_rel [y] x2 ∧  red_rel [z] x3 ⇒
    red_rel [If t x y z] (x1 ++ x2 ++ x3)) -/
inductive red_rel : List exp → List exp → Prop where
  | red_rel_Op {xs ys} (t) (o : op) (iop i tag t1 t2 n s w) :
      red_rel xs ys →
      o ∈ [IntOp iop,BlockOp Equal,BlockOp (Cons tag),BlockOp (ElemAt t1),BlockOp (TagLenEq t1 t2),
           BlockOp (LenEq n),BlockOp (TagEq tag),BlockOp (EqualConst (.Str s)),BlockOp (EqualConst (.W64 w)),
           BlockOp (EqualConst (.Int i)),BlockOp (Constant (.ConstInt i)),BlockOp (Constant (.ConstStr s)),
           BlockOp (Constant (.ConstWord64 w))] → red_rel [.Op t o xs] ys
  | nil : red_rel [] []
  | refl (x) : red_rel [x] [x]
  | var (t n) : red_rel [.Var t n] []
  | red_rel_multi {x y zs a b} : red_rel [x] a → red_rel (y::zs) b → red_rel (x::y::zs) (a++b)
  | red_rel_Let {xs x a} (t) : red_rel xs a → red_rel [x] [] → red_rel [.Let t xs x] a
  | branch {x y z a b c} (t) : red_rel [x] a → red_rel [y] b → red_rel [z] c →
      red_rel [.If t x y z] (a++b++c)

/- HOL4: ∀P. P [] ∧ (∀x y z zs. P (x::y::z::zs)) ∧ (∀x. P [x]) ∧ (∀x y. P [x; y]) ⇒
      ∀xs. P xs -/
theorem list_split3 {α : Type} :
    ∀ P : List α → Prop, P [] ∧ (∀x y z zs, P (x::y::z::zs)) ∧ (∀x, P [x]) ∧ (∀x y, P [x, y]) →
          ∀xs, P xs := by
  rintro P ⟨h0, h3, h1, h2⟩ xs
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact h0
  · exact h1 x
  · exact h2 x y
  · exact h3 x y z zs

/- HOL4: ∀b. evaluate ([MakeBool b],vs,s) = (Rval [Boolv b],s) -/
theorem evaluate_MakeBool {κ φ : Type} (s : state κ φ) (vs : List v) :
    ∀b, evaluate ([clos_op.MakeBool b],vs,s) = (semanticPrimitives.Rval [Boolv b],s) := by
  intro b
  simp [clos_op.MakeBool, evaluate_def, do_app, Boolv, backend_common.true_tag, backend_common.false_tag, REVERSE]

/- HOL4: dest_Op f x = SOME (i,ys) ⇔
  ∃tra y. x = Op tra y ys ∧ f y = SOME i -/
theorem dest_Op_thm {α : Type} (f : op → Option α) (x : exp) (i : α) (ys : List exp) :
    clos_op.dest_Op f x = some (i,ys) ↔ ∃tra y, x = Op tra y ys ∧ f y = some i := by
  cases x <;> simp [clos_op.dest_Op]
  rename_i t o xs
  cases h : f o <;> simp [h, and_assoc, and_comm]

/- HOL4: dest_Op_Nil f x = SOME i ⇔
  ∃tra y. x = Op tra y [] ∧ f y = SOME i -/
theorem dest_Op_Nil_thm {α : Type} (f : op → Option α) (x : exp) (i : α) :
    clos_op.dest_Op_Nil f x = some i ↔ ∃tra y, x = Op tra y [] ∧ f y = some i := by
  cases x <;> simp [clos_op.dest_Op_Nil, clos_op.dest_Op]
  rename_i t o xs
  cases h : f o <;> cases xs <;> simp [h, and_assoc]

/- HOL4: dest_Const x = SOME i ⇔ x = IntOp (Const i) -/
theorem dest_Const_thm (x : op) (i : Int) :
    clos_op.dest_Const x = some i ↔ x = IntOp (Const i) := by
  cases x <;> simp [clos_op.dest_Const]
  rename_i o
  cases o <;> simp [clos_op.dest_Const]

/- HOL4: dest_Constant x = SOME i ⇔
  ∃s w j.
    x = BlockOp (Constant (ConstStr s)) ∧ i = Str s ∨
    x = BlockOp (Constant (ConstInt j)) ∧ i = Int j ∨
    x = BlockOp (Constant (ConstWord64 w)) ∧ i = W64 w -/
theorem dest_Constant_thm (x : op) (i : const_part) :
    clos_op.dest_Constant x = some i ↔
      ∃s w j,
        x = BlockOp (Constant (ConstStr s)) ∧ i = Str s ∨ x = BlockOp (Constant (ConstInt j)) ∧ i = const_part.Int j ∨
        x = BlockOp (Constant (ConstWord64 w)) ∧ i = W64 w := by
  cases x <;> simp [clos_op.dest_Constant]
  rename_i o
  cases o <;> simp [clos_op.dest_Constant]
  rename_i c
  cases c <;> simp [clos_op.dest_Constant, eq_comm]

/- HOL4: dest_Cons x = SOME i ⇔ x = BlockOp (Cons i) -/
theorem dest_Cons_thm (x : op) (i : Nat) :
    clos_op.dest_Cons x = some i ↔ x = BlockOp (Cons i) := by
  cases x <;> simp [clos_op.dest_Cons]
  rename_i o
  cases o <;> simp [clos_op.dest_Cons]

/- HOL4: bytes_to_mlstring bytes = text ⇔ bytes = MAP (n2w o ORD) (explode text) -/
theorem bytes_to_mlstring_eq (bytes : List word8) (text : mlstring.mlstring) :
    backend_common.bytes_to_mlstring bytes = text ↔ bytes = MAP (n2w ∘ ORD) (mlstring.explode text) := by
  have rt (w : word8) : (n2w ∘ ORD) (CHR (w2n w)) = w := by
    change BitVec.ofNat (dimindex (Fin 8)) (ORD (CHR w.toNat)) = w
    have hw : w.toNat < 256 := by simpa only [_root_.Aux.dimindex_8] using w.isLt
    simp [CHR, hw, ORD]
  constructor
  · intro h
    rw [← h]
    simp only [backend_common.bytes_to_mlstring, mlstring.explode_implode, MAP, List.map_map]
    have hh : (n2w ∘ ORD) ∘ (fun w : word8 => CHR (w2n w)) = id := funext rt
    rw [hh, List.map_id]
  · rintro rfl
    exact backend_common.bytes_to_mlstring_explode text

end clos_opProof

namespace Aux.M10PartF
open HOL closLang closSem clos_opProof

def TErr {α : Type} : semanticPrimitives.result α v :=
  semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error)

/-- `b` applied to a value behaves like an equality test against `vx`. -/
def EqTest (b : block_op) (vx : v) : Prop :=
  ∀ (κ φ : Type) (w : v) (s : state κ φ),
    (do_app (BlockOp .Equal) [w,vx] s = TErr ∨ do_app (BlockOp b) [w] s = do_app (BlockOp .Equal) [w,vx] s) ∧
    do_app (BlockOp .Equal) [vx,w] s = do_app (BlockOp .Equal) [w,vx] s

theorem equal_swap {κ φ : Type} (x y : v) (s : state κ φ) :
    do_app (BlockOp .Equal) [x,y] s = do_app (BlockOp .Equal) [y,x] s := by
  have h := closProps.do_cmp_eq_sym.1 x y
  simp only [do_app]
  cases h1 : do_cmp x y <;> cases h2 : do_cmp y x <;> simp_all

theorem eqTest_int (i : Int) : EqTest (.EqualConst (.Int i)) (Number i) := by
  intro κ φ w s
  refine ⟨?_,equal_swap _ _ _⟩
  cases w <;> simp [do_app,do_cmp,TErr]
  rw [semanticPrimitives.compare_int_eq_zero]
  exact congrArg Boolv (propext eq_comm)

theorem eqTest_word (i : word64) : EqTest (.EqualConst (.W64 i)) (Word64 i) := by
  intro κ φ w s
  refine ⟨?_,equal_swap _ _ _⟩
  cases w <;> simp [do_app,do_cmp,TErr]
  rw [semanticPrimitives.compare_int_eq_zero]
  refine congrArg Boolv (propext ?_)
  simp only [w2n,Int.natCast_inj,BitVec.toNat_inj]
  exact eq_comm

theorem eqTest_str (i : mlstring.mlstring) :
    EqTest (.EqualConst (.Str i)) (ByteVector (MAP (n2w ∘ ORD) (mlstring.explode i))) := by
  intro κ φ w s
  refine ⟨?_,equal_swap _ _ _⟩
  cases w <;> simp [do_app,do_cmp,TErr]
  rename_i cs
  rw [backend_common.bytes_to_mlstring_explode]
  have hh := semanticPrimitives.compare_lit_eq (ast.StrLit (backend_common.bytes_to_mlstring cs)) (ast.StrLit i)
  cases hc : semanticPrimitives.compare_lit (ast.StrLit (backend_common.bytes_to_mlstring cs)) (ast.StrLit i) with
  | Cmp_type_error => simp
  | Cmp_val n =>
    simp [hc,semanticPrimitives.lit_same_type,bytes_to_mlstring_eq] at hh
    simp [hh]

theorem cmp_nil (t i : Nat) (xs : List v) :
    ∃ n, do_cmp (Block t xs) (Block i []) = semanticPrimitives.Cmp_val n ∧ (n = 0 ↔ (t = i ∧ xs.length = 0)) := by
  cases xs with
  | nil =>
    by_cases ht : t = i
    · exact ⟨0,by simp [do_cmp,do_cmp_list,ht,LENGTH],by simp [ht]⟩
    · by_cases he : backend_common.is_exn_tag t
      · exact ⟨1,by simp [do_cmp,ht,he,LENGTH],by simp [ht]⟩
      · refine ⟨_,by simp only [do_cmp,LENGTH,ht,he,NULL,false_and,if_false,and_false,not_true]; rfl,?_⟩
        rw [semanticPrimitives.compare_int_eq_zero]
        simp only [List.length_nil,and_true]
        omega
  | cons x xs =>
    by_cases he : backend_common.is_exn_tag t
    · exact ⟨1,by simp [do_cmp,he,LENGTH],by simp⟩
    · by_cases ht : t = i
      · subst ht
        refine ⟨_,by simp only [do_cmp,LENGTH,he,if_false,if_true,true_and]; rw [if_neg (by simp)],?_⟩
        rw [semanticPrimitives.compare_int_eq_zero]
        simp
        omega
      · exact ⟨1,by simp [do_cmp,ht,he,LENGTH,NULL],by simp⟩

theorem eqTest_nil (i : Nat) : EqTest (.TagLenEq i 0) (Block i []) := by
  intro κ φ w s
  refine ⟨?_,equal_swap _ _ _⟩
  cases w with
  | Block t xs =>
    right
    obtain ⟨n,h1,h2⟩ := cmp_nil t i xs
    simp only [do_app,h1,h2,LENGTH]
  | _ => simp [do_app,do_cmp,TErr]

/-- A constant expression evaluates to `w` everywhere. -/
def IsConst (x : exp) (w : v) : Prop :=
  ∀ (κ φ : Type) (env : List v) (s : state κ φ), evaluate ([x],env,s) = (semanticPrimitives.Rval [w],s)

def partVal : const_part → v
  | .Int i => Number i
  | .Str s => ByteVector (MAP (n2w ∘ ORD) (mlstring.explode s))
  | .W64 w => Word64 w
  | .Con _ _ => closSem.Unit

theorem isConst_const {x : exp} {i : Int} (h : clos_op.dest_Op_Const x = some i) : IsConst x (Number i) := by
  obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp h
  have ho := (dest_Const_thm _ _).mp ho
  subst ho
  intro κ φ env s
  simp [evaluate_def,do_app,do_int_app,REVERSE]

theorem isConst_nil {x : exp} {i : Nat} (h : clos_op.dest_Op_Cons_Nil x = some i) : IsConst x (Block i []) := by
  obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp h
  have ho := (dest_Cons_thm _ _).mp ho
  subst ho
  intro κ φ env s
  simp [evaluate_def,do_app,REVERSE]

theorem isConst_constant {x : exp} {p : const_part} (h : clos_op.dest_Op_Constant x = some p) :
    IsConst x (partVal p) ∧ EqTest (.EqualConst p) (partVal p) := by
  obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp h
  obtain ⟨a,b,c,ho⟩ := (dest_Constant_thm _ _).mp ho
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨fun κ φ env s => by simp [evaluate_def,do_app,make_const,REVERSE,partVal],eqTest_str _⟩
  · exact ⟨fun κ φ env s => by simp [evaluate_def,do_app,make_const,REVERSE,partVal],eqTest_int _⟩
  · exact ⟨fun κ φ env s => by simp [evaluate_def,do_app,make_const,REVERSE,partVal],eqTest_word _⟩

theorem test_left {κ φ : Type} {x y : exp} {b : block_op} {w : v} {t : backend_common.tra}
    (hx : IsConst x w) (hb : EqTest b w) {env : List v} {s s1 : state κ φ}
    {res : semanticPrimitives.result (List v) v}
    (he : evaluate ([Op t (BlockOp .Equal) [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    evaluate ([Op .None (BlockOp b) [y]],env,s) = (res,s1) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,closProps.evaluate_CONS,hx] at he
  rw [evaluate_def.2.2.2.2.2.2.2.1]
  rcases hy : evaluate ([y],env,s) with ⟨ry,sy⟩
  dsimp only at he
  rw [hy] at he
  cases ry with
  | Rerr e => simpa using he
  | Rval vy =>
    obtain ⟨u,rfl⟩ := closProps.evaluate_SING hy
    simp only [HD,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at he ⊢
    rw [if_neg (by simp),if_neg (by simp)] at he ⊢
    rcases (hb κ φ u sy).1 with h | h
    · rw [h] at he
      simp only [TErr,Prod.mk.injEq] at he
      exact absurd he.1.symm hr
    · rw [h]; exact he

theorem test_right {κ φ : Type} {x y : exp} {b : block_op} {w : v} {t : backend_common.tra}
    (hy : IsConst y w) (hb : EqTest b w) {env : List v} {s s1 : state κ φ}
    {res : semanticPrimitives.result (List v) v}
    (he : evaluate ([Op t (BlockOp .Equal) [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    evaluate ([Op .None (BlockOp b) [x]],env,s) = (res,s1) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,closProps.evaluate_CONS] at he
  rw [evaluate_def.2.2.2.2.2.2.2.1]
  rcases hx : evaluate ([x],env,s) with ⟨rx,sx⟩
  rw [hx] at he
  cases rx with
  | Rerr e => simpa using he
  | Rval vx =>
    obtain ⟨u,rfl⟩ := closProps.evaluate_SING hx
    simp only [hy κ φ env sx,HD,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at he ⊢
    rw [if_neg (by simp),if_neg (by simp)] at he ⊢
    rw [(hb κ φ u sx).2] at he
    rcases (hb κ φ u sx).1 with h | h
    · rw [h] at he
      simp only [TErr,Prod.mk.injEq] at he
      exact absurd he.1.symm hr
    · rw [h]; exact he

theorem test_both {κ φ : Type} {x y : exp} {b : block_op} {w u : v} {t : backend_common.tra} {q : Prop}
    (hx : IsConst x w) (hy : IsConst y u) (hb : EqTest b w)
    (hq : ∀ s : state κ φ, do_app (BlockOp b) [u] s = semanticPrimitives.Rval (Boolv q,s) ∨ do_app (BlockOp b) [u] s = TErr)
    {env : List v} {s s1 : state κ φ}
    {res : semanticPrimitives.result (List v) v}
    (he : evaluate ([Op t (BlockOp .Equal) [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    evaluate ([clos_op.MakeBool q],env,s) = (res,s1) := by
  have h := test_left hx hb he hr
  rw [evaluate_def.2.2.2.2.2.2.2.1,hy] at h
  simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append] at h
  rw [if_neg (by simp),if_neg (by simp)] at h
  rw [evaluate_MakeBool]
  rcases hq s with h' | h'
  · rw [h'] at h; exact h
  · rw [h'] at h
    simp only [TErr,Prod.mk.injEq] at h
    exact absurd h.1.symm hr

theorem direct_ok {κ φ : Type} :
    ∀x y env (s : state κ φ) res s1 t z,
        evaluate ([Op t (BlockOp Equal) [x, y]],env,s) = (res,s1) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) ∧ clos_op.eq_direct x y = some z →
        evaluate ([z],env,s) = (res,s1) := by
  rintro x y env s res s1 t z ⟨he,hr,hz⟩
  have expl {a b : mlstring.mlstring} : MAP (n2w ∘ ORD) (mlstring.explode a) = (MAP (n2w ∘ ORD) (mlstring.explode b) : List word8) ↔ a = b := by
    constructor
    · intro h
      have h1 := (bytes_to_mlstring_eq _ b).mpr h
      rwa [backend_common.bytes_to_mlstring_explode] at h1
    · rintro rfl; rfl
  have h1 : ∀ z, clos_op.eq_direct_const x y = some z → evaluate ([z],env,s) = (res,s1) := by
    intro z hz
    unfold clos_op.eq_direct_const at hz
    split at hz <;> simp only [Option.some.injEq] at hz
    · rename_i a b ha hb; subst z
      exact test_both (isConst_const ha) (isConst_const hb) (eqTest_int a) (fun s => by simp [do_app]) he hr
    · rename_i a ha hb; subst z
      exact test_left (isConst_const ha) (eqTest_int a) he hr
    · rename_i a ha hb; subst z
      exact test_right (isConst_const hb) (eqTest_int a) he hr
    · cases hz
  have h2 : ∀ z, clos_op.eq_direct_constant x y = some z → evaluate ([z],env,s) = (res,s1) := by
    intro z hz
    unfold clos_op.eq_direct_constant at hz
    split at hz <;> simp only [Option.some.injEq] at hz
    · rename_i a b ha hb; subst z
      refine test_both (isConst_constant ha).1 (isConst_constant hb).1 (isConst_constant ha).2 (fun s => ?_) he hr
      cases a <;> cases b <;> simp [do_app,partVal,TErr,expl,closSem.Unit]
      exact congrArg Boolv (propext eq_comm)
    · rename_i a ha hb; subst z
      exact test_left (isConst_constant ha).1 (isConst_constant ha).2 he hr
    · rename_i a ha hb; subst z
      exact test_right (isConst_constant hb).1 (isConst_constant hb).2 he hr
    · cases hz
  have h3 : ∀ z, clos_op.eq_direct_nil x y = some z → evaluate ([z],env,s) = (res,s1) := by
    intro z hz
    unfold clos_op.eq_direct_nil at hz
    split at hz <;> simp only [Option.some.injEq] at hz
    · rename_i a b ha hb; subst z
      refine test_both (isConst_nil ha) (isConst_nil hb) (eqTest_nil a) (fun s => ?_) he hr
      left; simp [do_app,LENGTH]; exact congrArg Boolv (propext eq_comm)
    · rename_i a ha hb; subst z
      exact test_left (isConst_nil ha) (eqTest_nil a) he hr
    · rename_i a ha hb; subst z
      exact test_right (isConst_nil hb) (eqTest_nil a) he hr
    · cases hz
  unfold clos_op.eq_direct at hz
  cases e1 : clos_op.eq_direct_const x y with
  | some u => simp_all
  | none =>
    cases e2 : clos_op.eq_direct_constant x y with
    | some u => simp_all
    | none => simp_all

end Aux.M10PartF

namespace clos_opProof
open HOL closLang closSem

/- HOL4: ∀x y env s res s1 t z.
    evaluate ([Op t (BlockOp Equal) [x; y]],env,s) = (res,s1) ∧
    res ≠ Rerr (Rabort Rtype_error) ∧
    eq_direct x y = SOME z ⇒
    evaluate ([z],env,s) = (res,s1) -/
theorem eq_direct_thm {κ φ : Type} :
    ∀x y env (s : state κ φ) res s1 t z,
        evaluate ([Op t (BlockOp Equal) [x, y]],env,s) = (res,s1) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) ∧ clos_op.eq_direct x y = some z →
        evaluate ([z],env,s) = (res,s1) := by
  exact _root_.Aux.M10PartF.direct_ok

/- HOL4: dont_lift x ⇔
  (∃t i. x = Op t (IntOp (Const i)) []) ∨
  (∃t n. x = Op t (BlockOp (Cons n)) []) ∨
  (∃t s. x = Op t (BlockOp (Constant (ConstStr s))) []) ∨
  (∃t i. x = Op t (BlockOp (Constant (ConstInt i))) []) ∨
  (∃t w. x = Op t (BlockOp (Constant (ConstWord64 w))) []) -/
theorem dont_lift_thm (x : exp) :
    clos_op.dont_lift x ↔
      (∃t i, x = Op t (IntOp (Const i)) []) ∨ (∃t n, x = Op t (BlockOp (Cons n)) []) ∨
      (∃t s, x = Op t (BlockOp (Constant (ConstStr s))) []) ∨ (∃t i, x = Op t (BlockOp (Constant (ConstInt i))) []) ∨
      ∃t w, x = Op t (BlockOp (Constant (ConstWord64 w))) [] := by
  have iss {α : Type} (o : Option α) : IS_SOME o ↔ ∃ a, o = some a := by
    cases o <;> simp [IS_SOME]
  simp only [clos_op.dont_lift, iss, clos_op.dest_Op_Const, clos_op.dest_Op_Cons_Nil,
    clos_op.dest_Op_Constant, dest_Op_Nil_thm, dest_Const_thm, dest_Cons_thm, dest_Constant_thm]
  constructor
  · rintro (⟨i, t, o, rfl, rfl⟩ | ⟨i, t, o, rfl, rfl⟩ | ⟨i, t, o, rfl, s, w, j, h⟩)
    · exact Or.inl ⟨t, i, rfl⟩
    · exact Or.inr (Or.inl ⟨t, i, rfl⟩)
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨t, s, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, j, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, w, rfl⟩)))
  · rintro (⟨t, i, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, s, rfl⟩ | ⟨t, i, rfl⟩ | ⟨t, w, rfl⟩)
    · exact Or.inl ⟨i, t, _, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨n, t, _, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, t, _, rfl, s, 0, 0, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨_, t, _, rfl, mlstring.implode [], 0, i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact Or.inr (Or.inr ⟨_, t, _, rfl, mlstring.implode [], w, 0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)

/- HOL4: dont_lift x ⇒ pure x -/
theorem dont_lift_pure (x : exp) :
    clos_op.dont_lift x → closLang.pure x := by
  intro h
  rcases (dont_lift_thm x).mp h with ⟨t, i, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, s, rfl⟩ | ⟨t, i, rfl⟩ | ⟨t, w, rfl⟩ <;>
    simp [closLang.pure, closLang.pure_op]

/- HOL4: dont_lift x ∧ evaluate ([x],env,s1) = (res,s2) ⇒
  ∃v. res = Rval [v] ∧ s2 = s1 -/
theorem dont_lift_Rval {κ φ : Type} (s1 s2 : state κ φ) (env : List v) (x : exp) (res : semanticPrimitives.result (List v) v) :
    clos_op.dont_lift x ∧ evaluate ([x],env,s1) = (res,s2) → ∃v, res = semanticPrimitives.Rval [v] ∧ s2 = s1 := by
  rintro ⟨hd, he⟩
  rcases (dont_lift_thm x).mp hd with ⟨t, i, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, st, rfl⟩ | ⟨t, i, rfl⟩ | ⟨t, w, rfl⟩ <;>
    simp [evaluate_def, do_app, do_int_app, make_const, REVERSE] at he <;>
    obtain ⟨rfl, rfl⟩ := he <;> exact ⟨_, rfl, rfl⟩

/- HOL4: evaluate ([x],env,s1) = (Rval [v],s2:('a,'b) state) ∧ dont_lift x ⇒
  evaluate ([x],env1,s) = (Rval [v],s:('a,'b) state) -/
theorem evaluate_dont_lift {κ φ : Type} (s1 s2 s : state κ φ) (x : exp) (env env1 : List v) (v : v) :
    evaluate ([x],env,s1) = (semanticPrimitives.Rval [v],s2) ∧ clos_op.dont_lift x → evaluate ([x],env1,s) = (semanticPrimitives.Rval [v],s) := by
  rintro ⟨he, hd⟩
  rcases (dont_lift_thm x).mp hd with ⟨t, i, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, st, rfl⟩ | ⟨t, i, rfl⟩ | ⟨t, w, rfl⟩ <;>
    simp [evaluate_def, do_app, do_int_app, make_const, REVERSE] at he ⊢ <;>
    exact he.1

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ⇒
    ∃binds1. binds2 = binds ++ binds1 -/
theorem lift_exps_acc :
    ∀xs n binds ys k binds2, clos_op.lift_exps xs n binds = (ys,k,binds2) → ∃binds1, binds2 = binds ++ binds1 := by
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n b =>
    intro ys k c h
    simp only [clos_op.lift_exps] at h
    cases h
    exact ⟨[], by simp⟩
  case case2 x xs n b hd ys m c he ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hd, he] at h
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj h
    exact ih _ _ _ he
  case case3 xs n b t tag zs zs' m c he ys k d he' hd ih1 ih2 =>
    intro ys' k' d' h
    simp only [clos_op.lift_exps, if_neg hd, he, he'] at h
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj h
    rcases ih1 _ _ _ he with ⟨a, ha⟩
    rcases ih2 _ _ _ he' with ⟨b, hb⟩
    exact ⟨a ++ b, by simp [ha, hb, List.append_assoc]⟩
  case case4 x xs n b hd ys m c he hn ih =>
    intro ys' k c' h
    have eqn : clos_op.lift_exps (x::xs) n b = (Var .None n::ys,m,c) := by
      rw [clos_op.lift_exps, if_neg hd, he]
      exact hn
    rw [eqn] at h
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj h
    rcases ih _ _ _ he with ⟨a, ha⟩
    exact ⟨x :: a, by simpa [List.append_assoc] using ha⟩

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ∧ n = LENGTH binds ⇒
    k = LENGTH binds2 -/
theorem lift_exps_n :
    ∀xs n binds ys k binds2, clos_op.lift_exps xs n binds = (ys,k,binds2) ∧ n = LENGTH binds → k = LENGTH binds2 := by
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n b =>
    rintro ys k c ⟨h, hn⟩
    simp only [clos_op.lift_exps, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact hn
  case case2 x xs n b hd ys m c he ih =>
    rintro ys' k c' ⟨h, hn⟩
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hd, he] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ih _ _ _ ⟨he, hn⟩
  case case3 xs n b t tag zs zs' m c he ys k d he' hd ih1 ih2 =>
    rintro ys' k' d' ⟨h, hn⟩
    simp only [clos_op.lift_exps, if_neg hd, he, he', Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ih2 _ _ _ ⟨he', ih1 _ _ _ ⟨he, hn⟩⟩
  case case4 x xs n b hd ys m c he hn ih =>
    rintro ys' k c' ⟨h, hb⟩
    rw [clos_op.lift_exps, if_neg hd, he] at h
    · rcases Prod.mk.inj h with ⟨_, rfl, rfl⟩
      exact ih _ _ _ ⟨he, by simpa [LENGTH, hb]⟩
    · exact hn

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ⇒
    LENGTH xs = LENGTH ys -/
theorem lift_exps_length :
    ∀xs n binds ys k binds2, clos_op.lift_exps xs n binds = (ys,k,binds2) → LENGTH xs = LENGTH ys := by
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n b =>
    intro ys k c h
    simp only [clos_op.lift_exps, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    rfl
  case case2 x xs n b hd ys m c he ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hd, he] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    simpa [LENGTH] using congrArg Nat.succ (ih _ _ _ he)
  case case3 xs n b t tag zs zs' m c he ys k d he' hd ih1 ih2 =>
    intro ys' k' d' h
    simp only [clos_op.lift_exps, if_neg hd, he, he', Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    simpa [LENGTH] using congrArg Nat.succ (ih2 _ _ _ he')
  case case4 x xs n b hd ys m c he hn ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps, if_neg hd, he] at h
    · rcases Prod.mk.inj h with ⟨rfl, _, _⟩
      simpa [LENGTH] using congrArg Nat.succ (ih _ _ _ he)
    · exact hn

/- HOL4: ∀xs n binds env s0 ys k vs0 binds2 s1 (s2:('a,'b) state) res0.
    evaluate (binds,env,s0) = (Rval vs0,s1) ∧
    evaluate (xs,env,s1) = (res0,s2) ∧ n = LENGTH binds ∧
    lift_exps xs n binds = (ys,k,binds2) ⇒
    ∃res.
      evaluate (binds2,env,s0) = (res,s2) ∧
      (∀err. res = Rerr err ⇒ res0 = res) ∧
      ∀ws (s3:('a,'b) state) bind_vals.
        res = Rval bind_vals ⇒
        ∃vs. res0 = Rval vs ∧
             evaluate (ys,bind_vals++ws,s3) = (Rval vs,s3) -/
theorem lift_exps_thm {κ φ : Type} :
    ∀xs n binds env (s0 : state κ φ) ys k vs0 binds2 s1 s2 res0,
        evaluate (binds,env,s0) = (semanticPrimitives.Rval vs0,s1) ∧ evaluate (xs,env,s1) = (res0,s2) ∧ n = LENGTH binds ∧
        clos_op.lift_exps xs n binds = (ys,k,binds2) →
        ∃res,
          evaluate (binds2,env,s0) = (res,s2) ∧ (∀err, res = semanticPrimitives.Rerr err → res0 = res) ∧
          ∀ws (s3 : state κ φ) bind_vals, res = semanticPrimitives.Rval bind_vals → ∃vs, res0 = semanticPrimitives.Rval vs ∧ evaluate (ys,bind_vals ++ ws,s3) = (semanticPrimitives.Rval vs,s3) := by
  have ext_err (bs cs : List exp) (env : List v) (s t : state κ φ)
      (e : semanticPrimitives.error_result v) (hp : ∃es,cs = bs ++ es)
      (he : evaluate (bs,env,s) = (semanticPrimitives.Rerr e,t)) :
      evaluate (cs,env,s) = (semanticPrimitives.Rerr e,t) := by
    obtain ⟨es,rfl⟩ := hp
    rw [closProps.evaluate_APPEND,he]
  have ext_vals (bs cs : List exp) (env : List v) (s t u : state κ φ)
      (vs ws : List v) (hp : ∃es,cs = bs ++ es)
      (hb : evaluate (bs,env,s) = (semanticPrimitives.Rval vs,t))
      (hc : evaluate (cs,env,s) = (semanticPrimitives.Rval ws,u)) :
      ∃zs,ws = vs ++ zs := by
    obtain ⟨es,rfl⟩ := hp
    rw [closProps.evaluate_APPEND,hb] at hc
    dsimp only at hc
    rcases he : evaluate (es,env,t) with ⟨r,t'⟩
    rw [he] at hc
    cases r with
    | Rerr e => cases hc
    | Rval zs => cases hc; exact ⟨zs,rfl⟩
  have el_end (vs : List v) (x : v) (ws : List v) :
      EL vs.length (vs ++ x :: ws) = x := by
    induction vs with
    | nil => rfl
    | cons y ys ih => simpa only [List.length_cons,List.cons_append,EL] using ih
  intro xs n binds
  induction xs,n,binds using clos_op.lift_exps.induct
  case case1 n bs =>
    rintro env s0 ys k vs0 bs2 s1 s2 res0 ⟨hb,hx,hn,hl⟩
    simp only [clos_op.lift_exps,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl⟩
    simp only [evaluate_def.1,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl⟩
    refine ⟨semanticPrimitives.Rval vs0,hb,?_,?_⟩
    · intro e h; cases h
    · intro ws s3 bv h
      exact ⟨[],rfl,evaluate_def.1 _ _⟩
  case case2 x xs n bs hd ys m cs he ih =>
    rintro env s0 ys' k vs0 bs2 s1 s2 res0 ⟨hb,hx,hn,hl⟩
    rw [clos_op.lift_exps.eq_def] at hl
    dsimp only at hl
    rw [if_pos hd,he] at hl
    rcases Prod.mk.inj hl with ⟨rfl,rfl,rfl⟩
    rcases hx1 : evaluate ([x],env,s1) with ⟨rx,sx⟩
    obtain ⟨vx,hvx,hsx⟩ := dont_lift_Rval _ _ _ _ _ ⟨hd,hx1⟩
    cases hvx
    subst sx
    rw [closProps.evaluate_CONS,hx1] at hx
    dsimp only at hx
    rcases ht : evaluate (xs,env,s1) with ⟨rt,st⟩
    rw [ht] at hx
    rcases rt with vt|err
    · simp only [HD,Prod.mk.injEq] at hx
      rcases hx with ⟨rfl,rfl⟩
      obtain ⟨r,hr,herr,hval⟩ := ih env s0 ys m vs0 cs s1 st
        (semanticPrimitives.Rval vt) ⟨hb,ht,hn,he⟩
      refine ⟨r,hr,?_,?_⟩
      · intro e h
        have hh := herr e h
        cases hh.trans h
      · intro ws s3 bv hv
        obtain ⟨vs,hvs,hev⟩ := hval ws s3 bv hv
        cases hvs
        refine ⟨vx::vt,rfl,?_⟩
        simp only [closProps.evaluate_CONS,evaluate_dont_lift s1 s1 s3 x env (bv++ws) vx ⟨hx1,hd⟩,hev,HD]
    · simp only [Prod.mk.injEq] at hx
      rcases hx with ⟨rfl,rfl⟩
      obtain ⟨r,hr,herr,hval⟩ := ih env s0 ys m vs0 cs s1 st
        (semanticPrimitives.Rerr err) ⟨hb,ht,hn,he⟩
      refine ⟨r,hr,herr,?_⟩
      intro ws s3 bv hv
      obtain ⟨vs,hvs,_⟩ := hval ws s3 bv hv
      cases hvs
  case case3 xs n bs t tag zs zs' m cs he ys k ds he' hd ih1 ih2 =>
    rintro env s0 ys' k' vs0 bs2 s1 s2 res0 ⟨hb,hx,hn,hl⟩
    simp only [clos_op.lift_exps,if_neg hd,he,he',Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl⟩
    have hp := lift_exps_acc xs m cs ys k ds he'
    rcases hz : evaluate (zs,env,s1) with ⟨rz,sz⟩
    have hop : evaluate ([Op t (BlockOp (Cons tag)) zs],env,s1) =
        (match rz with
         | .Rval vs => semanticPrimitives.Rval [Block tag (REVERSE vs)]
         | .Rerr e => semanticPrimitives.Rerr e,sz) := by
      cases rz <;> simp [evaluate_def.2.2.2.2.2.2.2.1,hz,do_app]
    rw [closProps.evaluate_CONS,hop] at hx
    obtain ⟨r1,hr1,herr1,hval1⟩ := ih1 env s0 zs' m vs0 cs s1 sz rz ⟨hb,hz,hn,he⟩
    cases rz with
    | Rerr e =>
      simp only [Prod.mk.injEq] at hx
      rcases hx with ⟨rfl,rfl⟩
      cases r1 with
      | Rval bv =>
        obtain ⟨vs,hvs,_⟩ := hval1 [] s0 bv rfl
        cases hvs
      | Rerr err =>
        refine ⟨semanticPrimitives.Rerr err,ext_err cs ds env s0 sz err hp hr1,?_,?_⟩
        · intro _ _; exact herr1 err rfl
        · intro _ _ _ h; cases h
    | Rval vz =>
      dsimp only at hx
      cases r1 with
      | Rerr err => cases herr1 err rfl
      | Rval bv1 =>
        have hm := lift_exps_n zs n bs zs' m cs ⟨he,hn⟩
        rcases ht : evaluate (xs,env,sz) with ⟨rt,st⟩
        rw [ht] at hx
        obtain ⟨r2,hr2,herr2,hval2⟩ := ih2 env s0 ys k bv1 ds sz st rt ⟨hr1,ht,hm,he'⟩
        cases rt with
        | Rerr e =>
          simp only [Prod.mk.injEq] at hx
          rcases hx with ⟨rfl,rfl⟩
          refine ⟨r2,hr2,herr2,?_⟩
          intro ws s3 bv h
          obtain ⟨vs,hvs,_⟩ := hval2 ws s3 bv h
          cases hvs
        | Rval vt =>
          simp only [HD,Prod.mk.injEq] at hx
          rcases hx with ⟨rfl,rfl⟩
          refine ⟨r2,hr2,?_,?_⟩
          · intro e h; cases (herr2 e h).trans h
          · intro ws s3 bv h
            have hb2 := hr2
            rw [h] at hb2
            obtain ⟨extra,hbv⟩ := ext_vals cs ds env s0 sz st bv1 bv hp hr1 hb2
            obtain ⟨vzs,hvzs,hevzs⟩ := hval1 (extra++ws) s3 bv1 rfl
            cases hvzs
            obtain ⟨vts,hvts,hevts⟩ := hval2 ws s3 bv h
            cases hvts
            have hzs : evaluate (zs',bv++ws,s3) = (semanticPrimitives.Rval vz,s3) := by
              simpa only [hbv,List.append_assoc] using hevzs
            refine ⟨Block tag (REVERSE vz)::vt,rfl,?_⟩
            rw [closProps.evaluate_CONS]
            have hh : evaluate ([Op .None (BlockOp (Cons tag)) zs'],bv++ws,s3) =
                (semanticPrimitives.Rval [Block tag (REVERSE vz)],s3) := by
              simp [evaluate_def.2.2.2.2.2.2.2.1,hzs,do_app]
            simp only [hh,hevts,HD]
  case case4 x xs n bs hd ys m cs he hnot ih =>
    rintro env s0 ys' k vs0 bs2 s1 s2 res0 ⟨hb,hx,hn,hl⟩
    rw [clos_op.lift_exps,if_neg hd,he] at hl
    · rcases Prod.mk.inj hl with ⟨rfl,rfl,rfl⟩
      have hp := lift_exps_acc xs (n+1) (bs++[x]) ys m cs he
      rcases hx1 : evaluate ([x],env,s1) with ⟨rx,sx⟩
      rw [closProps.evaluate_CONS,hx1] at hx
      cases rx with
      | Rerr e =>
        simp only [Prod.mk.injEq] at hx
        rcases hx with ⟨rfl,rfl⟩
        have hbs : evaluate (bs++[x],env,s0) = (semanticPrimitives.Rerr e,sx) := by
          simp only [closProps.evaluate_APPEND,hb,hx1]
        refine ⟨semanticPrimitives.Rerr e,ext_err _ _ _ _ _ _ hp hbs,?_,?_⟩
        · intro _ _; rfl
        · intro _ _ _ h; cases h
      | Rval vx =>
        obtain ⟨v,rfl⟩ := closProps.evaluate_SING hx1
        have hbs : evaluate (bs++[x],env,s0) = (semanticPrimitives.Rval (vs0++[v]),sx) := by
          simp only [closProps.evaluate_APPEND,hb,hx1]
        dsimp only at hx
        rcases ht : evaluate (xs,env,sx) with ⟨rt,st⟩
        rw [ht] at hx
        obtain ⟨r,hr,herr,hval⟩ := ih env s0 ys m (vs0++[v]) cs sx st rt
          ⟨hbs,ht,by simpa [LENGTH,hn],he⟩
        cases rt with
        | Rerr e =>
          simp only [Prod.mk.injEq] at hx
          rcases hx with ⟨rfl,rfl⟩
          refine ⟨r,hr,herr,?_⟩
          intro ws s3 bv h
          obtain ⟨vs,hvs,_⟩ := hval ws s3 bv h
          cases hvs
        | Rval vt =>
          simp only [HD,Prod.mk.injEq] at hx
          rcases hx with ⟨rfl,rfl⟩
          refine ⟨r,hr,?_,?_⟩
          · intro e h; cases (herr e h).trans h
          · intro ws s3 bv h
            have hb2 := hr
            rw [h] at hb2
            obtain ⟨extra,hbv⟩ := ext_vals _ _ _ _ _ _ _ _ hp hbs hb2
            obtain ⟨vs,hvs,hevs⟩ := hval ws s3 bv h
            cases hvs
            have hlen : n = vs0.length := hn.trans (closProps.evaluate_IMP_LENGTH hb)
            have hv : evaluate ([Var .None n],bv++ws,s3) = (semanticPrimitives.Rval [v],s3) := by
              have hlt : n < LENGTH (bv++ws) := by simp [LENGTH,hbv,hlen]
              rw [evaluate_def.2.2.1,if_pos hlt]
              simp only [hbv,List.append_assoc,List.singleton_append,List.cons_append,hlen]
              rw [el_end]
            refine ⟨v::vt,rfl,?_⟩
            simp only [closProps.evaluate_CONS,hv,hevs,HD]
    · exact hnot

/- HOL4: lift_exps [x] 0 [] = ([y],n,binds) ∧
  evaluate ([x],env,s1) = (res,s2) ⇒
  evaluate ([Let None binds y],env,s1) = (res,s2) -/
theorem lift_exps_Let {κ φ : Type} (s1 s2 : state κ φ) (env : List v) (x y : exp) (n : Nat) (binds : List exp) (res : semanticPrimitives.result (List v) v) :
    clos_op.lift_exps [x] 0 [] = ([y],n,binds) ∧ evaluate ([x],env,s1) = (res,s2) →
      evaluate ([Let .None binds y],env,s1) = (res,s2) := by
  rintro ⟨hl,he⟩
  obtain ⟨r,hb,herr,hval⟩ := lift_exps_thm [x] 0 [] env s1 [y] n [] binds s1 s2 res
    ⟨evaluate_def.1 _ _,he,rfl,hl⟩
  rw [evaluate_def.2.2.2.2.1,hb]
  cases r with
  | Rerr err => rw [herr err rfl]
  | Rval vals =>
    obtain ⟨vs,hr,hy⟩ := hval env s2 vals rfl
    rw [hr]
    exact hy

/- HOL4: ∀x. simple_exp x ⇒ pure x -/
theorem simple_exp_pure :
    ∀x, simple_exp x → closLang.pure x := by
  intro x h
  induction h <;> simp_all [closLang.pure, closLang.pure_op]

/- HOL4: EVERY simple_exp xs ⇒ EVERY pure xs -/
theorem simple_exp_pure_every (xs : List exp) :
    EVERY simple_exp xs → EVERY closLang.pure xs := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih =>
    simp only [EVERY]
    rintro ⟨hx, hxs⟩
    exact ⟨simple_exp_pure x hx, ih hxs⟩

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ⇒ EVERY simple_exp ys -/
theorem lift_exps_simple_exp :
    ∀xs n binds ys k binds2, clos_op.lift_exps xs n binds = (ys,k,binds2) → EVERY simple_exp ys := by
  have dl (x : exp) (h : clos_op.dont_lift x) : simple_exp x := by
    rcases (dont_lift_thm x).mp h with ⟨t, i, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, s, rfl⟩ | ⟨t, i, rfl⟩ | ⟨t, w, rfl⟩
    · exact simple_exp.int _ _
    · exact simple_exp.cons _ _ (by simp)
    · exact simple_exp.str _ _
    · exact simple_exp.cint _ _
    · exact simple_exp.word _ _
  have ev (es : List exp) : EVERY simple_exp es ↔ ∀ x ∈ es, simple_exp x := by
    induction es <;> simp_all [EVERY]
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n b =>
    intro ys k c h
    rw [clos_op.lift_exps] at h
    cases h
    trivial
  case case2 x xs n b hd ys m c he ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hd, he] at h
    rcases Prod.mk.inj h with ⟨rfl, _, _⟩
    exact ⟨dl x hd, ih _ _ _ he⟩
  case case3 xs n b t tag zs zs' m c he ys k d he' hd ih1 ih2 =>
    intro ys' k' d' h
    simp only [clos_op.lift_exps, if_neg hd, he, he', Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    exact ⟨simple_exp.cons _ _ ((ev _).mp (ih1 _ _ _ he)), ih2 _ _ _ he'⟩
  case case4 x xs n b hd ys m c he hn ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps, if_neg hd, he] at h
    · rcases Prod.mk.inj h with ⟨rfl, _, _⟩
      exact ⟨simple_exp.var _ _, ih _ _ _ he⟩
    · exact hn

end clos_opProof

namespace Aux.M10PartD
open HOL closLang closSem clos_opProof

theorem evaluate_conj_append {κ φ : Type} (s : state κ φ) (env : List v) :
    ∀ xs, EVERY closLang.pure xs → ∀ b : Prop,
      evaluate ([clos_op.ConjList xs],env,s) = (semanticPrimitives.Rval [Boolv b],s) →
      ∀ ys, evaluate ([clos_op.ConjList (xs ++ ys)],env,s) =
        if b then evaluate ([clos_op.ConjList ys],env,s)
        else (semanticPrimitives.Rval [Boolv False],s) := by
  have hb : Boolv True ≠ Boolv False := by
    simp [Boolv,backend_common.true_tag,backend_common.false_tag]
  intro xs
  induction xs with
  | nil =>
    intro hp b he ys
    have ht : b := by
      by_cases hn : b
      · exact hn
      · simp [clos_op.ConjList,evaluate_MakeBool,hn,hb] at he
    simp [ht]
  | cons x xs ih =>
    intro hp b he ys
    cases xs with
    | nil =>
      change evaluate ([x],env,s) = _ at he
      cases ys with
      | nil => by_cases h : b <;> simp [h,clos_op.ConjList,he,evaluate_MakeBool]
      | cons y ys =>
        by_cases h : b <;>
          simp [clos_op.ConjList,evaluate_def.2.2.2.1,he,HD,h,hb,evaluate_MakeBool]
    | cons z zs =>
      have hpure := closProps.pure_correct (env := env) (s := s) hp.1
      rw [clos_op.ConjList,evaluate_def.2.2.2.1] at he
      cases hx : evaluate ([x],env,s) with
      | mk res s1 =>
        rw [hx] at he hpure
        cases res with
        | Rerr e => cases he
        | Rval vs =>
          rcases hpure with ⟨hs,hl⟩
          subst s1
          cases vs with
          | nil => simp [LENGTH] at hl
          | cons w ws =>
            have hw : ws = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hl)
            subst ws
            dsimp only at he
            by_cases ht : Boolv True = w
            · simp only [HD,if_pos ht] at he
              have hh := ih hp.2 b he ys
              simpa only [List.cons_append,clos_op.ConjList,evaluate_def.2.2.2.1,hx,HD,if_pos ht] using hh
            · by_cases hf : Boolv False = w
              · have hn : ¬b := by
                  intro hb'
                  simp [HD,ht,hf,evaluate_MakeBool,hb',Ne.symm hb] at he
                  exact ht he.symm
                simp [List.cons_append,clos_op.ConjList,evaluate_def.2.2.2.1,hx,HD,ht,hf,hn,evaluate_MakeBool]
              · simp [HD,ht,hf] at he

end Aux.M10PartD

namespace clos_opProof
open HOL closLang closSem

/- HOL4: ∀xs ys.
    evaluate ([ConjList xs],env1,r) = (Rval [Boolv F],r) ∧ EVERY pure xs ⇒
    evaluate ([ConjList (xs ++ ys)],env1,r) = (Rval [Boolv F],r:('c,'ffi) state) -/
theorem evaluate_ConjList_append_F {κ φ : Type} (r : state κ φ) (env1 : List v) :
    ∀xs ys,
        evaluate ([clos_op.ConjList xs],env1,r) = (semanticPrimitives.Rval [Boolv False],r) ∧ EVERY closLang.pure xs →
        evaluate ([clos_op.ConjList (xs ++ ys)],env1,r) = (semanticPrimitives.Rval [Boolv False],r) := by
  rintro xs ys ⟨he,hp⟩
  simpa using _root_.Aux.M10PartD.evaluate_conj_append r env1 xs hp False he ys

/- HOL4: ∀xs ys.
    evaluate ([ConjList xs],env1,r) = (Rval [Boolv T],r) ∧ EVERY pure xs ⇒
    evaluate ([ConjList (xs ++ ys)],env1,r) =
    evaluate ([ConjList ys],env1,r:('c,'ffi) state) -/
theorem evaluate_ConjList_append_T {κ φ : Type} (r : state κ φ) (env1 : List v) :
    ∀xs ys,
        evaluate ([clos_op.ConjList xs],env1,r) = (semanticPrimitives.Rval [Boolv True],r) ∧ EVERY closLang.pure xs →
        evaluate ([clos_op.ConjList (xs ++ ys)],env1,r) = evaluate ([clos_op.ConjList ys],env1,r) := by
  rintro xs ys ⟨he,hp⟩
  simpa using _root_.Aux.M10PartD.evaluate_conj_append r env1 xs hp True he ys

/- HOL4: evaluate ([x],env,r) = (Rval [Boolv F],r) ⇒
  evaluate ([ConjList (x::xs)],env,r) = (Rval [Boolv F],r) -/
theorem evaluate_ConjList_F {κ φ : Type} (r : state κ φ) (env : List v) (x : exp) (xs : List exp) :
    evaluate ([x],env,r) = (semanticPrimitives.Rval [Boolv False],r) → evaluate ([clos_op.ConjList (x::xs)],env,r) = (semanticPrimitives.Rval [Boolv False],r) := by
  intro h
  cases xs with
  | nil => exact h
  | cons y ys =>
    rw [clos_op.ConjList]
    simp [evaluate_def, h, HD, Boolv, backend_common.true_tag, backend_common.false_tag, evaluate_MakeBool]

/- HOL4: evaluate ([x],env,r) = (Rval [Boolv T],r) ∧
  evaluate ([ConjList xs],env,r) = res ⇒
  evaluate ([ConjList (x::xs)],env,r) = res -/
theorem evaluate_ConjList_T {κ φ : Type} (r : state κ φ) (env : List v) (x : exp) (xs : List exp) (res : semanticPrimitives.result (List v) v × state κ φ) :
    evaluate ([x],env,r) = (semanticPrimitives.Rval [Boolv True],r) ∧ evaluate ([clos_op.ConjList xs],env,r) = res →
      evaluate ([clos_op.ConjList (x::xs)],env,r) = res := by
  rintro ⟨h, ht⟩
  cases xs with
  | nil =>
    rw [clos_op.ConjList] at ht
    simpa [clos_op.ConjList, h, evaluate_MakeBool] using ht
  | cons y ys =>
    rw [clos_op.ConjList]
    simpa [evaluate_def, h, HD] using ht

/- HOL4: eq_direct x y = SOME z ∧ simple_exp x ∧ simple_exp y ⇒ simple_exp z -/
theorem eq_direct_simple_exp (x y z : exp) :
    clos_op.eq_direct x y = some z ∧ simple_exp x ∧ simple_exp y → simple_exp z := by
  rintro ⟨he,hx,hy⟩
  have hb (b : Prop) : simple_exp (clos_op.MakeBool b) :=
    simple_exp.cons _ _ (by simp)
  have ht (e : exp) (p : const_part) (u : exp) (hu : simple_exp u)
      (h : clos_op.dest_Op_Constant e = some p) :
      simple_exp (.Op .None (.BlockOp (.EqualConst p)) [u]) := by
    obtain ⟨tr,o,_,ho⟩ := (dest_Op_Nil_thm clos_op.dest_Constant e p).mp h
    obtain ⟨s,w,j,hp⟩ := (dest_Constant_thm o p).mp ho
    rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact simple_exp.eqStr _ _ hu
    · exact simple_exp.eqInt _ _ hu
    · exact simple_exp.eqWord _ _ hu
  have hc : ∀u, clos_op.eq_direct_const x y = some u → simple_exp u := by
    intro u h
    unfold clos_op.eq_direct_const at h
    split at h <;> simp only at h
    all_goals first
      | (cases h; exact hb _)
      | (cases h; exact simple_exp.eqInt _ _ hy)
      | (cases h; exact simple_exp.eqInt _ _ hx)
      | contradiction
  have hk : ∀u, clos_op.eq_direct_constant x y = some u → simple_exp u := by
    intro u h
    unfold clos_op.eq_direct_constant at h
    split at h <;> simp only at h
    all_goals first
      | (cases h; exact hb _)
      | (cases h; apply ht x _ y hy; assumption)
      | (cases h; apply ht y _ x hx; assumption)
      | contradiction
  have hn : ∀u, clos_op.eq_direct_nil x y = some u → simple_exp u := by
    intro u h
    unfold clos_op.eq_direct_nil at h
    split at h <;> simp only at h
    all_goals first
      | (cases h; exact hb _)
      | (cases h; exact simple_exp.tagLen _ _ _ hy)
      | (cases h; exact simple_exp.tagLen _ _ _ hx)
      | contradiction
  unfold clos_op.eq_direct at he
  cases h1 : clos_op.eq_direct_const x y with
  | some u => simp_all
  | none =>
    cases h2 : clos_op.eq_direct_constant x y with
    | some u => simp_all
    | none => simp_all

/- HOL4: ∀xs.
    EVERY (λ(x,y). simple_exp x ∧ simple_exp y) xs ⇒
    EVERY simple_exp (append (eq_pure_list xs)) -/
theorem simple_exp_eq_pure_list :
    ∀xs, EVERY (fun (x,y) => simple_exp x ∧ simple_exp y) xs → EVERY simple_exp (misc.append (clos_op.eq_pure_list xs)) := by
  have ev {α : Type} (P : α → Prop) (xs : List α) : EVERY P xs ↔ ∀ x ∈ xs, P x := by
    induction xs <;> simp_all [EVERY]
  have ap (a b : misc.app_list exp) :
      misc.append (.Append a b) = misc.append a ++ misc.append b := by
    exact (misc.append_thm (β := exp) (γ := exp) a b []).1
  have join (ls : List (misc.app_list exp))
      (h : ∀ a ∈ ls, EVERY simple_exp (misc.append a)) :
      EVERY simple_exp (misc.append (clos_op.Aux.joinTests ls)) := by
    induction ls with
    | nil => trivial
    | cons a ls ih =>
      cases ls with
      | nil => exact h a (by simp)
      | cons b bs =>
        rw [clos_op.Aux.joinTests,ap,ev]
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact (ev _ _).mp (h a (by simp)) e he
        · exact (ev _ _).mp (ih (by intro a ha; exact h a (by simp [ha]))) e he
  have parts (x : exp) (a : Nat) (xs : List exp)
      (hx : simple_exp x) (he : clos_op.dest_Op_Cons x = some (a,xs)) :
      ∀ e ∈ xs.reverse, simple_exp e := by
    obtain ⟨t,o,rfl,ho⟩ := (dest_Op_thm clos_op.dest_Cons x a xs).mp he
    have ho := (dest_Cons_thm o a).mp ho
    subst o
    cases hx with
    | cons _ _ hs => simpa using hs
  have cmp : ∀ x y, simple_exp x → simple_exp y →
      EVERY simple_exp (misc.append (clos_op.Aux.comparePair x y)) := by
    apply clos_op.Aux.comparePair.induct
    · intro x y z he hx hy
      rw [clos_op.Aux.comparePair,he]
      simpa [misc.append,misc.append_aux,EVERY] using
        eq_direct_simple_exp x y z ⟨he,hx,hy⟩
    · intro x y he h1 h2 hx hy
      rw [clos_op.Aux.comparePair,he]
      dsimp only
      rw [h1,h2]
      simpa [h1,h2,misc.append,misc.append_aux,EVERY] using
        simple_exp.equal .None hx hy
    · intro x y he a xs b ys h1 h2 hn hx hy
      rw [clos_op.Aux.comparePair,he]
      dsimp only
      rw [h1,h2]
      simp [h1,h2,hn,misc.append,misc.append_aux,EVERY]
      exact simple_exp.cons _ _ (by simp)
    · intro x y he a xs b ys h1 h2 hn ih hx hy
      rw [clos_op.Aux.comparePair,he]
      dsimp only
      rw [h1,h2]
      simp only [h1,h2,if_neg hn]
      apply join
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact ih q (parts x a xs hx h1 _ (List.of_mem_zip q.property).1)
        (parts y b ys hy h2 _ (List.of_mem_zip q.property).2)
    · intro x y he a xs h1 h2 ih hx hy
      rw [clos_op.Aux.comparePair,he]
      dsimp only
      rw [h1,h2]
      simp only [h1,h2,ap]
      rw [ev]
      intro e hm
      rcases List.mem_append.mp hm with hm | hm
      · have heq : e = Op .None (BlockOp (TagLenEq a xs.length)) [y] := by
          simpa [misc.append,misc.append_aux] using hm
        subst e
        exact simple_exp.tagLen _ _ _ hy
      · apply (ev _ _).mp (join _ ?_) e hm
        intro p hp
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih q (parts x a xs hx h1 _ (List.of_mem_zip q.property).1)
          (simple_exp.elemAt _ _ hy)
    · intro x y he p h1 h2 ih hx hy
      rw [clos_op.Aux.comparePair,he]
      dsimp only
      rw [h1,h2]
      simpa only [h1,h2] using ih hy hx
  intro xs hs
  apply join
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have hh := (ev _ _).mp hs p hp
  exact cmp _ _ hh.1 hh.2

/- HOL4: ∀xs i vs.
    evaluate (xs,env,s) = (Rval vs,s) ∧ i < LENGTH xs ∧ EVERY pure xs ⇒
    evaluate ([EL i xs],env,s) = (Rval [EL i vs],s) -/
theorem evaluate_EL {κ φ : Type} (s : state κ φ) (env : List v) :
    ∀xs i vs,
        evaluate (xs,env,s) = (semanticPrimitives.Rval vs,s) ∧ i < LENGTH xs ∧ EVERY closLang.pure xs → evaluate ([(EL i xs)],env,s) = (semanticPrimitives.Rval [(EL i vs)],s) := by
  intro xs
  induction xs with
  | nil => intro i vs h; simp [LENGTH] at h
  | cons x xs ih =>
    rintro i vs ⟨he,hi,hp⟩
    have hc := closProps.pure_correct (env := env) (s := s) hp.1
    cases xs with
    | nil =>
      have hz : i = 0 := by simpa [LENGTH] using hi
      subst i
      rw [he] at hc
      cases vs with
      | nil => simp [LENGTH] at hc
      | cons v vs =>
        have hv : vs = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hc.2)
        subst vs
        exact he
    | cons y ys =>
      rw [evaluate_def.2.1] at he
      cases hx : evaluate ([x],env,s) with
      | mk res s1 =>
        rw [hx] at hc he
        cases res with
        | Rerr err => cases he
        | Rval ws =>
          rcases hc with ⟨hs,hl⟩
          subst s1
          cases ws with
          | nil => simp [LENGTH] at hl
          | cons w ws =>
            have hw : ws = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hl)
            subst ws
            dsimp only at he
            cases hy : evaluate (y::ys,env,s) with
            | mk res s2 =>
              rw [hy] at he
              cases res with
              | Rerr err => cases he
              | Rval zs =>
                simp only [HD,semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at he
                rcases he with ⟨rfl,rfl⟩
                cases i with
                | zero => exact hx
                | succ i =>
                  exact ih i zs ⟨hy,by simpa [LENGTH] using hi,hp.2⟩

/- HOL4: simple_exp (Op tra (BlockOp (Cons n)) xs) ∧ i < LENGTH xs ⇒
  simple_exp (EL i xs) -/
theorem simpl_exp_Cons_EL (tra : backend_common.tra) (n : Nat) (xs : List exp) (i : Nat) :
    simple_exp (Op tra (BlockOp (Cons n)) xs) ∧ i < LENGTH xs → simple_exp (EL i xs) := by
  have mem (es : List exp) (k : Nat) (hk : k < es.length) : EL k es ∈ es := by
    induction es generalizing k with
    | nil => simp at hk
    | cons e es ih =>
      cases k with
      | zero => simp [EL, HD]
      | succ k =>
        have hh : k < es.length := by simp at hk; omega
        exact List.mem_cons_of_mem _ (ih k hh)
  rintro ⟨h, hi⟩
  cases h with
  | cons _ _ hs => exact hs _ (mem xs i hi)

/- HOL4: (eq_cmp x y =
     case x of
     | Number i =>
         (case y of
          | Number j => Eq_val (i = j)
          | _ => Eq_type_error)
     | Word64 v =>
         (case y of
          | Word64 w => Eq_val (v = w)
          | _ => Eq_type_error)
     | Block t1 xs =>
         (case y of
          | Block t2 ys => if (t1 = t2) /\ (LENGTH xs = LENGTH ys) then
                             eq_cmp_list xs ys
                           else Eq_val F
          | _ => Eq_type_error)
     | ByteVector cs =>
         (case y of
          | ByteVector ds => Eq_val (cs = ds)
          | _ => Eq_type_error)
     | RefPtr bi i =>
         (case y of
          | RefPtr bj j => (if bi ∧ bj then Eq_val (i = j) else Eq_type_error)
          | _ => Eq_type_error)
     | _ =>
         (case y of
          | Number _ => Eq_type_error
          | Word64 _ => Eq_type_error
          | Block _ _ => Eq_type_error
          | ByteVector _ => Eq_type_error
          | RefPtr _ _ => Eq_type_error
          | _ => Eq_val T)) ∧
  (eq_cmp_list [] [] = Eq_val T) ∧
  (eq_cmp_list (x::xs) (y::ys) =
    case eq_cmp x y of Eq_val T => eq_cmp_list xs ys | res => res) ∧
  (eq_cmp_list [] (y::ys) = Eq_val F) ∧
  (eq_cmp_list (x::xs) [] = Eq_val F) -/
theorem eq_cmp_def (x y : v) (xs ys : List v) :
    (eq_cmp x y =
         match x with
         | Number i =>
             (match y with
              | Number j => semanticPrimitives.Eq_val (i = j)
              | _ => semanticPrimitives.Eq_type_error)
         | Word64 v =>
             (match y with
              | Word64 w => semanticPrimitives.Eq_val (v = w)
              | _ => semanticPrimitives.Eq_type_error)
         | Block t1 xs =>
             (match y with
              | Block t2 ys => if (t1 = t2) ∧ (LENGTH xs = LENGTH ys) then
                                 eq_cmp_list xs ys
                               else semanticPrimitives.Eq_val False
              | _ => semanticPrimitives.Eq_type_error)
         | ByteVector cs =>
             (match y with
              | ByteVector ds => semanticPrimitives.Eq_val (cs = ds)
              | _ => semanticPrimitives.Eq_type_error)
         | RefPtr bi i =>
             (match y with
              | RefPtr bj j => (if bi ∧ bj then semanticPrimitives.Eq_val (i = j) else semanticPrimitives.Eq_type_error)
              | _ => semanticPrimitives.Eq_type_error)
         | _ =>
             (match y with
              | Number _ => semanticPrimitives.Eq_type_error
              | Word64 _ => semanticPrimitives.Eq_type_error
              | Block _ _ => semanticPrimitives.Eq_type_error
              | ByteVector _ => semanticPrimitives.Eq_type_error
              | RefPtr _ _ => semanticPrimitives.Eq_type_error
              | _ => semanticPrimitives.Eq_val True)) ∧
      (eq_cmp_list [] [] = semanticPrimitives.Eq_val True) ∧
      (eq_cmp_list (x::xs) (y::ys) =
        match eq_cmp x y with
        | .Eq_val b => if b then eq_cmp_list xs ys else semanticPrimitives.Eq_val b
        | .Eq_type_error => semanticPrimitives.Eq_type_error) ∧
      (eq_cmp_list [] (y::ys) = semanticPrimitives.Eq_val False) ∧
      (eq_cmp_list (x::xs) [] = semanticPrimitives.Eq_val False) := by
  have hi (i j : Int) : semanticPrimitives.compare_int i j = 0 ↔ i = j :=
    semanticPrimitives.compare_int_eq_zero i j
  have hv (p q : Prop) : semanticPrimitives.Eq_val p = semanticPrimitives.Eq_val q ↔ (p ↔ q) := by simp
  have bytes (cs ds : List word8) : backend_common.bytes_to_mlstring cs = backend_common.bytes_to_mlstring ds ↔ cs = ds := by
    constructor
    · intro h
      have h1 := (bytes_to_mlstring_eq cs (backend_common.bytes_to_mlstring ds)).mp h
      have h2 := (bytes_to_mlstring_eq ds (backend_common.bytes_to_mlstring ds)).mp rfl
      exact h1.trans h2.symm
    · rintro rfl; rfl
  refine ⟨?_,by simp [eq_cmp_list,do_cmp_list],?_,by simp [eq_cmp_list,do_cmp_list],by simp [eq_cmp_list,do_cmp_list]⟩
  · cases x <;> cases y <;> try rfl
    all_goals simp only [eq_cmp,do_cmp,eq_cmp_list]
    all_goals try simp only [hv,hi,Int.natCast_inj,w2n,BitVec.toNat_inj,iff_self]
    all_goals try
      rename_i cs ds
      have hh := semanticPrimitives.compare_lit_eq (ast.StrLit (backend_common.bytes_to_mlstring cs))
        (ast.StrLit (backend_common.bytes_to_mlstring ds))
      cases hc : semanticPrimitives.compare_lit (ast.StrLit (backend_common.bytes_to_mlstring cs))
        (ast.StrLit (backend_common.bytes_to_mlstring ds)) <;>
        simpa [hc,semanticPrimitives.lit_same_type,bytes] using hh
    all_goals grind (splits := 16) only [Int.natCast_inj]
  · simp only [eq_cmp_list,do_cmp_list,eq_cmp]
    cases h : do_cmp x y with
    | Cmp_type_error => rfl
    | Cmp_val n => by_cases hn : n = 0 <;> simp [hn]

/- HOL4: (∀x y. eq_cmp x y = eq_cmp y x) ∧
  (∀xs ys. eq_cmp_list xs ys = eq_cmp_list ys xs) -/
theorem eq_cmp_sym :
    (∀x y, eq_cmp x y = eq_cmp y x) ∧
      (∀xs ys, eq_cmp_list xs ys = eq_cmp_list ys xs) := by
  exact closProps.do_cmp_eq_sym

/- HOL4: do_app (BlockOp Equal) args s =
    case args of
      [x;y] =>
        (case eq_cmp x y of
           Eq_val b => Rval (Boolv b,s)
         | Eq_type_error => Rerr (Rabort Rtype_error))
    | _ => Rerr (Rabort Rtype_error) -/
theorem do_app_Equal {κ φ : Type} (s : state κ φ) (args : List v) :
    do_app (BlockOp Equal) args s =
        match args with
        | [x,y] =>
            (match eq_cmp x y with
             | semanticPrimitives.Eq_val b => semanticPrimitives.Rval (Boolv b,s)
             | semanticPrimitives.Eq_type_error => semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error))
        | _ => semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) := by
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [do_app]
  unfold eq_cmp
  cases do_cmp x y <;> rfl

/- HOL4: eq_cmp_list [x] [y] = eq_cmp x y -/
theorem eq_cmp_singleton (x y : v) :
    eq_cmp_list [x] [y] = eq_cmp x y := by
  simp only [eq_cmp_list, do_cmp_list]
  cases h : do_cmp x y with
  | Cmp_type_error => simp [eq_cmp, h]
  | Cmp_val n =>
    by_cases hn : n = 0 <;> simp [hn, eq_cmp, h, do_cmp_list]

/- HOL4: evaluate ([left_exp; right_exp],env,s) = (Rval [left_value; right_value],s) ∧
  eq_cmp left_value right_value = Eq_val equal ⇒
  evaluate ([Op tra (BlockOp Equal) [left_exp; right_exp]],env,s) =
    (Rval [Boolv equal],s) -/
theorem evaluate_Equal {κ φ : Type} (s : state κ φ) (env : List v) (left_exp right_exp : exp)
    (left_value right_value : v) (equal : Prop) (tra : backend_common.tra) :
    evaluate ([left_exp, right_exp],env,s) = (semanticPrimitives.Rval [left_value, right_value],s) ∧
      eq_cmp left_value right_value = semanticPrimitives.Eq_val equal →
      evaluate ([Op tra (BlockOp Equal) [left_exp, right_exp]],env,s) =
        (semanticPrimitives.Rval [Boolv equal],s) := by
  rintro ⟨he,hc⟩
  have hs := eq_cmp_sym.1 right_value left_value
  rw [hc] at hs
  simp [evaluate_def,he,do_app_Equal,REVERSE,hs]

/- HOL4: simple_exp left_exp ∧ simple_exp right_exp ∧
  evaluate ([left_exp; right_exp],env,s) = (Rval [left_value; right_value],s) ⇒
  evaluate ([left_exp],env,s) = (Rval [left_value],s) ∧
  evaluate ([right_exp],env,s) = (Rval [right_value],s) -/
theorem evaluate_simple_pair {κ φ : Type} (s : state κ φ) (env : List v) (left_exp right_exp : exp)
    (left_value right_value : v) :
    simple_exp left_exp ∧ simple_exp right_exp ∧
      evaluate ([left_exp, right_exp],env,s) = (semanticPrimitives.Rval [left_value, right_value],s) →
      evaluate ([left_exp],env,s) = (semanticPrimitives.Rval [left_value],s) ∧
      evaluate ([right_exp],env,s) = (semanticPrimitives.Rval [right_value],s) := by
  rintro ⟨hl,hr,he⟩
  have hp := closProps.pure_correct (env := env) (s := s) (simple_exp_pure _ hl)
  rw [evaluate_def.2.1] at he
  cases hx : evaluate ([left_exp],env,s) with
  | mk res s1 =>
    rw [hx] at hp he
    cases res with
    | Rerr err => cases he
    | Rval vs =>
      rcases hp with ⟨rfl,hlen⟩
      cases vs with
      | nil => simp [LENGTH] at hlen
      | cons v vs =>
        have hv : vs = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hlen)
        subst vs
        dsimp only at he
        cases hy : evaluate ([right_exp],env,s1) with
        | mk res s2 =>
          rw [hy] at he
          cases res with
          | Rerr err => cases he
          | Rval ws =>
            simp only [HD,semanticPrimitives.result.Rval.injEq,Prod.mk.injEq,List.cons.injEq] at he
            rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
            exact ⟨rfl,rfl⟩

/- HOL4: simple_exp left_exp ∧ simple_exp right_exp ∧
  evaluate ([left_exp; right_exp],env,s) = (Rval [left_value; right_value],s) ⇒
  evaluate ([right_exp; left_exp],env,s) = (Rval [right_value; left_value],s) -/
theorem evaluate_simple_pair_swap {κ φ : Type} (s : state κ φ) (env : List v) (left_exp right_exp : exp)
    (left_value right_value : v) :
    simple_exp left_exp ∧ simple_exp right_exp ∧
      evaluate ([left_exp, right_exp],env,s) = (semanticPrimitives.Rval [left_value, right_value],s) →
      evaluate ([right_exp, left_exp],env,s) = (semanticPrimitives.Rval [right_value, left_value],s) := by
  intro h
  obtain ⟨hl,hr⟩ := evaluate_simple_pair s env left_exp right_exp left_value right_value h
  simp [evaluate_def.2.1,hr,hl,HD]

end clos_opProof

namespace Aux.M10PartF
open HOL closLang closSem clos_opProof

theorem el_get {α : Type} [Nonempty α] (i : Nat) (xs : List α) (h : i < xs.length) : EL i xs = xs[i] := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => simp at h
    | cons x xs => rfl
  | succ i ih => cases xs with
    | nil => simp at h
    | cons x xs => simpa [EL,TL] using ih xs (by simpa using h)

theorem ev_iff {α : Type} (P : α → Prop) (xs : List α) : EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

/-- Each comparison program of the list tests equality of the corresponding values. -/
inductive Cmps {κ φ : Type} (s : state κ φ) (env : List v) :
    List (misc.app_list exp) → List v → List v → Prop where
  | nil : Cmps s env [] [] []
  | cons {p ps u us w ws} :
      (∀ b, eq_cmp u w = semanticPrimitives.Eq_val b →
        evaluate ([clos_op.ConjList (misc.append p)],env,s) = (semanticPrimitives.Rval [Boolv b],s)) →
      EVERY closLang.pure (misc.append p) →
      Cmps s env ps us ws → Cmps s env (p::ps) (u::us) (w::ws)

theorem cmps_join {κ φ : Type} {s : state κ φ} {env : List v} {ps us ws}
    (h : Cmps s env ps us ws) : ∀ b, eq_cmp_list us ws = semanticPrimitives.Eq_val b →
      evaluate ([clos_op.ConjList (misc.append (clos_op.Aux.joinTests ps))],env,s) =
        (semanticPrimitives.Rval [Boolv b],s) := by
  induction h with
  | nil =>
    intro b hb
    rw [(eq_cmp_def closSem.Unit closSem.Unit [] []).2.1] at hb
    injection hb with hb
    subst hb
    simp [clos_op.Aux.joinTests,misc.append,misc.append_aux,clos_op.ConjList,evaluate_MakeBool]
  | @cons p ps u us w ws hp hpure hr ih =>
    intro b hb
    cases hr with
    | nil =>
      rw [eq_cmp_singleton] at hb
      exact hp b hb
    | @cons p' ps' u' us' w' ws' hp' hpure' hr' =>
      rw [(eq_cmp_def u w (u'::us') (w'::ws')).2.2.1] at hb
      rw [clos_op.Aux.joinTests,(misc.append_thm (β := exp) (γ := exp) _ _ []).1]
      cases hc : eq_cmp u w with
      | Eq_type_error => rw [hc] at hb; cases hb
      | Eq_val c =>
        rw [hc] at hb
        dsimp only at hb
        have h1 := hp c hc
        by_cases ht : c
        · rw [if_pos ht] at hb
          rw [eq_true ht] at h1
          rw [evaluate_ConjList_append_T _ _ _ _ ⟨h1,hpure⟩]
          exact ih b hb
        · rw [if_neg ht] at hb
          injection hb with hb
          subst hb
          rw [eq_false ht] at h1 ⊢
          exact evaluate_ConjList_append_F _ _ _ _ ⟨h1,hpure⟩

/-- `x` evaluates to `u` in this environment and state, without effects. -/
def Ev {κ φ : Type} (s : state κ φ) (env : List v) (x : exp) (u : v) : Prop :=
  evaluate ([x],env,s) = (semanticPrimitives.Rval [u],s)

theorem ev_list {κ φ : Type} {s : state κ φ} {env : List v} {xs : List exp} {vs : List v}
    (hp : EVERY closLang.pure xs) (h : evaluate (xs,env,s) = (semanticPrimitives.Rval vs,s)) :
    LIST_REL (Ev s env) xs vs := by
  induction xs generalizing vs with
  | nil => rw [evaluate_def.1] at h; cases h; trivial
  | cons x xs ih =>
    rw [closProps.evaluate_CONS] at h
    have hx := closProps.pure_correct (env := env) (s := s) hp.1
    rcases e : evaluate ([x],env,s) with ⟨r,s'⟩
    rw [e] at h hx
    cases r with
    | Rerr e => cases h
    | Rval w =>
      obtain ⟨w,rfl⟩ := closProps.evaluate_SING e
      obtain ⟨rfl,_⟩ := hx
      dsimp only at h
      rcases e' : evaluate (xs,env,s') with ⟨r,s''⟩
      rw [e'] at h
      cases r with
      | Rerr e => cases h
      | Rval ws => cases h; exact ⟨e,ih hp.2 e'⟩

theorem ev_pair {κ φ : Type} {s : state κ φ} {env : List v} {x y : exp} {u w : v}
    (hx : Ev s env x u) (hy : Ev s env y w) :
    evaluate ([x,y],env,s) = (semanticPrimitives.Rval [u,w],s) := by
  rw [evaluate_def.2.1,hx]; dsimp only; rw [hy]; rfl

/-- Comparing `x` and `y` with `comparePair` is correct in the state `s`. -/
def CmpOk {κ φ : Type} (s : state κ φ) (env : List v) (x y : exp) : Prop :=
  ∀ u w b, Ev s env x u → Ev s env y w → eq_cmp u w = semanticPrimitives.Eq_val b →
    evaluate ([clos_op.ConjList (misc.append (clos_op.Aux.comparePair x y))],env,s) =
      (semanticPrimitives.Rval [Boolv b],s)

theorem cmps_zip {κ φ : Type} {s : state κ φ} {env : List v} {xs ys : List exp} {us ws : List v}
    (hx : LIST_REL (Ev s env) xs us) (hy : LIST_REL (Ev s env) ys ws) (hl : xs.length = ys.length)
    (h : ∀ p ∈ xs.zip ys, CmpOk s env p.1 p.2 ∧ EVERY closLang.pure (misc.append (clos_op.Aux.comparePair p.1 p.2))) :
    Cmps s env ((xs.zip ys).map fun p => clos_op.Aux.comparePair p.1 p.2) us ws := by
  induction xs generalizing ys us ws with
  | nil =>
    cases ys with
    | cons y ys => simp at hl
    | nil =>
      cases us <;> cases ws <;> simp_all [LIST_REL]
      exact Cmps.nil
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      cases us with
      | nil => exact hx.elim
      | cons u us =>
        cases ws with
        | nil => exact hy.elim
        | cons w ws =>
          have h0 := h (x,y) (by simp)
          exact Cmps.cons (fun b hb => h0.1 u w b hx.1 hy.1 hb) h0.2
            (ih hx.2 hy.2 (by simpa using hl) (fun p hp => h p (by simp [hp])))

theorem ev_elemAt {κ φ : Type} {s : state κ φ} {env : List v} {y : exp} {t : Nat} {full : List v}
    (hy : Ev s env y (Block t full)) : ∀ (ws : List v) (k : Nat), (∀ j, j < ws.length → k + j < full.length ∧ EL (k+j) full = EL j ws) →
      LIST_REL (Ev s env) ((List.range' k ws.length).map fun i => Op .None (.BlockOp (.ElemAt i)) [y]) ws := by
  intro ws
  induction ws with
  | nil => intro k h; trivial
  | cons w ws ih =>
    intro k h
    rw [List.length_cons,List.range'_succ]
    refine ⟨?_,ih (k+1) ?_⟩
    · have h0 := h 0 (by simp)
      have hy' : evaluate ([y],env,s) = _ := hy
      simp only [Nat.add_zero] at h0
      simp [Ev,evaluate_def.2.2.2.2.2.2.2.1,hy',do_app,REVERSE,LENGTH,h0.1,h0.2,EL,HD]
    · intro j hj
      have h0 := h (j+1) (by simpa using hj)
      rw [show k + 1 + j = k + (j+1) by omega]
      exact ⟨h0.1,h0.2⟩

theorem simple_every_pure {xs : List exp} (h : ∀ x ∈ xs, simple_exp x) : EVERY closLang.pure xs :=
  simple_exp_pure_every xs ((ev_iff _ _).mpr h)

theorem compare_pure {x y : exp} (hx : simple_exp x) (hy : simple_exp y) :
    EVERY closLang.pure (misc.append (clos_op.Aux.comparePair x y)) := by
  have h := simple_exp_eq_pure_list [(x,y)] ⟨⟨hx,hy⟩,trivial⟩
  exact simple_exp_pure_every _ h

theorem cons_ev {κ φ : Type} {s : state κ φ} {env : List v} {x : exp} {a : Nat} {xs : List exp} {u : v}
    (hc : clos_op.dest_Op_Cons x = some (a,xs)) (hx : simple_exp x) (he : Ev s env x u) :
    (∀ e ∈ xs, simple_exp e) ∧ ∃ us, u = Block a us ∧ LIST_REL (Ev s env) xs.reverse us := by
  obtain ⟨t,o,rfl,ho⟩ := (dest_Op_thm clos_op.dest_Cons x a xs).mp hc
  have ho := (dest_Cons_thm o a).mp ho
  subst ho
  have hs : ∀ e ∈ xs, simple_exp e := by
    cases hx with
    | cons _ _ hs => exact hs
  refine ⟨hs,?_⟩
  have hp := simple_every_pure hs
  unfold Ev at he
  rw [evaluate_def.2.2.2.2.2.2.2.1] at he
  rcases e : evaluate (xs,env,s) with ⟨r,s'⟩
  rw [e] at he
  cases r with
  | Rerr e => cases he
  | Rval vs =>
    simp [do_app] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨_,rfl,_root_.Aux.M10PartD.list_rel_reverse (ev_list hp e)⟩

theorem attach_map {α β : Type} (l : List α) (f : α → β) : (l.attach.map fun p => f p.val) = l.map f := by
  simp

theorem compare_ok {κ φ : Type} (s : state κ φ) (env : List v) :
    ∀ x y, simple_exp x → simple_exp y → CmpOk s env x y := by
  have single (e : exp) : clos_op.ConjList (misc.append (.List [e])) = e := by
    simp [misc.append,misc.append_aux,clos_op.ConjList]
  apply clos_op.Aux.comparePair.induct
  · intro x y z he hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [single]
    refine eq_direct_thm x y env s _ _ .None z ⟨evaluate_Equal s env x y u w b .None ⟨ev_pair hu hw,hb⟩,?_,he⟩
    simp
  · intro x y he h1 h2 hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [h1,h2]
    dsimp only
    rw [single]
    exact evaluate_Equal s env x y u w b .None ⟨ev_pair hu hw,hb⟩
  · intro x y he a xs c ys h1 h2 hn hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [h1,h2]
    simp only [if_pos hn]
    rw [single]
    obtain ⟨_,us,rfl,hus⟩ := cons_ev h1 hx hu
    obtain ⟨_,ws,rfl,hws⟩ := cons_ev h2 hy hw
    rw [(eq_cmp_def _ _ [] []).1] at hb
    have l1 := _root_.Aux.M10PartD.list_rel_length hus
    have l2 := _root_.Aux.M10PartD.list_rel_length hws
    simp only [List.length_reverse] at l1 l2
    have hn' : ¬ (a = c ∧ LENGTH us = LENGTH ws) := by
      simp only [LENGTH,← l1,← l2]; rcases hn with h | h
      · exact fun q => h q.1
      · exact fun q => h q.2
    dsimp only at hb
    rw [if_neg hn'] at hb
    injection hb with hb
    subst hb
    exact evaluate_MakeBool _ _ _
  · intro x y he a xs c ys h1 h2 hn ih hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [h1,h2]
    simp only [if_neg hn]
    obtain ⟨sx,us,rfl,hus⟩ := cons_ev h1 hx hu
    obtain ⟨sy,ws,rfl,hws⟩ := cons_ev h2 hy hw
    rw [(eq_cmp_def _ _ [] []).1] at hb
    have l1 := _root_.Aux.M10PartD.list_rel_length hus
    have l2 := _root_.Aux.M10PartD.list_rel_length hws
    simp only [List.length_reverse] at l1 l2
    have hn2 : a = c ∧ xs.length = ys.length := by
      by_cases h : a = c <;> by_cases h' : xs.length = ys.length <;> simp_all
    have hn' : (a = c ∧ LENGTH us = LENGTH ws) := by
      simp only [LENGTH,← l1,← l2]; exact hn2
    dsimp only at hb
    rw [if_pos hn'] at hb
    rw [attach_map (xs.reverse.zip ys.reverse) (fun p => clos_op.Aux.comparePair p.1 p.2)]
    refine cmps_join (cmps_zip hus hws (by simpa using hn2.2) ?_) b hb
    intro p hp
    have m1 : simple_exp p.1 := sx _ (by simpa using (List.of_mem_zip hp).1)
    have m2 : simple_exp p.2 := sy _ (by simpa using (List.of_mem_zip hp).2)
    exact ⟨ih ⟨p,hp⟩ m1 m2,compare_pure m1 m2⟩
  · intro x y he a xs h1 h2 ih hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [h1,h2]
    dsimp only
    obtain ⟨sx,us,rfl,hus⟩ := cons_ev h1 hx hu
    rw [(eq_cmp_def _ _ [] []).1] at hb
    have l1 := _root_.Aux.M10PartD.list_rel_length hus
    simp only [List.length_reverse] at l1
    cases w <;> simp only [reduceCtorEq] at hb
    rename_i t ws
    have hw' : evaluate ([y],env,s) = _ := hw
    have ht : evaluate ([Op .None (BlockOp (TagLenEq a xs.length)) [y]],env,s) =
        (semanticPrimitives.Rval [Boolv (t = a ∧ ws.length = xs.length)],s) := by
      simp [evaluate_def.2.2.2.2.2.2.2.1,hw',do_app,REVERSE,LENGTH]
    rw [(misc.append_thm (β := exp) (γ := exp) _ _ []).1]
    have hsl : misc.append (.List [Op .None (BlockOp (TagLenEq a xs.length)) [y]]) =
      [Op .None (BlockOp (TagLenEq a xs.length)) [y]] := by simp [misc.append,misc.append_aux]
    rw [hsl,List.singleton_append]
    by_cases hq : t = a ∧ ws.length = xs.length
    · rw [eq_true hq] at ht
      refine evaluate_ConjList_T _ _ _ _ _ ⟨ht,?_⟩
      rw [if_pos ⟨hq.1.symm,by simp only [LENGTH]; omega⟩] at hb
      rw [attach_map (xs.reverse.zip (List.range xs.length)) (fun p => clos_op.Aux.comparePair p.1 (Op .None (.BlockOp (.ElemAt p.2)) [y]))]
      have hz : ((xs.reverse.zip (List.range xs.length)).map (fun p => clos_op.Aux.comparePair p.1 (Op .None (.BlockOp (.ElemAt p.2)) [y])))
          = (xs.reverse.zip ((List.range' 0 ws.length).map fun i => Op .None (.BlockOp (.ElemAt i)) [y])).map (fun p => clos_op.Aux.comparePair p.1 p.2) := by
        rw [List.zip_map_right,List.map_map,hq.2,List.range_eq_range']
        rfl
      rw [hz]
      refine cmps_join (cmps_zip hus (ev_elemAt hw ws 0 ?_) (by simp [hq.2]) ?_) b hb
      · intro j hj; simpa using hj
      · intro p hp
        have m1 : simple_exp p.1 := sx _ (by simpa using (List.of_mem_zip hp).1)
        rw [List.zip_map_right] at hp
        obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hp
        rw [hq.2,← List.range_eq_range'] at hq'
        exact ⟨ih ⟨q,hq'⟩ m1 (simple_exp.elemAt _ _ hy),compare_pure m1 (simple_exp.elemAt _ _ hy)⟩
    · rw [eq_false hq] at ht
      rw [if_neg (fun h => hq ⟨h.1.symm,by have := h.2; simp only [LENGTH] at this; omega⟩)] at hb
      injection hb with hb
      subst hb
      exact evaluate_ConjList_F _ _ _ _ ht
  · intro x y he p h1 h2 ih hx hy u w b hu hw hb
    rw [clos_op.Aux.comparePair,he]
    dsimp only
    rw [h1,h2]
    dsimp only
    refine ih hy hx w u b hw hu ?_
    rw [eq_cmp_sym.1,hb]

theorem pure_ok {κ φ : Type} (r : state κ φ) (env1 : List v) (x1 y1 : exp) (h1 h2 : v) (b : Prop) :
    evaluate ([x1, y1],env1,r) = (semanticPrimitives.Rval [h1, h2],r) ∧ simple_exp x1 ∧ simple_exp y1 ∧
      eq_cmp h1 h2 = semanticPrimitives.Eq_val b →
      evaluate ([clos_op.eq_pure x1 y1],env1,r) = (semanticPrimitives.Rval [Boolv b],r) := by
  rintro ⟨he,hx,hy,hb⟩
  obtain ⟨e1,e2⟩ := evaluate_simple_pair r env1 x1 y1 h1 h2 ⟨hx,hy,he⟩
  exact compare_ok r env1 x1 y1 hx hy h1 h2 b e1 e2 hb

theorem eval_op {κ φ : Type} {t : backend_common.tra} {o : op} {xs : List exp} {env : List v} {s s1 : state κ φ}
    {vs : List v} (h : evaluate (xs,env,s) = (semanticPrimitives.Rval vs,s1)) (h1 : o ≠ .Install)
    (h2 : o ≠ .ThunkOp .ForceThunk) :
    evaluate ([Op t o xs],env,s) = match do_app o vs.reverse s1 with
      | .Rval (x,s) => (semanticPrimitives.Rval [x],s)
      | .Rerr e => (semanticPrimitives.Rerr e,s1) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,h]
  dsimp only
  rw [if_neg h1,if_neg h2]
  rcases do_app o vs.reverse s1 with ⟨x,s⟩|e <;> rfl

theorem cons_op_ok {κ φ : Type} {t : backend_common.tra} {op : op} {x z : exp} {a : Nat} {xs : List exp}
    {env : List v} {s s1 : state κ φ} {res : semanticPrimitives.result (List v) v}
    (hx : clos_op.dest_Op_Cons x = some (a,xs)) (hz : clos_op.cons_op op a xs = some z)
    (he : evaluate ([Op t op [x]],env,s) = (res,s1)) :
    evaluate ([z],env,s) = (res,s1) := by
  obtain ⟨t',o,rfl,ho⟩ := (dest_Op_thm clos_op.dest_Cons x a xs).mp hx
  have ho := (dest_Cons_thm o a).mp ho
  subst ho
  rcases e : evaluate (xs,env,s) with ⟨r,s'⟩
  cases r with
  | Rerr err =>
    have e' : evaluate ([Op t' (BlockOp (Cons a)) xs],env,s) = (semanticPrimitives.Rerr err,s') := by
      rw [evaluate_def.2.2.2.2.2.2.2.1,e]
    rw [evaluate_def.2.2.2.2.2.2.2.1,e'] at he
    dsimp only at he
    rw [← he]
    unfold clos_op.cons_op at hz
    split at hz
    · split at hz
      · cases hz; rw [evaluate_def.2.2.2.2.1,e]
      · cases hz
    · cases hz; rw [evaluate_def.2.2.2.2.1,e]
    · cases hz; rw [evaluate_def.2.2.2.2.1,e]
    · cases hz; rw [evaluate_def.2.2.2.2.1,e]
    · cases hz
  | Rval vs =>
    have hl : xs.length = vs.length := closProps.evaluate_IMP_LENGTH e
    have e' : evaluate ([Op t' (BlockOp (Cons a)) xs],env,s) = (semanticPrimitives.Rval [Block a vs.reverse],s') := by
      rw [eval_op e (by simp) (by simp)]; simp [do_app]
    unfold clos_op.cons_op at hz
    split at hz
    · split at hz
      · rename_i n hn
        cases hz
        rw [eval_op e' (by simp) (by simp)] at he
        have h1 : n < vs.length := by omega
        have h2 : n < vs.reverse.length := by simpa using h1
        simp only [do_app,List.reverse_cons,List.reverse_nil,List.nil_append,LENGTH,if_pos h2] at he
        rw [evaluate_def.2.2.2.2.1,e]
        dsimp only
        have h3 : xs.length - (n+1) < (vs ++ env).length := by simp; omega
        rw [evaluate_def.2.2.1,if_pos h3,← he,el_get _ _ h2,el_get _ _ h3,List.getElem_reverse,
          List.getElem_append_left (as := vs) (bs := env) (h := (by omega : xs.length - (n+1) < vs.length))]
        have h4 : xs.length - (n+1) = vs.length - 1 - n := by omega
        simp only [h4]
      · cases hz
    all_goals first | (cases hz; done) | skip
    all_goals
      cases hz
      rw [eval_op e' (by simp) (by simp)] at he
      simp only [do_app,List.reverse_cons,List.reverse_nil,List.nil_append,LENGTH,List.length_reverse] at he
      rw [evaluate_def.2.2.2.2.1,e]
      dsimp only
      rw [evaluate_MakeBool,← he]
      congr 4
      simp only [hl,eq_comm]

theorem int_op_ok {κ φ : Type} {t : backend_common.tra} {op : op} {x y z : exp} {i j : Int}
    {env : List v} {s s1 : state κ φ} {res : semanticPrimitives.result (List v) v}
    (hx : clos_op.dest_Op_Consts x y = some (i,j)) (hz : clos_op.int_op op i j = some z)
    (he : evaluate ([Op t op [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    evaluate ([z],env,s) = (res,s1) := by
  unfold clos_op.dest_Op_Consts at hx
  cases h1 : clos_op.dest_Op_Const x with
  | none => rw [h1] at hx; cases hx
  | some i' =>
    cases h2 : clos_op.dest_Op_Const y with
    | none => rw [h1,h2] at hx; cases hx
    | some j' =>
      rw [h1,h2] at hx
      cases hx
      have e := ev_pair (s := s) (env := env) (isConst_const h1 κ φ env s) (isConst_const h2 κ φ env s)
      have hi (i : Int) : evaluate ([clos_op.MakeInt i],env,s) = (semanticPrimitives.Rval [Number i],s) := by
        simp [clos_op.MakeInt,evaluate_def,do_app,do_int_app]
      unfold clos_op.int_op at hz
      split at hz <;> first | (cases hz; done) | skip
      all_goals
        cases hz
        rw [eval_op e (by simp) (by simp)] at he
        simp only [do_app,do_int_app,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at he
        first | rw [hi] | rw [evaluate_MakeBool]
      all_goals try exact he
      · by_cases h0 : i = 0
        · rw [if_pos h0] at he; exact absurd (Prod.mk.inj he).1.symm hr
        · rw [if_neg h0] at he ⊢; exact he
      · by_cases h0 : i = 0
        · rw [if_pos h0] at he; exact absurd (Prod.mk.inj he).1.symm hr
        · rw [if_neg h0] at he ⊢; exact he
      · simp only [do_cmp,semanticPrimitives.compare_int_eq_zero] at he
        exact he

theorem equal_inv {κ φ : Type} {t : backend_common.tra} {x y : exp}
    {env : List v} {s s1 : state κ φ} {res : semanticPrimitives.result (List v) v}
    (he : evaluate ([Op t (BlockOp .Equal) [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    (∃ e, evaluate ([x,y],env,s) = (semanticPrimitives.Rerr e,s1) ∧ res = semanticPrimitives.Rerr e) ∨
    ∃ u w b, evaluate ([x,y],env,s) = (semanticPrimitives.Rval [u,w],s1) ∧ eq_cmp u w = semanticPrimitives.Eq_val b ∧
      res = semanticPrimitives.Rval [Boolv b] := by
  rcases e : evaluate ([x,y],env,s) with ⟨r,s'⟩
  cases r with
  | Rerr err =>
    rw [evaluate_def.2.2.2.2.2.2.2.1,e] at he
    cases he
    exact Or.inl ⟨_,rfl,rfl⟩
  | Rval vs =>
    right
    have hl := closProps.evaluate_IMP_LENGTH e
    rcases vs with _ | ⟨u,_ | ⟨w,_ | ⟨z,zs⟩⟩⟩ <;> simp [LENGTH] at hl
    rw [eval_op e (by simp) (by simp)] at he
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,do_app_Equal] at he
    rw [eq_cmp_sym.1] at he
    cases hc : eq_cmp u w with
    | Eq_type_error => rw [hc] at he; exact absurd (Prod.mk.inj he).1.symm hr
    | Eq_val b => rw [hc] at he; cases he; exact ⟨u,w,b,rfl,hc,rfl⟩

theorem eq_any_ok {κ φ : Type} {t : backend_common.tra} {x y z : exp}
    {env : List v} {s s1 : state κ φ} {res : semanticPrimitives.result (List v) v}
    (hz : clos_op.eq_any x y = some z)
    (he : evaluate ([Op t (BlockOp .Equal) [x,y]],env,s) = (res,s1)) (hr : res ≠ TErr) :
    evaluate ([z],env,s) = (res,s1) := by
  unfold clos_op.eq_any at hz
  split at hz
  · rename_i a b tl n bs hl
    cases hz
    have hlen := lift_exps_length _ _ _ _ _ _ hl
    have htl : tl = [] := by cases tl <;> simp_all [LENGTH]
    subst htl
    obtain ⟨sa,sb,_⟩ := lift_exps_simple_exp _ _ _ _ _ _ hl
    rw [evaluate_def.2.2.2.2.1]
    rcases equal_inv he hr with ⟨e,h1,rfl⟩ | ⟨u,w,q,h1,h2,rfl⟩
    · obtain ⟨r,hb,herr,hval⟩ := lift_exps_thm [x,y] 0 [] env s _ n [] bs s s1 _
        ⟨evaluate_def.1 _ _,h1,rfl,hl⟩
      rw [hb]
      cases r with
      | Rerr err => rw [herr err rfl]
      | Rval vals => obtain ⟨vs,h,_⟩ := hval env s vals rfl; cases h
    · obtain ⟨r,hb,herr,hval⟩ := lift_exps_thm [x,y] 0 [] env s _ n [] bs s s1 _
        ⟨evaluate_def.1 _ _,h1,rfl,hl⟩
      rw [hb]
      cases r with
      | Rerr err => cases herr err rfl
      | Rval vals =>
        obtain ⟨vs,h,h'⟩ := hval env s1 vals rfl
        cases h
        exact pure_ok _ _ _ _ _ _ _ ⟨h',sa,sb,h2⟩
  · cases hz

theorem smart_ok {κ φ : Type} (s s1 : state κ φ) (t : backend_common.tra) (op : op) (xs : List exp) (env : List v) (res : semanticPrimitives.result (List v) v) :
    evaluate ([Op t op xs],env,s) = (res,s1) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
      evaluate ([clos_op.SmartOp t op xs],env,s) = (res,s1) := by
  rintro ⟨he,hr⟩
  unfold clos_op.SmartOp
  cases hz : clos_op.SmartOp' t op xs with
  | none => exact he
  | some z =>
    change evaluate ([z],env,s) = _
    unfold clos_op.SmartOp' at hz
    split at hz
    · rename_i x
      cases hx : clos_op.dest_Op_Cons x with
      | none => rw [hx] at hz; cases hz
      | some p => rw [hx] at hz; exact cons_op_ok hx hz he
    · rename_i x y
      split at hz
      · rename_i i j hx
        exact int_op_ok hx hz he hr
      · split at hz
        · rename_i ho
          subst ho
          unfold clos_op.eq_op at hz
          split at hz
          · cases hz
          · cases hd : clos_op.eq_direct x y with
            | some u =>
              rw [hd] at hz
              cases hz
              exact eq_direct_thm x y env s res s1 t _ ⟨he,hr,hd⟩
            | none =>
              rw [hd] at hz
              exact eq_any_ok hz he hr
        · cases hz
    · cases hz

end Aux.M10PartF

namespace clos_opProof
open HOL closLang closSem

/- HOL4: evaluate ([x1; y1],env1,r) = (Rval [h1; h2],r) ∧ simple_exp x1 ∧ simple_exp y1 ∧
  eq_cmp h1 h2 = Eq_val b ⇒
  evaluate ([eq_pure x1 y1],env1,r) = (Rval [Boolv b],r) -/
theorem eq_pure_thm {κ φ : Type} (r : state κ φ) (env1 : List v) (x1 y1 : exp) (h1 h2 : v) (b : Prop) :
    evaluate ([x1, y1],env1,r) = (semanticPrimitives.Rval [h1, h2],r) ∧ simple_exp x1 ∧ simple_exp y1 ∧
      eq_cmp h1 h2 = semanticPrimitives.Eq_val b →
      evaluate ([clos_op.eq_pure x1 y1],env1,r) = (semanticPrimitives.Rval [Boolv b],r) := by
  exact _root_.Aux.M10PartF.pure_ok r env1 x1 y1 h1 h2 b

/- HOL4: evaluate ([Op t op xs], env, s) = (res,s1) ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
  evaluate ([SmartOp t op xs], env, s) = (res,s1) -/
theorem SmartOp_thm {κ φ : Type} (s s1 : state κ φ) (t : backend_common.tra) (op : op) (xs : List exp) (env : List v) (res : semanticPrimitives.result (List v) v) :
    evaluate ([Op t op xs],env,s) = (res,s1) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
      evaluate ([clos_op.SmartOp t op xs],env,s) = (res,s1) := by
  exact _root_.Aux.M10PartF.smart_ok s s1 t op xs env res

/- HOL4: red_rel [] ys ⇔ ys = [] -/
theorem red_rel_nil (ys : List exp) :
    red_rel [] ys ↔ ys = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact red_rel.nil

/- HOL4: ∀xs. red_rel xs [] ⇒ red_rel [ConjList xs] [] -/
theorem red_rel_ConjList :
    ∀xs, red_rel xs [] → red_rel [clos_op.ConjList xs] [] := by
  have hb (b : Prop) : red_rel [clos_op.MakeBool b] [] := by
    exact red_rel.red_rel_Op .None _ (.Const 0) 0 (if b then backend_common.true_tag else backend_common.false_tag)
      0 0 0 (mlstring.implode []) 0 red_rel.nil (by simp [clos_op.MakeBool,backend_common.true_tag,backend_common.false_tag])
  have inv (x y : exp) (xs es : List exp) (h : red_rel (x::y::xs) es) :
      ∃ a b, red_rel [x] a ∧ red_rel (y::xs) b ∧ es = a ++ b := by
    cases h with
    | red_rel_multi h1 h2 => exact ⟨_,_,h1,h2,rfl⟩
  intro xs
  induction xs with
  | nil => intro _; exact hb True
  | cons x xs ih =>
    intro hr
    cases xs with
    | nil => exact hr
    | cons y ys =>
      obtain ⟨a,b,h1,h2,he⟩ := inv x y ys [] hr
      have hh := List.append_eq_nil_iff.mp he.symm
      rcases hh with ⟨rfl,rfl⟩
      simpa [clos_op.ConjList] using red_rel.branch .None h1 (ih h2) (hb False)

/- HOL4: ∀xs. EVERY (λh. red_rel [h] []) xs ⇒ red_rel xs [] -/
theorem red_rel_EVERY :
    ∀xs, EVERY (fun h => red_rel [h] []) xs → red_rel xs [] := by
  intro xs
  induction xs with
  | nil => intro _; exact red_rel.nil
  | cons x xs ih =>
    simp only [EVERY]
    rintro ⟨hx, hs⟩
    cases xs with
    | nil => exact hx
    | cons y xs => simpa using red_rel.red_rel_multi hx (ih hs)

/- HOL4: ∀xs. EVERY simple_exp xs ⇒ red_rel xs [] -/
theorem simple_exp_red_rel :
    ∀xs, EVERY simple_exp xs → red_rel xs [] := by
  have ev {P : exp → Prop} (es : List exp) : EVERY P es ↔ ∀ x ∈ es, P x := by
    induction es <;> simp_all [EVERY]
  have one (x : exp) (h : simple_exp x) : red_rel [x] [] := by
    induction h with
    | var t n => exact red_rel.var t n
    | branch t _ _ _ ih1 ih2 ih3 => exact red_rel.branch t ih1 ih2 ih3
    | int t i =>
      exact red_rel.red_rel_Op t _ (.Const i) 0 0 0 0 0 (mlstring.implode []) 0 red_rel.nil (by simp)
    | cint t i =>
      exact red_rel.red_rel_Op t _ (.Const 0) i 0 0 0 0 (mlstring.implode []) 0 red_rel.nil (by simp)
    | str t s =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 s 0 red_rel.nil (by simp)
    | word t w =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 (mlstring.implode []) w red_rel.nil (by simp)
    | cons t tag hs ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 tag 0 0 0 (mlstring.implode []) 0
        (red_rel_EVERY _ ((ev _).mpr ih)) (by simp)
    | eqInt t i _ ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) i 0 0 0 0 (mlstring.implode []) 0 ih (by simp)
    | eqStr t s _ ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 s 0 ih (by simp)
    | eqWord t w _ ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 (mlstring.implode []) w ih (by simp)
    | elemAt t n _ ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 n 0 0 (mlstring.implode []) 0 ih (by simp)
    | equal t _ _ ih1 ih2 =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 (mlstring.implode []) 0
        (by simpa using red_rel.red_rel_multi ih1 ih2) (by simp)
    | tagLen t tag n _ ih =>
      exact red_rel.red_rel_Op t _ (.Const 0) 0 0 tag n 0 (mlstring.implode []) 0 ih (by simp)
  intro xs h
  apply red_rel_EVERY
  rw [ev] at h ⊢
  exact fun x hx => one x (h x hx)

/- HOL4: simple_exp x ∧ simple_exp y ⇒ red_rel [eq_pure x y] [] -/
theorem red_rel_eq_pure (x y : exp) :
    simple_exp x ∧ simple_exp y → red_rel [clos_op.eq_pure x y] [] := by
  intro h
  exact red_rel_ConjList _ (simple_exp_red_rel _ (simple_exp_eq_pure_list [(x,y)] ⟨h,trivial⟩))

/- HOL4: red_rel [x] ys ∧ red_rel xs zs ⇒ red_rel (x::xs) (ys ++ zs) -/
theorem IMP_red_rel_cons_0 (x : exp) (xs ys zs : List exp) :
    red_rel [x] ys ∧ red_rel xs zs → red_rel (x::xs) (ys ++ zs) := by
  rintro ⟨hx, hs⟩
  cases xs with
  | nil =>
    have hz := (red_rel_nil zs).mp hs
    simpa [hz] using hx
  | cons y xs => exact red_rel.red_rel_multi hx hs

/- HOL4: red_rel (h::xs) ys ⇔
  ∃ys1 ys2. red_rel [h] ys1 ∧ red_rel xs ys2 ∧ ys = ys1 ++ ys2 -/
theorem red_rel_exists_append (h : exp) (xs ys : List exp) :
    red_rel (h::xs) ys ↔ ∃ys1 ys2, red_rel [h] ys1 ∧ red_rel xs ys2 ∧ ys = ys1 ++ ys2 := by
  constructor
  · intro hr
    cases xs with
    | nil => exact ⟨ys, [], hr, red_rel.nil, by simp⟩
    | cons x xs =>
      cases hr with
      | red_rel_multi h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
  · rintro ⟨a, b, h1, h2, rfl⟩
    exact IMP_red_rel_cons_0 _ _ _ _ ⟨h1, h2⟩

/- HOL4: ∀xs ys xs1 ys1.
    red_rel xs ys ∧ red_rel xs1 ys1 ⇒ red_rel (xs ++ xs1) (ys ++ ys1) -/
theorem IMP_red_rel_append :
    ∀xs ys xs1 ys1, red_rel xs ys ∧ red_rel xs1 ys1 → red_rel (xs ++ xs1) (ys ++ ys1) := by
  intro xs
  induction xs with
  | nil =>
    rintro ys xs1 ys1 ⟨h, h1⟩
    have := (red_rel_nil ys).mp h
    simpa [this] using h1
  | cons x xs ih =>
    rintro ys xs1 ys1 ⟨h, h1⟩
    rcases (red_rel_exists_append x xs ys).mp h with ⟨a, b, ha, hb, rfl⟩
    simpa [List.append_assoc] using IMP_red_rel_cons_0 x (xs ++ xs1) a (b ++ ys1) ⟨ha, ih _ _ _ ⟨hb, h1⟩⟩

/- HOL4: red_rel [x] [] ∧ red_rel xs ys ⇒ red_rel (x::xs) ys -/
theorem IMP_red_rel_cons (x : exp) (xs ys : List exp) :
    red_rel [x] [] ∧ red_rel xs ys → red_rel (x::xs) ys := by
  intro h
  simpa using IMP_red_rel_cons_0 x xs [] ys h

/- HOL4: red_rel xs ys ⇒ red_rel (x::xs) (x::ys) -/
theorem IMP_red_rel_cons_1 (x : exp) (xs ys : List exp) :
    red_rel xs ys → red_rel (x::xs) (x::ys) := by
  intro h
  exact IMP_red_rel_cons_0 x xs [x] ys ⟨red_rel.refl x, h⟩

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ⇒
    ∃zs. red_rel xs zs ∧ red_rel (DROP (LENGTH binds) binds2) zs -/
theorem lift_exps_red_rel :
    ∀xs n binds ys k binds2,
        clos_op.lift_exps xs n binds = (ys,k,binds2) → ∃zs, red_rel xs zs ∧ red_rel (DROP (LENGTH binds) binds2) zs := by
  have hop {xs ys : List exp} (t : backend_common.tra) (tag : Nat)
      (h : red_rel xs ys) : red_rel [Op t (BlockOp (Cons tag)) xs] ys := by
    exact red_rel.red_rel_Op t _ (.Const 0) 0 tag 0 0 0 (mlstring.implode []) 0 h (by simp)
  have hd {x : exp} (h : clos_op.dont_lift x) : red_rel [x] [] := by
    rcases (dont_lift_thm x).mp h with ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩
    all_goals apply simple_exp_red_rel; simp only [EVERY,and_true]
    · exact simple_exp.int t i
    · exact simple_exp.cons t i (by simp)
    · exact simple_exp.str t i
    · exact simple_exp.cint t i
    · exact simple_exp.word t i
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n b =>
    rintro ys k c h
    simp only [clos_op.lift_exps,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨[],red_rel.nil,by simpa [DROP,LENGTH] using red_rel.nil⟩
  case case2 x xs n b hx ys m c he ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hx,he] at h
    rcases Prod.mk.inj h with ⟨_,rfl,rfl⟩
    obtain ⟨zs,hs,hb⟩ := ih _ _ _ he
    exact ⟨zs,IMP_red_rel_cons x xs zs ⟨hd hx,hs⟩,hb⟩
  case case3 xs n b t tag es es' m c he ys k d he' hx ih1 ih2 =>
    intro ys' k' d' h
    simp only [clos_op.lift_exps,if_neg hx,he,he',Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,rfl⟩
    obtain ⟨as,ha,hc⟩ := ih1 _ _ _ he
    obtain ⟨bs,hb,hd⟩ := ih2 _ _ _ he'
    obtain ⟨cs,rfl⟩ := lift_exps_acc _ _ _ _ _ _ he
    obtain ⟨ds,rfl⟩ := lift_exps_acc _ _ _ _ _ _ he'
    refine ⟨as ++ bs,IMP_red_rel_cons_0 _ _ _ _ ⟨hop t tag ha,hb⟩,?_⟩
    simp only [DROP,LENGTH,List.drop_append_of_le_length (Nat.le_refl _),List.drop_length,List.nil_append] at hc ⊢
    have hdd : DROP (LENGTH (b ++ cs)) ((b ++ cs) ++ ds) = ds := by simp [DROP,LENGTH]
    rw [hdd] at hd
    simpa [List.drop_append, List.append_assoc] using IMP_red_rel_append _ _ _ _ ⟨hc,hd⟩
  case case4 x xs n b hx ys m c he hn ih =>
    intro ys' k c' h
    rw [clos_op.lift_exps,if_neg hx,he] at h
    · rcases Prod.mk.inj h with ⟨_,rfl,rfl⟩
      obtain ⟨zs,hs,hc⟩ := ih _ _ _ he
      obtain ⟨ds,rfl⟩ := lift_exps_acc _ _ _ _ _ _ he
      refine ⟨x::zs,IMP_red_rel_cons_1 x xs zs hs,?_⟩
      have hdrop : DROP (LENGTH (b ++ [x])) ((b ++ [x]) ++ ds) = ds := by simp [DROP,LENGTH]
      rw [hdrop] at hc
      simpa [DROP,LENGTH,List.append_assoc] using IMP_red_rel_cons_1 x ds zs hc
    · exact hn

/- HOL4: eq_direct x y = SOME z ⇒
  ∃ys. red_rel [x; y] ys ∧ red_rel [z] ys -/
theorem eq_direct_red_rel (x y z : exp) :
    clos_op.eq_direct x y = some z → ∃ys, red_rel [x, y] ys ∧ red_rel [z] ys := by
  have hb (b : Prop) : red_rel [clos_op.MakeBool b] [] :=
    simple_exp_red_rel _ ⟨simple_exp.cons _ _ (by simp),trivial⟩
  have H {α : Type} (f : exp → Option α) (c : α → α → exp) (test : α → exp → exp)
      (hf : ∀ e a, f e = some a → red_rel [e] [])
      (hc : ∀ a b, red_rel [c a b] [])
      (ht : ∀ a e u, f u = some a → red_rel [test a e] [e])
      (h : (match f x,f y with
        | some a,some b => some (c a b)
        | some a,none => some (test a y)
        | none,some b => some (test b x)
        | _,_ => none) = some z) :
      ∃ys, red_rel [x,y] ys ∧ red_rel [z] ys := by
    cases hx : f x <;> cases hy : f y <;> rw [hx,hy] at h
    · contradiction
    · cases h
      exact ⟨[x],by simpa using red_rel.red_rel_multi (red_rel.refl x) (hf y _ hy),ht _ x y hy⟩
    · cases h
      exact ⟨[y],red_rel.red_rel_multi (hf x _ hx) (red_rel.refl y),ht _ y x hx⟩
    · cases h
      exact ⟨[],red_rel.red_rel_multi (hf x _ hx) (hf y _ hy),hc _ _⟩
  have hi (e : exp) (i : Int) (he : clos_op.dest_Op_Const e = some i) : red_rel [e] [] := by
    obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp he
    obtain rfl := (dest_Const_thm _ _).mp ho
    exact simple_exp_red_rel _ ⟨simple_exp.int _ _,trivial⟩
  have hk (e : exp) (p : const_part) (he : clos_op.dest_Op_Constant e = some p) : red_rel [e] [] := by
    obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp he
    obtain ⟨s,w,i,h⟩ := (dest_Constant_thm _ _).mp ho
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact simple_exp_red_rel _ ⟨simple_exp.str _ _,trivial⟩
    · exact simple_exp_red_rel _ ⟨simple_exp.cint _ _,trivial⟩
    · exact simple_exp_red_rel _ ⟨simple_exp.word _ _,trivial⟩
  have hn (e : exp) (i : Nat) (he : clos_op.dest_Op_Cons_Nil e = some i) : red_rel [e] [] := by
    obtain ⟨t,o,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp he
    obtain rfl := (dest_Cons_thm _ _).mp ho
    exact simple_exp_red_rel _ ⟨simple_exp.cons _ _ (by simp),trivial⟩
  have ti (i : Int) (e : exp) : red_rel [Op .None (BlockOp (EqualConst (.Int i))) [e]] [e] :=
    red_rel.red_rel_Op _ _ (.Const 0) i 0 0 0 0 (mlstring.implode []) 0 (red_rel.refl e) (by simp)
  have tk (p : const_part) (e u : exp) (he : clos_op.dest_Op_Constant u = some p) :
      red_rel [Op .None (BlockOp (EqualConst p)) [e]] [e] := by
    obtain ⟨t,o,_,ho⟩ := (dest_Op_Nil_thm _ _ _).mp he
    obtain ⟨s,w,i,h⟩ := (dest_Constant_thm _ _).mp ho
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact red_rel.red_rel_Op _ _ (.Const 0) 0 0 0 0 0 s 0 (red_rel.refl e) (by simp)
    · exact ti i e
    · exact red_rel.red_rel_Op _ _ (.Const 0) 0 0 0 0 0 (mlstring.implode []) w (red_rel.refl e) (by simp)
  have tn (i : Nat) (e : exp) : red_rel [Op .None (BlockOp (TagLenEq i 0)) [e]] [e] :=
    red_rel.red_rel_Op _ _ (.Const 0) 0 0 i 0 0 (mlstring.implode []) 0 (red_rel.refl e) (by simp)
  intro he
  unfold clos_op.eq_direct at he
  cases h1 : clos_op.eq_direct_const x y with
  | some u =>
    have hu : u = z := by simpa [h1] using he
    subst u
    exact H clos_op.dest_Op_Const (fun a b => clos_op.MakeBool (a = b))
      (fun a e => Op .None (BlockOp (EqualConst (.Int a))) [e]) hi (fun _ _ => hb _) (fun i e _ _ => ti i e)
      (by cases hx : clos_op.dest_Op_Const x <;> cases hy : clos_op.dest_Op_Const y <;>
            simpa [clos_op.eq_direct_const,hx,hy] using h1)
  | none =>
    cases h2 : clos_op.eq_direct_constant x y with
    | some u =>
      have hu : u = z := by simpa [h1,h2] using he
      subst u
      exact H clos_op.dest_Op_Constant (fun a b => clos_op.MakeBool (a = b))
        (fun a e => Op .None (BlockOp (EqualConst a)) [e]) hk (fun _ _ => hb _) tk
        (by cases hx : clos_op.dest_Op_Constant x <;> cases hy : clos_op.dest_Op_Constant y <;>
              simpa [clos_op.eq_direct_constant,hx,hy] using h2)
    | none =>
      have hz : clos_op.eq_direct_nil x y = some z := by simpa [h1,h2] using he
      exact H clos_op.dest_Op_Cons_Nil (fun a b => clos_op.MakeBool (a = b))
        (fun a e => Op .None (BlockOp (TagLenEq a 0)) [e]) hn (fun _ _ => hb _) (fun i e _ _ => tn i e)
        (by cases hx : clos_op.dest_Op_Cons_Nil x <;> cases hy : clos_op.dest_Op_Cons_Nil y <;>
              simpa [clos_op.eq_direct_nil,hx,hy] using hz)

/- HOL4: ∀xs. red_rel xs xs -/
theorem red_rel_refl :
    ∀xs, red_rel xs xs := by
  intro xs
  induction xs with
  | nil => exact red_rel.nil
  | cons x xs ih => exact IMP_red_rel_cons_1 x xs xs ih

/- HOL4: ∀t op xs. ∃ys. red_rel [Op t op xs] ys ∧ red_rel [SmartOp t op xs] ys -/
theorem red_rel_exists :
    ∀t op xs, ∃ys, red_rel [Op t op xs] ys ∧ red_rel [clos_op.SmartOp t op xs] ys := by
  have hb (b : Prop) : red_rel [clos_op.MakeBool b] [] :=
    simple_exp_red_rel _ ⟨simple_exp.cons _ _ (by simp),trivial⟩
  have hop {es zs : List exp} (t : backend_common.tra) (tag : Nat) (h : red_rel es zs) :
      red_rel [Op t (BlockOp (Cons tag)) es] zs :=
    red_rel.red_rel_Op t _ (.Const 0) 0 tag 0 0 0 (mlstring.implode []) 0 h (by simp)
  have heq {es zs : List exp} (t : backend_common.tra) (h : red_rel es zs) :
      red_rel [Op t (BlockOp Equal) es] zs :=
    red_rel.red_rel_Op t _ (.Const 0) 0 0 0 0 0 (mlstring.implode []) 0 h (by simp)
  have hc (t : backend_common.tra) (o : op) (x : exp) (tag : Nat) (es : List exp) (z : exp)
      (hx : clos_op.dest_Op_Cons x = some (tag,es)) (hz : clos_op.cons_op o tag es = some z) :
      ∃ys, red_rel [Op t o [x]] ys ∧ red_rel [z] ys := by
    obtain ⟨tr,o',rfl,ho⟩ := (dest_Op_thm _ _ _ _).mp hx
    obtain rfl := (dest_Cons_thm _ _).mp ho
    have hr := hop tr tag (red_rel_refl es)
    cases o <;> try {simp [clos_op.cons_op] at hz}
    rename_i b
    cases b <;> try {simp [clos_op.cons_op] at hz}
    case ElemAt n =>
      simp only [clos_op.cons_op] at hz
      split at hz
      · cases hz
        exact ⟨es,red_rel.red_rel_Op _ _ (.Const 0) 0 0 n 0 0 (mlstring.implode []) 0 hr (by simp),
          red_rel.red_rel_Let .None (red_rel_refl es) (red_rel.var _ _)⟩
      · contradiction
    case TagLenEq n l =>
      cases hz
      exact ⟨es,red_rel.red_rel_Op _ _ (.Const 0) 0 0 n l 0 (mlstring.implode []) 0 hr (by simp),
        red_rel.red_rel_Let .None (red_rel_refl es) (hb _)⟩
    case LenEq n =>
      cases hz
      exact ⟨es,red_rel.red_rel_Op _ _ (.Const 0) 0 0 0 0 n (mlstring.implode []) 0 hr (by simp),
        red_rel.red_rel_Let .None (red_rel_refl es) (hb _)⟩
    case TagEq n =>
      cases hz
      exact ⟨es,red_rel.red_rel_Op _ _ (.Const 0) 0 n 0 0 0 (mlstring.implode []) 0 hr (by simp),
        red_rel.red_rel_Let .None (red_rel_refl es) (hb _)⟩
  have hi (t : backend_common.tra) (o : op) (x y : exp) (i j : Int) (z : exp)
      (hx : clos_op.dest_Op_Consts x y = some (i,j)) (hz : clos_op.int_op o i j = some z) :
      ∃ys, red_rel [Op t o [x,y]] ys ∧ red_rel [z] ys := by
    unfold clos_op.dest_Op_Consts at hx
    cases h1 : clos_op.dest_Op_Const x <;> cases h2 : clos_op.dest_Op_Const y <;> simp [h1,h2] at hx
    obtain ⟨rfl,rfl⟩ := hx
    have hr : red_rel [x,y] [] := by
      obtain ⟨tx,ox,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp h1
      obtain rfl := (dest_Const_thm _ _).mp ho
      obtain ⟨ty,oy,rfl,ho⟩ := (dest_Op_Nil_thm _ _ _).mp h2
      obtain rfl := (dest_Const_thm _ _).mp ho
      exact simple_exp_red_rel _ ⟨simple_exp.int _ _,simple_exp.int _ _,trivial⟩
    cases o <;> try {simp [clos_op.int_op] at hz}
    case IntOp iop =>
      have hl := red_rel.red_rel_Op t (IntOp iop) iop 0 0 0 0 0 (mlstring.implode []) 0 hr (by simp)
      cases iop <;> simp only [clos_op.int_op] at hz <;> try contradiction
      all_goals cases hz; refine ⟨[],hl,?_⟩
      all_goals first | exact hb _ | exact simple_exp_red_rel _ ⟨simple_exp.int _ _,trivial⟩
    case BlockOp b =>
      cases b <;> simp only [clos_op.int_op] at hz <;> try contradiction
      cases hz
      exact ⟨[],heq t hr,hb _⟩
  have he (t : backend_common.tra) (x y z : exp) (hz : clos_op.eq_op x y = some z) :
      ∃ys, red_rel [Op t (BlockOp Equal) [x,y]] ys ∧ red_rel [z] ys := by
    unfold clos_op.eq_op at hz
    split at hz
    · contradiction
    · cases hd : clos_op.eq_direct x y with
      | some u =>
        have hu : u = z := by simpa [hd] using hz
        subst u
        obtain ⟨ys,h1,h2⟩ := eq_direct_red_rel x y z hd
        exact ⟨ys,heq t h1,h2⟩
      | none =>
        have ha : clos_op.eq_any x y = some z := by simpa [hd] using hz
        unfold clos_op.eq_any at ha
        cases hl : clos_op.lift_exps [x,y] 0 [] with
        | mk es p =>
          obtain ⟨k,bs⟩ := p
          have hlen := lift_exps_length _ _ _ _ _ _ hl
          rcases es with _ | ⟨a,_ | ⟨b,es⟩⟩ <;> simp only [LENGTH,List.length_cons,List.length_nil] at hlen
          · contradiction
          · contradiction
          · have hn : es = [] := List.length_eq_zero_iff.mp (by omega)
            subst es
            simp only [hl] at ha
            cases ha
            obtain ⟨ys,h1,h2⟩ := lift_exps_red_rel _ _ _ _ _ _ hl
            have hp := lift_exps_simple_exp _ _ _ _ _ _ hl
            exact ⟨ys,heq t h1,red_rel.red_rel_Let .None (by simpa [DROP,LENGTH] using h2)
              (red_rel_eq_pure a b ⟨hp.1,hp.2.1⟩)⟩
  intro t o xs
  have H (z : exp) (hz : clos_op.SmartOp' t o xs = some z) :
      ∃ys, red_rel [Op t o xs] ys ∧ red_rel [z] ys := by
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨w,ws⟩⟩⟩ <;> simp only [clos_op.SmartOp'] at hz
    · contradiction
    · cases hx : clos_op.dest_Op_Cons x with
      | none => simp [hx] at hz
      | some p =>
        obtain ⟨tag,es⟩ := p
        simp only [hx,Option.bind_some] at hz
        exact hc t o x tag es z hx hz
    · cases hx : clos_op.dest_Op_Consts x y with
      | some p =>
        obtain ⟨i,j⟩ := p
        simp only [hx] at hz
        exact hi t o x y i j z hx hz
      | none =>
        simp only [hx] at hz
        split at hz
        · rename_i ho
          subst o
          exact he t x y z hz
        · contradiction
    · contradiction
  cases hz : clos_op.SmartOp' t o xs with
  | none => exact ⟨[Op t o xs],red_rel.refl _,by simpa [clos_op.SmartOp,hz] using red_rel.refl (Op t o xs)⟩
  | some z => simpa [clos_op.SmartOp,hz] using H z hz

/- HOL4: ∀xs ys. red_rel xs ys ⇒ (EVERY pure xs ⇔ EVERY pure ys) -/
theorem red_rel_pure :
    ∀xs ys, red_rel xs ys → (EVERY closLang.pure xs ↔ EVERY closLang.pure ys) := by
  have ev (es : List exp) : EVERY closLang.pure es ↔ ∀ x ∈ es, closLang.pure x := by
    induction es <;> simp_all [EVERY]
  intro xs ys h
  induction h <;> simp_all [EVERY, closLang.pure, ev]
  case red_rel_Op =>
    rename_i hmem ih
    intro _
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  all_goals grind

/- HOL4: ∀xs ys. red_rel xs ys ⇒ (elist_globals xs = elist_globals ys) -/
theorem red_rel_elist_globals :
    ∀xs ys, red_rel xs ys → closProps.elist_globals xs = closProps.elist_globals ys := by
  have zl (a : bag Nat) : BAG_UNION EMPTY_BAG a = a := by funext n; simp [BAG_UNION, EMPTY_BAG]
  have zr (a : bag Nat) : BAG_UNION a EMPTY_BAG = a := by funext n; simp [BAG_UNION, EMPTY_BAG]
  have assoc (a b c : bag Nat) : BAG_UNION (BAG_UNION a b) c = BAG_UNION a (BAG_UNION b c) := by
    funext n
    simp [BAG_UNION, Nat.add_assoc]
  intro xs ys h
  induction h <;> simp_all [closProps.elist_globals, closProps.set_globals, closProps.elist_globals_append, zl, zr, assoc]
  rename_i hmem ih
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [closProps.op_gbag, zl]

/- HOL4: ∀xs ys. red_rel xs ys ⇒ (EVERY esgc_free xs ⇔ EVERY esgc_free ys) -/
theorem red_rel_esgc_free :
    ∀xs ys, red_rel xs ys → (EVERY closProps.esgc_free xs ↔ EVERY closProps.esgc_free ys) := by
  have ev (es : List exp) : EVERY closProps.esgc_free es ↔ ∀ x ∈ es, closProps.esgc_free x := by
    induction es <;> simp_all [EVERY]
  intro xs ys h
  induction h <;> simp_all [EVERY, closProps.esgc_free, ev]
  all_goals grind

/- HOL4: pure (SmartOp t op xs) = pure (Op t op xs) ∧
  set_globals (SmartOp t op xs) = set_globals (Op t op xs) ∧
  esgc_free (SmartOp t op xs) = esgc_free (Op t op xs) -/
theorem SmartOp_simp (t : backend_common.tra) (op : op) (xs : List exp) :
    (closLang.pure (clos_op.SmartOp t op xs) ↔ closLang.pure (Op t op xs)) ∧ closProps.set_globals (clos_op.SmartOp t op xs) = closProps.set_globals (Op t op xs) ∧
      (closProps.esgc_free (clos_op.SmartOp t op xs) ↔ closProps.esgc_free (Op t op xs)) := by
  rcases red_rel_exists t op xs with ⟨ys, h1, h2⟩
  constructor
  · simpa [EVERY] using (red_rel_pure _ _ h2).trans (red_rel_pure _ _ h1).symm
  · constructor
    · have hh := (red_rel_elist_globals _ _ h2).trans (red_rel_elist_globals _ _ h1).symm
      simpa [closProps.elist_globals, BAG_UNION, EMPTY_BAG] using hh
    · simpa [EVERY] using (red_rel_esgc_free _ _ h2).trans (red_rel_esgc_free _ _ h1).symm

/- HOL4: ∀xs. SmartOp t (IntOp (Const i)) xs = Op t (IntOp (Const i)) xs -/
theorem SmartOp_Const (t : backend_common.tra) (i : Int) :
    ∀xs, clos_op.SmartOp t (IntOp (Const i)) xs = Op t (IntOp (Const i)) xs := by
  intro xs
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp [clos_op.SmartOp, clos_op.SmartOp']
  · cases clos_op.dest_Op_Cons x <;> simp [clos_op.cons_op]
  · cases clos_op.dest_Op_Consts x y with
    | none => rfl
    | some p => cases p; rfl

/- HOL4: ∀xs. SmartOp t (BlockOp (Cons n)) xs = Op t (BlockOp (Cons n)) xs -/
theorem SmartOp_Cons (t : backend_common.tra) (n : Nat) :
    ∀xs, clos_op.SmartOp t (BlockOp (Cons n)) xs = Op t (BlockOp (Cons n)) xs := by
  intro xs
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp [clos_op.SmartOp, clos_op.SmartOp']
  · cases clos_op.dest_Op_Cons x <;> simp [clos_op.cons_op]
  · cases clos_op.dest_Op_Consts x y with
    | none => rfl
    | some p => cases p; rfl

/- HOL4: SmartOp t Install = Op t Install -/
theorem SmartOp_Install (t : backend_common.tra) :
    clos_op.SmartOp t Install = Op t Install := by
  funext xs
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp [clos_op.SmartOp, clos_op.SmartOp']
  · cases clos_op.dest_Op_Cons x <;> simp [clos_op.cons_op]
  · cases clos_op.dest_Op_Consts x y with
    | none => rfl
    | some p => cases p; rfl

end clos_opProof

namespace Aux.M10PartD
open HOL closLang clos_opProof

theorem red_code_locs {xs ys : List exp} (h : red_rel xs ys) :
    closProps.code_locs xs = closProps.code_locs ys := by
  induction h <;> simp_all [closProps.code_locs,closProps.code_locs_append,List.append_assoc]

theorem red_fn_some {xs ys : List exp} (h : red_rel xs ys) :
    closProps.every_Fn_SOME xs ↔ closProps.every_Fn_SOME ys := by
  induction h <;> simp_all [closProps.every_Fn_SOME,closProps.every_Fn_SOME_APPEND,and_assoc]
  all_goals grind

theorem red_fn_none {xs ys : List exp} (h : red_rel xs ys) :
    closProps.every_Fn_vs_NONE xs ↔ closProps.every_Fn_vs_NONE ys := by
  induction h <;> simp_all [closProps.every_Fn_vs_NONE,closProps.every_Fn_vs_NONE_APPEND,and_assoc]
  all_goals grind

theorem red_max_app {xs ys : List exp} (h : red_rel xs ys) (k : Nat) :
    (∀ x ∈ xs, closProps.obeys_max_app k x) ↔ (∀ y ∈ ys, closProps.obeys_max_app k y) := by
  induction h <;> simp_all [closProps.obeys_max_app,List.mem_append]
  all_goals grind

theorem red_no_labels {xs ys : List exp} (h : red_rel xs ys) :
    (∀ x ∈ xs, closProps.no_Labels x) ↔ (∀ y ∈ ys, closProps.no_Labels y) := by
  induction h <;> simp_all [closProps.no_Labels,List.mem_append]
  case red_rel_Op =>
    rename_i hm ih
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals grind

end Aux.M10PartD

namespace clos_opProof
open HOL closLang closSem

/- HOL4: LIST_TO_BAG (code_locs [SmartOp t op xs]) =
  LIST_TO_BAG (code_locs [Op t op xs]) -/
theorem code_locs_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) :
    LIST_TO_BAG (closProps.code_locs [clos_op.SmartOp t op xs]) = LIST_TO_BAG (closProps.code_locs [Op t op xs]) := by
  obtain ⟨ys,h1,h2⟩ := red_rel_exists t op xs
  exact congrArg LIST_TO_BAG ((_root_.Aux.M10PartD.red_code_locs h2).trans
    (_root_.Aux.M10PartD.red_code_locs h1).symm)

/- HOL4: every_Fn_SOME [SmartOp t op xs] = every_Fn_SOME [Op t op xs] -/
theorem every_Fn_SOME_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) :
    closProps.every_Fn_SOME [clos_op.SmartOp t op xs] ↔ closProps.every_Fn_SOME [Op t op xs] := by
  obtain ⟨ys,h1,h2⟩ := red_rel_exists t op xs
  exact (_root_.Aux.M10PartD.red_fn_some h2).trans (_root_.Aux.M10PartD.red_fn_some h1).symm

/- HOL4: every_Fn_vs_NONE xs ⇒ every_Fn_vs_NONE [SmartOp t op xs] -/
theorem every_Fn_vs_NONE_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) :
    closProps.every_Fn_vs_NONE xs → closProps.every_Fn_vs_NONE [clos_op.SmartOp t op xs] := by
  obtain ⟨ys,h1,h2⟩ := red_rel_exists t op xs
  exact fun h => (_root_.Aux.M10PartD.red_fn_none h2).mpr
    ((_root_.Aux.M10PartD.red_fn_none h1).mp (by simpa only [closProps.every_Fn_vs_NONE] using h))

/- HOL4: no_Labels (SmartOp t op xs) ⇔ no_Labels (Op t op xs) -/
theorem no_Labels_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) :
    closProps.no_Labels (clos_op.SmartOp t op xs) ↔ closProps.no_Labels (Op t op xs) := by
  obtain ⟨ys,h1,h2⟩ := red_rel_exists t op xs
  simpa using (_root_.Aux.M10PartD.red_no_labels h2).trans (_root_.Aux.M10PartD.red_no_labels h1).symm

/- HOL4: EVERY (obeys_max_app k) xs ⇒ obeys_max_app k (SmartOp t op xs) -/
theorem obeys_max_app_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) (k : Nat) :
    EVERY (closProps.obeys_max_app k) xs → closProps.obeys_max_app k (clos_op.SmartOp t op xs) := by
  have ev (es : List exp) : EVERY (closProps.obeys_max_app k) es ↔ ∀ x ∈ es, closProps.obeys_max_app k x := by
    induction es <;> simp_all [EVERY]
  obtain ⟨ys,h1,h2⟩ := red_rel_exists t op xs
  intro h
  have hh := (_root_.Aux.M10PartD.red_max_app h2 k).mpr
    ((_root_.Aux.M10PartD.red_max_app h1 k).mp (by simpa [closProps.obeys_max_app] using (ev xs).mp h))
  simpa using hh

/- HOL4: ∀xs n binds ys k binds2.
    lift_exps xs n binds = (ys,k,binds2) ∧ n = LENGTH binds ⇒
    k = LENGTH binds2 ∧
    (∀l. fv l binds2 ⇒ fv l xs ∨ fv l binds) ∧
    (∀l. fv l ys ⇒ l < k) -/
theorem lift_exps_fv :
    ∀xs n binds ys k binds2,
        clos_op.lift_exps xs n binds = (ys,k,binds2) ∧ n = LENGTH binds →
        k = LENGTH binds2 ∧ (∀l, closProps.fv l binds2 → closProps.fv l xs ∨ closProps.fv l binds) ∧ ∀l, closProps.fv l ys → l < k := by
  have mono {xs n bs ys k cs} (h : clos_op.lift_exps xs n bs = (ys,k,cs))
      (hn : n = LENGTH bs) : n ≤ k := by
    have hk := lift_exps_n _ _ _ _ _ _ ⟨h,hn⟩
    obtain ⟨ds,rfl⟩ := lift_exps_acc _ _ _ _ _ _ h
    simp only [LENGTH,List.length_append] at hn hk
    omega
  have hconst {x : exp} (hx : clos_op.dont_lift x) (l : Nat) : ¬closProps.fv1 l x := by
    rcases (dont_lift_thm x).mp hx with ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ <;>
      simp [closProps.fv1,closProps.fv]
  intro xs n binds
  induction xs, n, binds using clos_op.lift_exps.induct
  case case1 n bs =>
    rintro ys k cs ⟨h,hn⟩
    simp only [clos_op.lift_exps,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨hn,fun _ h => Or.inr h,by simp [closProps.fv]⟩
  case case2 x xs n bs hx ys m cs he ih =>
    rintro ys' k cs' ⟨h,hn⟩
    rw [clos_op.lift_exps.eq_def] at h
    dsimp only at h
    rw [if_pos hx,he] at h
    rcases Prod.mk.inj h with ⟨rfl,rfl,rfl⟩
    obtain ⟨hk,hf,hy⟩ := ih _ _ _ ⟨he,hn⟩
    refine ⟨hk,?_,?_⟩
    · intro l hl
      rcases hf l hl with hl | hl
      · exact Or.inl (closProps.fv_cons.mpr (Or.inr hl))
      · exact Or.inr hl
    · intro l hl
      rcases closProps.fv_cons.mp hl with hl | hl
      · exact False.elim (hconst hx l hl)
      · exact hy l hl
  case case3 xs n bs t tag es es' m cs he ys k ds he' hx ih1 ih2 =>
    rintro ys' k' ds' ⟨h,hn⟩
    simp only [clos_op.lift_exps,if_neg hx,he,he',Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    obtain ⟨hm,hf1,hy1⟩ := ih1 _ _ _ ⟨he,hn⟩
    obtain ⟨hk,hf2,hy2⟩ := ih2 _ _ _ ⟨he',hm⟩
    refine ⟨hk,?_,?_⟩
    · intro l hl
      rcases hf2 l hl with hl | hl
      · exact Or.inl (closProps.fv_cons.mpr (Or.inr hl))
      · rcases hf1 l hl with hl | hl
        · exact Or.inl (closProps.fv_cons.mpr (Or.inl (by simpa [closProps.fv1,closProps.fv] using hl)))
        · exact Or.inr hl
    · intro l hl
      rcases closProps.fv_cons.mp hl with hl | hl
      · exact Nat.lt_of_lt_of_le (hy1 l (by simpa [closProps.fv1,closProps.fv] using hl)) (mono he' hm)
      · exact hy2 l hl
  case case4 x xs n bs hx ys m cs he hn ih =>
    rintro ys' k cs' ⟨h,hb⟩
    rw [clos_op.lift_exps,if_neg hx,he] at h
    · rcases Prod.mk.inj h with ⟨rfl,rfl,rfl⟩
      have hb' : n+1 = LENGTH (bs ++ [x]) := by simp [LENGTH,hb]
      obtain ⟨hk,hf,hy⟩ := ih _ _ _ ⟨he,hb'⟩
      refine ⟨hk,?_,?_⟩
      · intro l hl
        rcases hf l hl with hl | hl
        · exact Or.inl (closProps.fv_cons.mpr (Or.inr hl))
        · rcases (closProps.fv_append l bs).mp hl with hl | hl
          · exact Or.inr hl
          · exact Or.inl (closProps.fv_cons.mpr (Or.inl hl))
      · intro l hl
        rcases closProps.fv_cons.mp hl with hl | hl
        · have hl : l = n := by simpa [closProps.fv1,closProps.fv] using hl
          have hm := mono he hb'
          omega
        · exact hy l hl
    · exact hn

/- HOL4: ∀xs. fv1 n (ConjList xs) = fv n xs -/
theorem fv1_ConjList (n : Nat) :
    ∀xs, closProps.fv1 n (clos_op.ConjList xs) ↔ closProps.fv n xs := by
  intro xs
  induction xs with
  | nil => simp [clos_op.ConjList, clos_op.MakeBool, closProps.fv1, closProps.fv]
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa [clos_op.ConjList, clos_op.MakeBool, closProps.fv1, closProps.fv] using (or_congr (Iff.rfl (a := closProps.fv1 n x)) ih)

/- HOL4: ∀xs n k. fv1 n (EL k xs) ∧ k < LENGTH xs ⇒ fv n xs -/
theorem fv1_EL :
    ∀xs n k, closProps.fv1 n (EL k xs) ∧ k < LENGTH xs → closProps.fv n xs := by
  intro xs
  induction xs with
  | nil => simp [LENGTH]
  | cons x xs ih =>
    rintro n k ⟨hf, hk⟩
    rw [closProps.fv_cons]
    cases k with
    | zero => exact Or.inl hf
    | succ k =>
      apply Or.inr
      exact ih n k ⟨hf, by simp [LENGTH] at hk; omega⟩

end clos_opProof

namespace Aux.M10PartD
open HOL closLang clos_opProof

theorem direct_fv (n : Nat) (x y z : exp) (he : clos_op.eq_direct x y = some z) :
    closProps.fv1 n z → closProps.fv1 n x ∨ closProps.fv1 n y := by
  have hc : ∀ z, clos_op.eq_direct_const x y = some z →
      closProps.fv1 n z → closProps.fv1 n x ∨ closProps.fv1 n y := by
    intro z h hz
    unfold clos_op.eq_direct_const at h
    split at h <;> simp only at h
    all_goals cases h <;> simp_all [closProps.fv1,closProps.fv,clos_op.MakeBool]
  have hk : ∀ z, clos_op.eq_direct_constant x y = some z →
      closProps.fv1 n z → closProps.fv1 n x ∨ closProps.fv1 n y := by
    intro z h hz
    unfold clos_op.eq_direct_constant at h
    split at h <;> simp only at h
    all_goals cases h <;> simp_all [closProps.fv1,closProps.fv,clos_op.MakeBool]
  have hn : ∀ z, clos_op.eq_direct_nil x y = some z →
      closProps.fv1 n z → closProps.fv1 n x ∨ closProps.fv1 n y := by
    intro z h hz
    unfold clos_op.eq_direct_nil at h
    split at h <;> simp only at h
    all_goals cases h <;> simp_all [closProps.fv1,closProps.fv,clos_op.MakeBool]
  unfold clos_op.eq_direct at he
  cases h1 : clos_op.eq_direct_const x y with
  | some u =>
    have hu : u = z := by simpa [h1] using he
    subst u
    exact hc z h1
  | none =>
    cases h2 : clos_op.eq_direct_constant x y with
    | some u =>
      have hu : u = z := by simpa [h1,h2] using he
      subst u
      exact hk z h2
    | none => exact hn z (by simpa [h1,h2] using he)

theorem join_tests_fv (n : Nat) (ls : List (misc.app_list exp)) (Q : Prop)
    (h : ∀ a ∈ ls, closProps.fv n (misc.append a) → Q) :
    closProps.fv n (misc.append (clos_op.Aux.joinTests ls)) → Q := by
  induction ls with
  | nil => simp [clos_op.Aux.joinTests,misc.append,misc.append_aux,closProps.fv]
  | cons a ls ih =>
    cases ls with
    | nil => exact h a (by simp)
    | cons b bs =>
      rw [clos_op.Aux.joinTests,(misc.append_thm (β := exp) (γ := exp) a _ []).1,closProps.fv_append]
      rintro (ha | hb)
      · exact h a (by simp) ha
      · exact ih (by intro a ha; exact h a (by simp [ha])) hb

theorem member_fv {n : Nat} {es : List exp} {e : exp} (he : e ∈ es) :
    closProps.fv1 n e → closProps.fv n es := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact fun h => closProps.fv_cons.mpr (Or.inl h)
    · exact fun h => closProps.fv_cons.mpr (Or.inr (ih he h))

end Aux.M10PartD

namespace clos_opProof
open HOL closLang closSem

/- HOL4: fv1 n (eq_pure x y) ⇒ fv1 n x ∨ fv1 n y -/
theorem fv1_eq_pure (n : Nat) (x y : exp) :
    closProps.fv1 n (clos_op.eq_pure x y) → closProps.fv1 n x ∨ closProps.fv1 n y := by
  have ap (a b : misc.app_list exp) : misc.append (.Append a b) = misc.append a ++ misc.append b :=
    (misc.append_thm (β := exp) (γ := exp) a b []).1
  have parts (x : exp) (a : Nat) (es : List exp)
      (he : clos_op.dest_Op_Cons x = some (a,es)) {e : exp} (hm : e ∈ es.reverse) :
      closProps.fv1 n e → closProps.fv1 n x := by
    obtain ⟨t,o,rfl,ho⟩ := (dest_Op_thm _ _ _ _).mp he
    obtain rfl := (dest_Cons_thm _ _).mp ho
    simpa only [closProps.fv1,closProps.fv] using
      (_root_.Aux.M10PartD.member_fv (List.mem_reverse.mp hm) : closProps.fv1 n e → closProps.fv n es)
  have cmp : ∀ x y, closProps.fv n (misc.append (clos_op.Aux.comparePair x y)) →
      closProps.fv1 n x ∨ closProps.fv1 n y := by
    apply clos_op.Aux.comparePair.induct
    · intro x y z he hf
      rw [clos_op.Aux.comparePair,he] at hf
      exact _root_.Aux.M10PartD.direct_fv n x y z he
        (by simpa [misc.append,misc.append_aux,closProps.fv1] using hf)
    · intro x y he h1 h2 hf
      rw [clos_op.Aux.comparePair,he] at hf
      dsimp only at hf
      rw [h1,h2] at hf
      simpa [misc.append,misc.append_aux,closProps.fv1,closProps.fv] using hf
    · intro x y he a xs b ys h1 h2 hn hf
      rw [clos_op.Aux.comparePair,he] at hf
      dsimp only at hf
      rw [h1,h2] at hf
      simp [h1,h2,hn,misc.append,misc.append_aux,clos_op.MakeBool,closProps.fv] at hf
    · intro x y he a xs b ys h1 h2 hn ih hf
      rw [clos_op.Aux.comparePair,he] at hf
      dsimp only at hf
      rw [h1,h2] at hf
      simp only [h1,h2,if_neg hn] at hf
      apply _root_.Aux.M10PartD.join_tests_fv n _ _ ?_ hf
      intro p hp hf
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      rcases ih q hf with hf | hf
      · exact Or.inl (parts x a xs h1 (List.of_mem_zip q.property).1 hf)
      · exact Or.inr (parts y b ys h2 (List.of_mem_zip q.property).2 hf)
    · intro x y he a xs h1 h2 ih hf
      rw [clos_op.Aux.comparePair,he] at hf
      dsimp only at hf
      rw [h1,h2] at hf
      simp only [h1,h2,ap,closProps.fv_append] at hf
      rcases hf with hf | hf
      · exact Or.inr (by simpa [misc.append,misc.append_aux,closProps.fv1,closProps.fv] using hf)
      · apply _root_.Aux.M10PartD.join_tests_fv n _ _ ?_ hf
        intro p hp hf
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        rcases ih q hf with hf | hf
        · exact Or.inl (parts x a xs h1 (List.of_mem_zip q.property).1 hf)
        · exact Or.inr (by simpa [closProps.fv1,closProps.fv] using hf)
    · intro x y he p h1 h2 ih hf
      rw [clos_op.Aux.comparePair,he] at hf
      dsimp only at hf
      rw [h1,h2] at hf
      simp only [h1,h2] at hf
      exact (ih hf).symm
  intro hf
  apply cmp x y
  rw [clos_op.eq_pure,fv1_ConjList] at hf
  simpa only [clos_op.eq_pure_list,List.map_cons,List.map_nil,clos_op.Aux.joinTests] using hf

/- HOL4: eq_op x y = SOME z ⇒ fv n [z] ⇒ fv n [x] ∨ fv n [y] -/
theorem eq_op_fv (n : Nat) (x y z : exp) :
    clos_op.eq_op x y = some z → closProps.fv n [z] → closProps.fv n [x] ∨ closProps.fv n [y] := by
  intro he hf
  unfold clos_op.eq_op at he
  split at he
  · contradiction
  · cases hd : clos_op.eq_direct x y with
    | some u =>
      have hu : u = z := by simpa [hd] using he
      subst u
      exact _root_.Aux.M10PartD.direct_fv n x y z hd hf
    | none =>
      have ha : clos_op.eq_any x y = some z := by simpa [hd] using he
      unfold clos_op.eq_any at ha
      cases hl : clos_op.lift_exps [x,y] 0 [] with
      | mk es p =>
        obtain ⟨k,bs⟩ := p
        have hlen := lift_exps_length _ _ _ _ _ _ hl
        rcases es with _ | ⟨a,_ | ⟨b,es⟩⟩ <;> simp only [LENGTH,List.length_cons,List.length_nil] at hlen
        · contradiction
        · contradiction
        · have hn : es = [] := List.length_eq_zero_iff.mp (by omega)
          subst es
          simp only [hl] at ha
          cases ha
          obtain ⟨hk,hfvs,hbound⟩ := lift_exps_fv _ _ _ _ _ _ ⟨hl,rfl⟩
          rw [closProps.fv] at hf
          rcases hf with hf | hf
          · rcases hfvs n hf with hf | hf
            · simpa [closProps.fv] using hf
            · simp [closProps.fv] at hf
          · have hc := fv1_eq_pure (n + LENGTH bs) a b hf
            have hf' : closProps.fv (n + LENGTH bs) [a,b] := closProps.fv_cons.mpr hc
            have hb := hbound _ hf'
            omega

/- HOL4: fv1 n (SmartOp t op xs) ⇒ fv1 n (Op t op xs) -/
theorem fv1_SmartOp (t : backend_common.tra) (op : op) (xs : List exp) (n : Nat) :
    closProps.fv1 n (clos_op.SmartOp t op xs) → closProps.fv1 n (Op t op xs) := by
  have hc (o : closLang.op) (tag : Nat) (es : List exp) (z : exp)
      (hz : clos_op.cons_op o tag es = some z) (hf : closProps.fv1 n z) : closProps.fv n es := by
    cases o <;> try {simp [clos_op.cons_op] at hz}
    rename_i b
    cases b <;> try {simp [clos_op.cons_op] at hz}
    case ElemAt i =>
      simp only [clos_op.cons_op] at hz
      split at hz
      · cases hz
        simp only [closProps.fv1,closProps.fv] at hf
        rcases hf with hf | hf
        · exact hf
        · simp only [LENGTH] at hf
          omega
      · contradiction
    all_goals cases hz; simpa [closProps.fv1,closProps.fv,clos_op.MakeBool] using hf
  have hi (o : closLang.op) (i j : Int) (z : exp) (hz : clos_op.int_op o i j = some z) : ¬closProps.fv1 n z := by
    cases o <;> try {simp [clos_op.int_op] at hz}
    case IntOp iop =>
      cases iop <;> simp only [clos_op.int_op] at hz <;> try contradiction
      all_goals cases hz; simp [closProps.fv1,closProps.fv,clos_op.MakeInt,clos_op.MakeBool]
    case BlockOp b =>
      cases b <;> simp only [clos_op.int_op] at hz <;> try contradiction
      cases hz
      simp [closProps.fv1,closProps.fv,clos_op.MakeBool]
  have H (z : exp) (hz : clos_op.SmartOp' t op xs = some z) :
      closProps.fv1 n z → closProps.fv n xs := by
    intro hf
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨w,ws⟩⟩⟩ <;> simp only [clos_op.SmartOp'] at hz
    · contradiction
    · cases hx : clos_op.dest_Op_Cons x with
      | none => simp [hx] at hz
      | some p =>
        obtain ⟨tag,es⟩ := p
        simp only [hx,Option.bind_some] at hz
        obtain ⟨tr,o,rfl,ho⟩ := (dest_Op_thm _ _ _ _).mp hx
        obtain rfl := (dest_Cons_thm _ _).mp ho
        simpa [closProps.fv] using hc op tag es z hz hf
    · cases hx : clos_op.dest_Op_Consts x y with
      | some p =>
        obtain ⟨i,j⟩ := p
        simp only [hx] at hz
        exact False.elim (hi op i j z hz hf)
      | none =>
        simp only [hx] at hz
        split at hz
        · rename_i ho
          subst op
          exact closProps.fv_cons.mpr (eq_op_fv n x y z hz hf)
        · contradiction
    · contradiction
  intro hf
  cases hz : clos_op.SmartOp' t op xs with
  | none => simpa [clos_op.SmartOp,hz] using hf
  | some z =>
    have hf' : closProps.fv1 n z := by simpa [clos_op.SmartOp,hz] using hf
    simpa [closProps.fv1,closProps.fv] using H z hz hf'

end clos_opProof
