import CakeML.Prelude.InferenceSizes
import CakeML.Semantics.SemanticPrimitives

noncomputable section
open HOL ast mlstring ffi semanticPrimitives «namespace»

/- HOL4: basicSize$one_size (x:one) = 0 -/
def HOL.one_size (_ : Unit) : Nat := 0

/- HOL4: basicSize$bool_size (b:bool) = 0 -/
def HOL.bool_size (_ : Prop) : Nat := 0

namespace ast

/- HOL4: (∀a0. lit_size (IntLit a0) = 1) ∧ (∀a0. lit_size (Char a0) = 1 + char_size a0) ∧
  (∀a0. lit_size (StrLit a0) = 1 + mlstring_size a0) ∧ (∀a0. lit_size (Word8 a0) = 1 + w2n a0) ∧
  (∀a0. lit_size (Word64 a0) = 1 + w2n a0) ∧ ∀a0. lit_size (Float64 a0) = 1 + w2n a0 -/
def lit_size : lit → Nat
  | .IntLit a0 => 1
  | .Char a0 => 1 + char_size a0
  | .StrLit a0 => 1 + mlstring_size a0
  | .Word8 a0 => 1 + BitVec.toNat a0
  | .Word64 a0 => 1 + BitVec.toNat a0
  | .Float64 a0 => 1 + BitVec.toNat a0

end ast

namespace «namespace»

/- HOL4: namespace$namespaceMAP f1 f2 f3 (Bind a0 a1) =
  Bind (MAP (f2 ## f3) a0) (MAP (f1 ## namespaceMAP f1 f2 f3) a1) -/
def namespaceMAP {m m' n n' v v' : Type} (fm : m → m') (fn_ : n → n') (fv : v → v') :
    «namespace» m n v → «namespace» m' n' v'
  | .Bind vs ms =>
    .Bind (vs.map (fun (name, x) => (fn_ name, fv x)))
      (ms.map (fun p => (fm p.1, namespaceMAP fm fn_ fv p.2)))
decreasing_by
  rename_i h
  have hsize := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := p
  simp at hsize ⊢
  omega

/- HOL4: (∀f0 f1 a0. id_size f0 f1 (Short a0) = 1 + f1 a0) ∧
  ∀f0 f1 a0 a1. id_size f0 f1 (Long a0 a1) = 1 + (f0 a0 + id_size f0 f1 a1) -/
def id_size (f0 : m → Nat) (f1 : n → Nat) : «namespace».id m n → Nat
  | .Short a0 => 1 + f1 a0
  | .Long a0 a1 => 1 + (f0 a0 + id_size f0 f1 a1)

end «namespace»

namespace ast

/- HOL4: (∀a0. ast_t_size (Atvar a0) = 1 + mlstring_size a0) ∧
  (∀a0 a1. ast_t_size (Atfun a0 a1) = 1 + (ast_t_size a0 + ast_t_size a1)) ∧
  (∀a0. ast_t_size (Attup a0) = 1 + list_size ast_t_size a0) ∧
  ∀a0 a1. ast_t_size (Atapp a0 a1) = 1 + (list_size ast_t_size a0 + id_size mlstring_size mlstring_size a1) -/
def ast_t_size : ast_t → Nat
  | .Atvar a0 => 1 + mlstring_size a0
  | .Atfun a0 a1 => 1 + (ast_t_size a0 + ast_t_size a1)
  | .Attup a0 => 1 + (a0.map (fun x => 1 + ast_t_size x)).sum
  | .Atapp a0 a1 => 1 + ((a0.map (fun x => 1 + ast_t_size x)).sum + id_size mlstring_size mlstring_size a1)

/- HOL4: pat_size Pany = 0 ∧ (∀a0. pat_size (Pvar a0) = 1 + mlstring_size a0) ∧ (∀a0. pat_size (Plit a0) = 1 + lit_size a0) ∧
  (∀a0 a1. pat_size (Pcon a0 a1) = 1 + (option_size (id_size mlstring_size mlstring_size) a0 + list_size pat_size a1)) ∧
  (∀a0. pat_size (Pref a0) = 1 + pat_size a0) ∧ (∀a0 a1. pat_size (Pas a0 a1) = 1 + (pat_size a0 + mlstring_size a1)) ∧
  ∀a0 a1. pat_size (Ptannot a0 a1) = 1 + (pat_size a0 + ast_t_size a1) -/
def pat_size : pat → Nat
  | .Pany => 0
  | .Pvar a0 => 1 + mlstring_size a0
  | .Plit a0 => 1 + lit_size a0
  | .Pcon a0 a1 => 1 + (option_size (id_size mlstring_size mlstring_size) a0 + (a1.map (fun x => 1 + pat_size x)).sum)
  | .Pref a0 => 1 + pat_size a0
  | .Pas a0 a1 => 1 + (pat_size a0 + mlstring_size a1)
  | .Ptannot a0 a1 => 1 + (pat_size a0 + ast_t_size a1)

/- HOL4: ∀x. div_round_size x = 0 -/
def div_round_size : div_round → Nat
  | _ => 0

/- HOL4: ∀x. shift_size x = 0 -/
def shift_size : shift → Nat
  | _ => 0

/- HOL4: arith_size Add = 0 ∧ arith_size Sub = 0 ∧ arith_size Mul = 0 ∧ (∀a0. arith_size (Div a0) = 1 + div_round_size a0) ∧
  (∀a0. arith_size (Mod a0) = 1 + div_round_size a0) ∧ arith_size Neg = 0 ∧ arith_size And = 0 ∧ arith_size Xor = 0 ∧
  arith_size Or = 0 ∧ arith_size Not = 0 ∧ arith_size Absolute = 0 ∧ arith_size Sqrt = 0 ∧ arith_size FMA = 0 ∧
  ∀a0. arith_size (Shift a0) = 1 + shift_size a0 -/
def arith_size : arith → Nat
  | .Add => 0
  | .Sub => 0
  | .Mul => 0
  | .Div a0 => 1 + div_round_size a0
  | .Mod a0 => 1 + div_round_size a0
  | .Neg => 0
  | .And => 0
  | .Xor => 0
  | .Or => 0
  | .Not => 0
  | .Absolute => 0
  | .Sqrt => 0
  | .FMA => 0
  | .Shift a0 => 1 + shift_size a0

/- HOL4: ∀x. word_size_size x = 0 -/
def word_size_size : word_size → Nat
  | _ => 0

/- HOL4: prim_type_size BoolT = 0 ∧ prim_type_size IntT = 0 ∧ prim_type_size CharT = 0 ∧ prim_type_size StrT = 0 ∧
  (∀a0. prim_type_size (WordT a0) = 1 + word_size_size a0) ∧ prim_type_size Float64T = 0 -/
def prim_type_size : prim_type → Nat
  | .BoolT => 0
  | .IntT => 0
  | .CharT => 0
  | .StrT => 0
  | .WordT a0 => 1 + word_size_size a0
  | .Float64T => 0

/- HOL4: ∀x. opb_size x = 0 -/
def opb_size : opb → Nat
  | _ => 0

/- HOL4: test_size Equal = 0 ∧ (∀a0. test_size (Compare a0) = 1 + opb_size a0) ∧
  ∀a0. test_size (AltCompare a0) = 1 + opb_size a0 -/
def test_size : test → Nat
  | .Equal => 0
  | .Compare a0 => 1 + opb_size a0
  | .AltCompare a0 => 1 + opb_size a0

/- HOL4: ∀x. thunk_mode_size x = 0 -/
def thunk_mode_size : thunk_mode → Nat
  | _ => 0

/- HOL4: (∀a0. thunk_op_size (AllocThunk a0) = 1 + thunk_mode_size a0) ∧
  (∀a0. thunk_op_size (UpdateThunk a0) = 1 + thunk_mode_size a0) ∧ thunk_op_size ForceThunk = 0 -/
def thunk_op_size : thunk_op → Nat
  | .AllocThunk a0 => 1 + thunk_mode_size a0
  | .UpdateThunk a0 => 1 + thunk_mode_size a0
  | .ForceThunk => 0

/- HOL4: (∀a0 a1. op_size (Arith a0 a1) = 1 + (arith_size a0 + prim_type_size a1)) ∧
  (∀a0. op_size (UnsafeIndexArith a0) = 1 + arith_size a0) ∧ (∀a0. op_size (UnsafeIndexTest a0) = 1 + test_size a0) ∧
  (∀a0 a1. op_size (FromTo a0 a1) = 1 + (prim_type_size a0 + prim_type_size a1)) ∧ op_size Equality = 0 ∧
  op_size PolyCompare = 0 ∧ op_size PtrEq = 0 ∧
  (∀a0 a1. op_size (Test a0 a1) = 1 + (test_size a0 + prim_type_size a1)) ∧ op_size Opapp = 0 ∧ op_size Opassign = 0 ∧
  op_size Opref = 0 ∧ op_size Opderef = 0 ∧ op_size Aw8alloc = 0 ∧ op_size Aw8sub = 0 ∧ op_size Aw8length = 0 ∧
  op_size Aw8ScanEq = 0 ∧ op_size Aw8ScanNeq = 0 ∧ op_size Aw8update = 0 ∧ op_size Aw8subBit = 0 ∧
  op_size Aw8updateBit = 0 ∧ op_size CopyStrStr = 0 ∧ op_size CopyStrAw8 = 0 ∧ op_size CopyAw8Str = 0 ∧
  op_size CopyAw8Aw8 = 0 ∧ op_size CopyVecVec = 0 ∧ op_size CopyVecArr = 0 ∧ op_size CopyArrVec = 0 ∧
  op_size CopyArrArr = 0 ∧ op_size XorAw8Str_unsafe = 0 ∧ op_size Implode = 0 ∧ op_size Explode = 0 ∧
  op_size Strsub = 0 ∧ op_size Strlen = 0 ∧ op_size StrScanEq = 0 ∧ op_size StrScanNeq = 0 ∧ op_size Strcat = 0 ∧
  op_size VfromList = 0 ∧ op_size Vsub = 0 ∧ op_size Vlength = 0 ∧ op_size Aalloc = 0 ∧ op_size AallocEmpty = 0 ∧
  op_size AallocFixed = 0 ∧ op_size Asub = 0 ∧ op_size Alength = 0 ∧ op_size Aupdate = 0 ∧ op_size Strsub_unsafe = 0 ∧
  op_size Vsub_unsafe = 0 ∧ op_size Asub_unsafe = 0 ∧ op_size Aupdate_unsafe = 0 ∧ op_size Aw8sub_unsafe = 0 ∧
  op_size Aw8update_unsafe = 0 ∧ op_size Aw8subBit_unsafe = 0 ∧ op_size Aw8updateBit_unsafe = 0 ∧
  (∀a0. op_size (ThunkOp a0) = 1 + thunk_op_size a0) ∧ op_size ListAppend = 0 ∧ op_size ConfigGC = 0 ∧
  (∀a0. op_size (FFI a0) = 1 + mlstring_size a0) ∧ op_size Eval = 0 ∧ op_size Env_id = 0 -/
def op_size : op → Nat
  | .Arith a0 a1 => 1 + (arith_size a0 + prim_type_size a1)
  | .UnsafeIndexArith a0 => 1 + arith_size a0
  | .UnsafeIndexTest a0 => 1 + test_size a0
  | .FromTo a0 a1 => 1 + (prim_type_size a0 + prim_type_size a1)
  | .Equality => 0
  | .PolyCompare => 0
  | .PtrEq => 0
  | .Test a0 a1 => 1 + (test_size a0 + prim_type_size a1)
  | .Opapp => 0
  | .Opassign => 0
  | .Opref => 0
  | .Opderef => 0
  | .Aw8alloc => 0
  | .Aw8sub => 0
  | .Aw8length => 0
  | .Aw8ScanEq => 0
  | .Aw8ScanNeq => 0
  | .Aw8update => 0
  | .Aw8subBit => 0
  | .Aw8updateBit => 0
  | .CopyStrStr => 0
  | .CopyStrAw8 => 0
  | .CopyAw8Str => 0
  | .CopyAw8Aw8 => 0
  | .CopyVecVec => 0
  | .CopyVecArr => 0
  | .CopyArrVec => 0
  | .CopyArrArr => 0
  | .XorAw8Str_unsafe => 0
  | .Implode => 0
  | .Explode => 0
  | .Strsub => 0
  | .Strlen => 0
  | .StrScanEq => 0
  | .StrScanNeq => 0
  | .Strcat => 0
  | .VfromList => 0
  | .Vsub => 0
  | .Vlength => 0
  | .Aalloc => 0
  | .AallocEmpty => 0
  | .AallocFixed => 0
  | .Asub => 0
  | .Alength => 0
  | .Aupdate => 0
  | .Strsub_unsafe => 0
  | .Vsub_unsafe => 0
  | .Asub_unsafe => 0
  | .Aupdate_unsafe => 0
  | .Aw8sub_unsafe => 0
  | .Aw8update_unsafe => 0
  | .Aw8subBit_unsafe => 0
  | .Aw8updateBit_unsafe => 0
  | .ThunkOp a0 => 1 + thunk_op_size a0
  | .ListAppend => 0
  | .ConfigGC => 0
  | .FFI a0 => 1 + mlstring_size a0
  | .Eval => 0
  | .Env_id => 0

/- HOL4: ∀x. lop_size x = 0 -/
def lop_size : lop → Nat
  | _ => 0

/- HOL4: shape_assert_size AnyA = 0 ∧ (∀a0. shape_assert_size (PrimA a0) = 1 + prim_type_size a0) ∧
  (∀a0. shape_assert_size (ConsA a0) = 1 + id_size mlstring_size mlstring_size a0) ∧
  (∀a0. shape_assert_size (TupleA a0) = 1 + list_size shape_assert_size a0) ∧
  ∀a0. shape_assert_size (ListA a0) = 1 + shape_assert_size a0 -/
def shape_assert_size : shape_assert → Nat
  | .AnyA => 0
  | .PrimA a0 => 1 + prim_type_size a0
  | .ConsA a0 => 1 + id_size mlstring_size mlstring_size a0
  | .TupleA a0 => 1 + (a0.map (fun x => 1 + shape_assert_size x)).sum
  | .ListA a0 => 1 + shape_assert_size a0

/- HOL4: (∀a0. exp_size (Raise a0) = 1 + exp_size a0) ∧
  (∀a0 a1. exp_size (Handle a0 a1) = 1 + (exp_size a0 + list_size (pair_size pat_size exp_size) a1)) ∧
  (∀a0. exp_size (Lit a0) = 1 + lit_size a0) ∧
  (∀a0 a1. exp_size (Con a0 a1) = 1 + (option_size (id_size mlstring_size mlstring_size) a0 + list_size exp_size a1)) ∧
  (∀a0. exp_size (Var a0) = 1 + id_size mlstring_size mlstring_size a0) ∧
  (∀a0 a1. exp_size (Fun a0 a1) = 1 + (mlstring_size a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (App a0 a1) = 1 + (op_size a0 + list_size exp_size a1)) ∧
  (∀a0 a1 a2. exp_size (Log a0 a1 a2) = 1 + (lop_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2. exp_size (If a0 a1 a2) = 1 + (exp_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1. exp_size (Mat a0 a1) = 1 + (exp_size a0 + list_size (pair_size pat_size exp_size) a1)) ∧
  (∀a0 a1 a2. exp_size (Let a0 a1 a2) = 1 + (option_size mlstring_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1.
     exp_size (Letrec a0 a1) =
     1 + (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (Tannot a0 a1) = 1 + (exp_size a0 + ast_t_size a1)) ∧
  (∀a0 a1. exp_size (Lannot a0 a1) = 1 + (exp_size a0 + locs_size a1)) ∧
  (∀a0 a1. exp_size (Open a0 a1) = 1 + (list_size mlstring_size a0 + exp_size a1)) ∧
  ∀a0 a1. exp_size (Assert a0 a1) = 1 + (exp_size a0 + shape_assert_size a1) -/
mutual
def exp_size : exp → Nat
  | .Raise a0 => 1 + exp_size a0
  | .Handle a0 a1 => 1 + (exp_size a0 + matchListSize a1)
  | .Lit a0 => 1 + lit_size a0
  | .Con a0 a1 => 1 + (option_size (id_size mlstring_size mlstring_size) a0 + expListSize a1)
  | .Ident a0 => 1 + id_size mlstring_size mlstring_size a0
  | .Fun a0 a1 => 1 + (mlstring_size a0 + exp_size a1)
  | .App a0 a1 => 1 + (op_size a0 + expListSize a1)
  | .Log a0 a1 a2 => 1 + (lop_size a0 + (exp_size a1 + exp_size a2))
  | .If a0 a1 a2 => 1 + (exp_size a0 + (exp_size a1 + exp_size a2))
  | .Mat a0 a1 => 1 + (exp_size a0 + matchListSize a1)
  | .Let a0 a1 a2 => 1 + (option_size mlstring_size a0 + (exp_size a1 + exp_size a2))
  | .Letrec a0 a1 => 1 + (functionListSize a0 + exp_size a1)
  | .Tannot a0 a1 => 1 + (exp_size a0 + ast_t_size a1)
  | .Lannot a0 a1 => 1 + (exp_size a0 + locs_size a1)
  | .Open a0 a1 => 1 + (list_size mlstring_size a0 + exp_size a1)
  | .Assert a0 a1 => 1 + (exp_size a0 + shape_assert_size a1)

private def expListSize : List exp → Nat
  | [] => 0
  | e :: es => 1 + exp_size e + expListSize es

private def matchListSize : List (pat × exp) → Nat
  | [] => 0
  | (p, e) :: es => 1 + (1 + (pat_size p + exp_size e)) + matchListSize es

private def functionListSize : List (varN × varN × exp) → Nat
  | [] => 0
  | (f, x, e) :: es => 1 + (1 + (mlstring_size f + (1 + (mlstring_size x + exp_size e)))) + functionListSize es
end

end ast

namespace semanticPrimitives

/- HOL4: semanticPrimitives$sem_envMAP f (sem_env a0 a1) = sem_env (namespaceMAP I I f a0) a1 -/
def sem_envMAP (f : α → β) (env : sem_env α) : sem_env β :=
  ⟨namespaceMAP HOL.I HOL.I f env.v, env.c⟩

/- HOL4: (∀a0 a1 a2. stamp_size (TypeStamp a0 a1 a2) = 1 + (mlstring_size a0 + (a1 + a2))) ∧
  ∀a0. stamp_size (ExnStamp a0) = 1 + a0 -/
def stamp_size : stamp → Nat
  | .TypeStamp a0 a1 a2 => 1 + (mlstring_size a0 + (a1 + a2))
  | .ExnStamp a0 => 1 + a0

/- HOL4: ∀f0 a0 a1.
    sem_env_size f0 (sem_env a0 a1) =
    1 +
    (namespace_size mlstring_size mlstring_size f0 a0 +
     namespace_size mlstring_size mlstring_size (pair_size (λx. x) stamp_size) a1) -/
def sem_env_size (f0 : α → Nat) : sem_env α → Nat
  | ⟨a0, a1⟩ => 1 + (namespace_size mlstring_size mlstring_size f0 a0 + namespace_size mlstring_size mlstring_size (pair_size (fun x => x) stamp_size) a1)

mutual
/- HOL4: (∀a0. v_size (Litv a0) = 1 + lit_size a0) ∧
  (∀a0 a1. v_size (Conv a0 a1) = 1 + (option_size stamp_size a0 + list_size v_size a1)) ∧
  (∀a0 a1 a2.
     v_size (Closure a0 a1 a2) = 1 + (sem_env_size (λx. x) (sem_envMAP v_size a0) + (mlstring_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2.
     v_size (Recclosure a0 a1 a2) =
     1 +
     (sem_env_size (λx. x) (sem_envMAP v_size a0) +
      (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1 + mlstring_size a2))) ∧
  (∀a0 a1. v_size (Loc a0 a1) = 1 + (bool_size a0 + a1)) ∧ (∀a0. v_size (Vectorv a0) = 1 + list_size v_size a0) ∧
  ∀a0 a1. v_size (Env a0 a1) = 1 + (sem_env_size (λx. x) (sem_envMAP v_size a0) + pair_size (λx. x) (λx. x) a1) -/
def v_size : v → Nat
  | .Litv l => 1 + lit_size l
  | .Conv stamp vs => 1 + (option_size stamp_size stamp + valueListSize vs)
  | .Closure env x e => 1 + (valueEnvSize env + (mlstring_size x + exp_size e))
  | .Recclosure env funs x => 1 + (valueEnvSize env +
      (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) funs + mlstring_size x))
  | .Loc b n => 1 + (bool_size b + n)
  | .Vectorv vs => 1 + valueListSize vs
  | .Env env ids => 1 + (valueEnvSize env + pair_size (fun x => x) (fun x => x) ids)

private def valueListSize : List v → Nat
  | [] => 0
  | x :: xs => 1 + v_size x + valueListSize xs

private def valueEnvSize : sem_env v → Nat
  | ⟨vs, cs⟩ => 1 + (valueNamespaceSize vs +
      namespace_size mlstring_size mlstring_size (pair_size (fun n => n) stamp_size) cs)

private def valueNamespaceSize : «namespace» modN varN v → Nat
  | .Bind vs ns => 1 + (valueBindingsSize vs + moduleBindingsSize ns)

private def valueBindingsSize : List (varN × v) → Nat
  | [] => 0
  | (x, v) :: vs => 1 + (1 + (mlstring_size x + v_size v)) + valueBindingsSize vs

private def moduleBindingsSize : List (modN × «namespace» modN varN v) → Nat
  | [] => 0
  | (x, ns) :: rest => 1 + (1 + (mlstring_size x + valueNamespaceSize ns)) + moduleBindingsSize rest
end

/- HOL4: (∀f0 a0. store_v_size f0 (Refv a0) = 1 + f0 a0) ∧ (∀f0 a0. store_v_size f0 (W8array a0) = 1 + list_size w2n a0) ∧
  (∀f0 a0. store_v_size f0 (Varray a0) = 1 + list_size f0 a0) ∧
  ∀f0 a0 a1. store_v_size f0 (Thunk a0 a1) = 1 + (thunk_mode_size a0 + f0 a1) -/
def store_v_size (f0 : α → Nat) : store_v α → Nat
  | .Refv a0 => 1 + f0 a0
  | .W8array a0 => 1 + list_size BitVec.toNat a0
  | .Varray a0 => 1 + list_size f0 a0
  | .Thunk a0 a1 => 1 + (thunk_mode_size a0 + f0 a1)

end semanticPrimitives

namespace ffi

/- HOL4: ∀x. shmem_op_size x = 0 -/
def shmem_op_size : shmem_op → Nat
  | _ => 0

/- HOL4: (∀a0. ffiname_size (ExtCall a0) = 1 + mlstring_size a0) ∧ ∀a0. ffiname_size (SharedMem a0) = 1 + shmem_op_size a0 -/
def ffiname_size : ffiname → Nat
  | .ExtCall a0 => 1 + mlstring_size a0
  | .SharedMem a0 => 1 + shmem_op_size a0

/- HOL4: ∀a0 a1 a2.
    io_event_size (IO_event a0 a1 a2) = 1 + (ffiname_size a0 + (list_size w2n a1 + list_size (pair_size w2n w2n) a2)) -/
def io_event_size : io_event → Nat
  | .IO_event a0 a1 a2 => 1 + (ffiname_size a0 + (list_size BitVec.toNat a1 + list_size (pair_size BitVec.toNat BitVec.toNat) a2))

/- HOL4: ∀f0 a0 a1 a2. ffi_state_size f0 (ffi_state a0 a1 a2) = 1 + (f0 a1 + list_size io_event_size a2) -/
def ffi_state_size (f0 : φ → Nat) : ffi_state φ → Nat
  | ⟨a0, a1, a2⟩ => 1 + (f0 a1 + list_size io_event_size a2)

/- HOL4: ∀x. ffi_outcome_size x = 0 -/
def ffi_outcome_size : ffi_outcome → Nat
  | _ => 0

/- HOL4: ∀a0 a1 a2 a3.
    final_event_size (Final_event a0 a1 a2 a3) =
    1 + (ffiname_size a0 + (list_size w2n a1 + (list_size w2n a2 + ffi_outcome_size a3))) -/
def final_event_size : final_event → Nat
  | .Final_event a0 a1 a2 a3 => 1 + (ffiname_size a0 + (list_size BitVec.toNat a1 + (list_size BitVec.toNat a2 + ffi_outcome_size a3)))

end ffi

namespace semanticPrimitives

/- HOL4: abort_size Rtype_error = 0 ∧ abort_size Rtimeout_error = 0 ∧ ∀a0. abort_size (Rffi_error a0) = 1 + final_event_size a0 -/
def abort_size : abort → Nat
  | .Rtype_error => 0
  | .Rtimeout_error => 0
  | .Rffi_error a0 => 1 + final_event_size a0

end semanticPrimitives

namespace ast

/- HOL4: (∀a0 a1 a2. dec_size (Dlet a0 a1 a2) = 1 + (locs_size a0 + (pat_size a1 + exp_size a2))) ∧
  (∀a0 a1.
     dec_size (Dletrec a0 a1) =
     1 + (locs_size a0 + list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1)) ∧
  (∀a0 a1.
     dec_size (Dtype a0 a1) =
     1 +
     (locs_size a0 +
      list_size
        (pair_size (list_size mlstring_size)
           (pair_size mlstring_size (list_size (pair_size mlstring_size (list_size ast_t_size))))) a1)) ∧
  (∀a0 a1 a2 a3.
     dec_size (Dtabbrev a0 a1 a2 a3) =
     1 + (locs_size a0 + (list_size mlstring_size a1 + (mlstring_size a2 + ast_t_size a3)))) ∧
  (∀a0 a1 a2. dec_size (Dexn a0 a1 a2) = 1 + (locs_size a0 + (mlstring_size a1 + list_size ast_t_size a2))) ∧
  (∀a0 a1. dec_size (Dmod a0 a1) = 1 + (mlstring_size a0 + list_size dec_size a1)) ∧
  (∀a0 a1. dec_size (Dlocal a0 a1) = 1 + (list_size dec_size a0 + list_size dec_size a1)) ∧
  (∀a0. dec_size (Denv a0) = 1 + mlstring_size a0) ∧
  ∀a0 a1. dec_size (Dopen a0 a1) = 1 + (locs_size a0 + list_size mlstring_size a1) -/
def dec_size : dec → Nat
  | .Dlet a0 a1 a2 => 1 + (locs_size a0 + (pat_size a1 + exp_size a2))
  | .Dletrec a0 a1 => 1 + (locs_size a0 + list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1)
  | .Dtype a0 a1 => 1 + (locs_size a0 + list_size (pair_size (list_size mlstring_size) (pair_size mlstring_size (list_size (pair_size mlstring_size (list_size ast_t_size))))) a1)
  | .Dtabbrev a0 a1 a2 a3 => 1 + (locs_size a0 + (list_size mlstring_size a1 + (mlstring_size a2 + ast_t_size a3)))
  | .Dexn a0 a1 a2 => 1 + (locs_size a0 + (mlstring_size a1 + list_size ast_t_size a2))
  | .Dmod a0 a1 => 1 + (mlstring_size a0 + (a1.map (fun x => 1 + dec_size x)).sum)
  | .Dlocal a0 a1 => 1 + ((a0.map (fun x => 1 + dec_size x)).sum + (a1.map (fun x => 1 + dec_size x)).sum)
  | .Denv a0 => 1 + mlstring_size a0
  | .Dopen a0 a1 => 1 + (locs_size a0 + list_size mlstring_size a1)

end ast

namespace semanticPrimitives

/- HOL4: ∀a0 a1 a2 a3 a4 a5.
    source_eval_state_size (source_eval_state a0 a1 a2 a3 a4 a5) =
    1 +
    (pair_size (λx. x) (pair_size (λx. x) (λx. x)) a1 +
     (bool_size a3 + (v_size a4 + list_size (pair_size (pair_size (λx. x) (λx. x)) v_size) a5))) -/
def source_eval_state_size : source_eval_state → Nat
  | ⟨a0, a1, a2, a3, a4, a5⟩ => 1 + (pair_size (fun x => x) (pair_size (fun x => x) (fun x => x)) a1 + (bool_size a3 + (v_size a4 + list_size (pair_size (pair_size (fun x => x) (fun x => x)) v_size) a5)))

/- HOL4: ∀f0 a0 a1 a2 a3 a4 a5 a6 a7.
    state_size f0 (state a0 a1 a2 a3 a4 a5 a6 a7) =
    1 +
    (a0 +
     (list_size (store_v_size v_size) a1 + (ffi_state_size f0 a2 + (a3 + (a4 + option_size source_eval_state_size a5))))) -/
def state_size (f0 : φ → Nat) : state φ → Nat
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ => 1 + (a0 + (list_size (store_v_size v_size) a1 + (ffi_state_size f0 a2 + (a3 + (a4 + option_size source_eval_state_size a5)))))

end semanticPrimitives
