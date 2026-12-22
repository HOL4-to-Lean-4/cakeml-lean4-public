import CakeML.Characteristic.Cf

noncomputable section
open Classical
namespace xcf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfApp cfStore cfNormalise


/- HOL4: Definition STOP_def:
  STOP x y = y -/
def STOP {α β : Type} (_ : α) (y : β) := y

/- HOL4: cf p x env H Q = cf p x (STOP STOP env) (STOP STOP H) (STOP STOP Q) -/
theorem cf_STOP_thm {φ β γ δ ε ζ η : Type} (p : ffi_proj φ) (x : exp) (env : sem_env v)
    (H : hprop) (Q : res → hprop) :
    cf p x env H Q ↔ cf p x (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q) := by
  rfl

/- HOL4: cf p x = \env H Q. cf p x (STOP STOP env) (STOP STOP H) (STOP STOP Q) -/
theorem cf_STOP {φ β γ δ ε ζ η : Type} (p : ffi_proj φ) (x : exp) :
    cf p x = (fun env H Q => cf p x (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) := by
  rfl

/- HOL4: cf p (Lit l) = cf_lit l ∧ cf p (Con opt args) = cf_con opt args ∧ cf p (Var name) = cf_var name ∧
  cf p (Let opt e1 e2) =
  (if is_bound_Fun opt e1 then
     case Fun_body e1 of
       NONE => cf_bottom
     | SOME body =>
       cf_fun p (THE opt) (Fun_params e1) (λenv H Q. cf p body (STOP STOP env) (STOP STOP H) (STOP STOP Q))
         (λenv H Q. cf p e2 (STOP STOP env) (STOP STOP H) (STOP STOP Q))
   else
     cf_let opt (λenv H Q. cf p e1 (STOP STOP env) (STOP STOP H) (STOP STOP Q))
       (λenv H Q. cf p e2 (STOP STOP env) (STOP STOP H) (STOP STOP Q))) ∧
  cf p (Letrec funs e) =
  cf_fun_rec p
    (MAP (λx. (x,(λenv H Q. cf p (SND (SND x)) (STOP STOP env) (STOP STOP H) (STOP STOP Q)))) (letrec_pull_params funs))
    (λenv H Q. cf p e (STOP STOP env) (STOP STOP H) (STOP STOP Q)) ∧
  cf p (App op args) =
  (case op of
     Arith arith BoolT => cf_bottom
   | Arith arith IntT =>
     (case args of
        [] => cf_bottom
      | [x1] => cf_bottom
      | [x1; x2] => cf_arith arith x1 x2
      | x1::x2::v10::v11 => cf_bottom)
   | Arith arith CharT => cf_bottom
   | Arith arith StrT => cf_bottom
   | Arith arith (WordT v36) => cf_bottom
   | Arith arith Float64T => cf_bottom
   | UnsafeIndexArith v27 => cf_bottom
   | UnsafeIndexTest v28 => cf_bottom
   | FromTo v29 BoolT => cf_bottom
   | FromTo BoolT IntT => cf_bottom
   | FromTo IntT IntT => cf_bottom
   | FromTo CharT IntT => cf_bottom
   | FromTo StrT IntT => cf_bottom
   | FromTo (WordT W8) IntT => (case args of [] => cf_bottom | [w] => cf_wordToInt_W8 w | w::v6::v7 => cf_bottom)
   | FromTo (WordT W64) IntT => (case args of [] => cf_bottom | [w] => cf_wordToInt_W64 w | w::v6::v7 => cf_bottom)
   | FromTo Float64T IntT => cf_bottom
   | FromTo v29 CharT => cf_bottom
   | FromTo v29 StrT => cf_bottom
   | FromTo BoolT (WordT v38) => cf_bottom
   | FromTo IntT (WordT W8) => (case args of [] => cf_bottom | [i] => cf_wordFromInt_W8 i | i::v6::v7 => cf_bottom)
   | FromTo IntT (WordT W64) => (case args of [] => cf_bottom | [i] => cf_wordFromInt_W64 i | i::v6::v7 => cf_bottom)
   | FromTo CharT (WordT v38) => cf_bottom
   | FromTo StrT (WordT v38) => cf_bottom
   | FromTo (WordT v42) (WordT v38) => cf_bottom
   | FromTo Float64T (WordT W8) => cf_bottom
   | FromTo Float64T (WordT W64) => (case args of [] => cf_bottom | [w] => cf_fptoword w | w::v6::v7 => cf_bottom)
   | FromTo BoolT Float64T => cf_bottom
   | FromTo IntT Float64T => cf_bottom
   | FromTo CharT Float64T => cf_bottom
   | FromTo StrT Float64T => cf_bottom
   | FromTo (WordT W8) Float64T => cf_bottom
   | FromTo (WordT W64) Float64T => (case args of [] => cf_bottom | [w] => cf_fpfromword w | w::v6::v7 => cf_bottom)
   | FromTo Float64T Float64T => cf_bottom
   | Equality =>
     (case args of [] => cf_bottom | [x1] => cf_bottom | [x1; x2] => cf_equality x1 x2 | x1::x2::v10::v11 => cf_bottom)
   | PolyCompare => cf_bottom
   | PtrEq =>
     (case args of [] => cf_bottom | [x1] => cf_bottom | [x1; x2] => cf_ptr_eq x1 x2 | x1::x2::v10::v11 => cf_bottom)
   | Test v31 BoolT => cf_bottom
   | Test Equal IntT => cf_bottom
   | Test (Compare cmp) IntT =>
     (case args of
        [] => cf_bottom
      | [x1] => cf_bottom
      | [x1; x2] => cf_int_cmp cmp x1 x2
      | x1::x2::v10::v11 => cf_bottom)
   | Test (AltCompare v50) IntT => cf_bottom
   | Test v31 CharT => cf_bottom
   | Test v31 StrT => cf_bottom
   | Test v31 (WordT v46) => cf_bottom
   | Test v31 Float64T => cf_bottom
   | Opapp => (case dest_opapp (App op args) of NONE => cf_bottom | SOME (f,xs) => cf_app p f xs)
   | Opassign =>
     (case args of [] => cf_bottom | [r] => cf_bottom | [r; x] => cf_assign r x | r::x::v10::v11 => cf_bottom)
   | Opref => (case args of [] => cf_bottom | [x] => cf_ref x | x::v6::v7 => cf_bottom)
   | Opderef => (case args of [] => cf_bottom | [r] => cf_deref r | r::v6::v7 => cf_bottom)
   | Aw8alloc =>
     (case args of [] => cf_bottom | [n] => cf_bottom | [n; w] => cf_aw8alloc n w | n::w::v10::v11 => cf_bottom)
   | Aw8sub => (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_aw8sub l n | l::n::v10::v11 => cf_bottom)
   | Aw8length => (case args of [] => cf_bottom | [l] => cf_aw8length l | l::v6::v7 => cf_bottom)
   | Aw8ScanEq => cf_bottom
   | Aw8ScanNeq => cf_bottom
   | Aw8update =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; w] => cf_aw8update l n w
      | l::n::w::v14::v15 => cf_bottom)
   | Aw8subBit =>
     (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_aw8subbit l n | l::n::v10::v11 => cf_bottom)
   | Aw8updateBit =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; b] => cf_aw8updatebit l n b
      | l::n::b::v14::v15 => cf_bottom)
   | CopyStrStr => cf_bottom
   | CopyStrAw8 =>
     (case args of
        [] => cf_bottom
      | [s] => cf_bottom
      | [s; so] => cf_bottom
      | [s; so; l] => cf_bottom
      | [s; so; l; d] => cf_bottom
      | [s; so; l; d; do'] => cf_copystraw8 s so l d do'
      | s::so::l::d::do'::v22::v23 => cf_bottom)
   | CopyAw8Str =>
     (case args of
        [] => cf_bottom
      | [s] => cf_bottom
      | [s; so] => cf_bottom
      | [s; so; l] => cf_copyaw8str s so l
      | s::so::l::v14::v15 => cf_bottom)
   | CopyAw8Aw8 =>
     (case args of
        [] => cf_bottom
      | [s] => cf_bottom
      | [s; so] => cf_bottom
      | [s; so; l] => cf_bottom
      | [s; so; l; d] => cf_bottom
      | [s; so; l; d; do'] => cf_copyaw8aw8 s so l d do'
      | s::so::l::d::do'::v22::v23 => cf_bottom)
   | CopyVecVec => cf_bottom
   | CopyVecArr => cf_bottom
   | CopyArrVec => cf_bottom
   | CopyArrArr => cf_bottom
   | XorAw8Str_unsafe =>
     (case args of [] => cf_bottom | [d] => cf_bottom | [d; s] => cf_xoraw8str s d | d::s::v10::v11 => cf_bottom)
   | Implode => cf_bottom
   | Explode => cf_bottom
   | Strsub => cf_bottom
   | Strlen => cf_bottom
   | StrScanEq => cf_bottom
   | StrScanNeq => cf_bottom
   | Strcat => cf_bottom
   | VfromList => cf_bottom
   | Vsub => cf_bottom
   | Vlength => cf_bottom
   | Aalloc => (case args of [] => cf_bottom | [n] => cf_bottom | [n; v] => cf_aalloc n v | n::v::v11::v12 => cf_bottom)
   | AallocEmpty => (case args of [] => cf_bottom | [u] => cf_aalloc_empty u | u::v6::v7 => cf_bottom)
   | AallocFixed => cf_bottom
   | Asub => (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_asub l n | l::n::v10::v11 => cf_bottom)
   | Alength => (case args of [] => cf_bottom | [l] => cf_alength l | l::v6::v7 => cf_bottom)
   | Aupdate =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; v] => cf_aupdate l n v
      | l::n::v::v15::v16 => cf_bottom)
   | Strsub_unsafe => cf_bottom
   | Vsub_unsafe => cf_bottom
   | Asub_unsafe =>
     (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_asub l n | l::n::v10::v11 => cf_bottom)
   | Aupdate_unsafe =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; v] => cf_aupdate l n v
      | l::n::v::v15::v16 => cf_bottom)
   | Aw8sub_unsafe =>
     (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_aw8sub l n | l::n::v10::v11 => cf_bottom)
   | Aw8update_unsafe =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; w] => cf_aw8update l n w
      | l::n::w::v14::v15 => cf_bottom)
   | Aw8subBit_unsafe =>
     (case args of [] => cf_bottom | [l] => cf_bottom | [l; n] => cf_aw8subbit l n | l::n::v10::v11 => cf_bottom)
   | Aw8updateBit_unsafe =>
     (case args of
        [] => cf_bottom
      | [l] => cf_bottom
      | [l; n] => cf_bottom
      | [l; n; b] => cf_aw8updatebit l n b
      | l::n::b::v14::v15 => cf_bottom)
   | ThunkOp v33 => cf_bottom
   | ListAppend => cf_bottom
   | ConfigGC => cf_bottom
   | FFI ffi_index =>
     (case args of [] => cf_bottom | [c] => cf_bottom | [c; w] => cf_ffi ffi_index c w | c::w::v10::v11 => cf_bottom)
   | Eval => cf_bottom
   | Env_id => cf_bottom) ∧
  cf p (Log lop e1 e2) = cf_log lop e1 (λenv H Q. cf p e2 (STOP STOP env) (STOP STOP H) (STOP STOP Q)) ∧
  cf p (If cond e1 e2) =
  cf_if cond (λenv H Q. cf p e1 (STOP STOP env) (STOP STOP H) (STOP STOP Q))
    (λenv H Q. cf p e2 (STOP STOP env) (STOP STOP H) (STOP STOP Q)) ∧
  cf p (Mat e branches) =
  cf_match e (MAP (λb. (FST b,(λenv H Q. cf p (SND b) (STOP STOP env) (STOP STOP H) (STOP STOP Q)))) branches) ∧
  cf p (Raise e) = cf_raise e ∧
  cf p (Handle e branches) =
  cf_handle (λenv H Q. cf p e (STOP STOP env) (STOP STOP H) (STOP STOP Q))
    (MAP (λb. (FST b,(λenv H Q. cf p (SND b) (STOP STOP env) (STOP STOP H) (STOP STOP Q)))) branches) ∧
  cf p (Lannot e v0) = (λenv H Q. cf p e (STOP STOP env) (STOP STOP H) (STOP STOP Q)) ∧
  cf p (Tannot e v1) = (λenv H Q. cf p e (STOP STOP env) (STOP STOP H) (STOP STOP Q)) ∧
  cf v2 (Fun v34 v35) = cf_bottom ∧ cf v2 (Open v62 v63) = cf_bottom ∧ cf v2 (Assert v64 v65) = cf_bottom -/
theorem cf_STOP_rewrite {φ β γ δ ε ζ η : Type} (p : ffi_proj φ) (l : ast.lit)
    (ctor : Option («namespace».id modN conN)) (args : List exp) (name : «namespace».id modN varN)
    (opt : Option varN) (e1 e2 : exp) (funs : List (varN × varN × exp)) (e : exp)
    (op : ast.op) (lop : ast.lop) (cond : exp) (branches : List (pat × exp))
    (v0 : ast.locs) (v1 : ast_t) (v2 : ffi_proj φ) (v34 : varN) (v35 : exp)
    (v62 : List modN) (v63 v64 : exp) (v65 : shape_assert) :
    cf p (Lit l) = cf_lit l ∧
    cf p (Con ctor args) = cf_con ctor args ∧
    cf p (Ident name) = cf_var name ∧
    cf p (Let opt e1 e2) =
      (if is_bound_Fun opt e1 then
         match Fun_body e1 with
         | none => cf_bottom
         | some body => cf_fun p (THE opt) (Fun_params e1)
             (fun env H Q => cf p body (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))
             (fun env H Q => cf p e2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))
       else cf_let opt
         (fun env H Q => cf p e1 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))
         (fun env H Q => cf p e2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))) ∧
    cf p (Letrec funs e) =
      cf_fun_rec p (MAP (fun x =>
        (x, (fun env H Q => cf p x.2.2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))))
        (letrec_pull_params funs))
        (fun env H Q => cf p e (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) ∧
    cf p (App op args) =
      (match op, args with
      | .Arith a IntT, [x1, x2] => cf_arith a x1 x2
      | .Test (Compare cmp) IntT, [x1, x2] => cf_int_cmp cmp x1 x2
      | .PtrEq, [x1, x2] => cf_ptr_eq x1 x2
      | .Equality, [x1, x2] => cf_equality x1 x2
      | .Opref, [x] => cf_ref x
      | .Opassign, [r, x] => cf_assign r x
      | .Opderef, [r] => cf_deref r
      | .Aalloc, [n, v] => cf_aalloc n v
      | .AallocEmpty, [u] => cf_aalloc_empty u
      | .Asub, [l, n] => cf_asub l n
      | .Asub_unsafe, [l, n] => cf_asub l n
      | .Alength, [l] => cf_alength l
      | .Aupdate, [l, n, v] => cf_aupdate l n v
      | .Aupdate_unsafe, [l, n, v] => cf_aupdate l n v
      | .Aw8alloc, [n, w] => cf_aw8alloc n w
      | .Aw8sub, [l, n] => cf_aw8sub l n
      | .Aw8sub_unsafe, [l, n] => cf_aw8sub l n
      | .Aw8subBit, [l, n] => cf_aw8subbit l n
      | .Aw8subBit_unsafe, [l, n] => cf_aw8subbit l n
      | .Aw8length, [l] => cf_aw8length l
      | .Aw8update, [l, n, w] => cf_aw8update l n w
      | .Aw8update_unsafe, [l, n, w] => cf_aw8update l n w
      | .Aw8updateBit, [l, n, b] => cf_aw8updatebit l n b
      | .Aw8updateBit_unsafe, [l, n, b] => cf_aw8updatebit l n b
      | .CopyAw8Aw8, [s, so, l, d, do'] => cf_copyaw8aw8 s so l d do'
      | .CopyStrAw8, [s, so, l, d, do'] => cf_copystraw8 s so l d do'
      | .CopyAw8Str, [s, so, l] => cf_copyaw8str s so l
      | .XorAw8Str_unsafe, [d, s] => cf_xoraw8str s d
      | .FromTo IntT (WordT W8), [i] => cf_wordFromInt_W8 i
      | .FromTo IntT (WordT W64), [i] => cf_wordFromInt_W64 i
      | .FromTo (WordT W8) IntT, [w] => cf_wordToInt_W8 w
      | .FromTo (WordT W64) IntT, [w] => cf_wordToInt_W64 w
      | .FFI ffi_index, [c,w] => cf_ffi ffi_index c w
      | .FromTo (WordT W64) Float64T, [w] => cf_fpfromword w
      | .FromTo Float64T (WordT W64), [w] => cf_fptoword w
      | .Opapp, _ => match dest_opapp (App op args) with
        | some (f,ys) => cf_app p f ys
        | none => cf_bottom
      | _, _ => cf_bottom) ∧
    cf p (Log lop e1 e2) = cf_log lop e1
      (fun env H Q => cf p e2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) ∧
    cf p (If cond e1 e2) = cf_if cond
      (fun env H Q => cf p e1 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))
      (fun env H Q => cf p e2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) ∧
    cf p (Mat e branches) = cf_match e (MAP (fun b =>
      (b.1, (fun env H Q => cf p b.2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)))) branches) ∧
    cf p (Raise e) = cf_raise e ∧
    cf p (Handle e branches) = cf_handle
      (fun env H Q => cf p e (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q))
      (MAP (fun b =>
        (b.1, (fun env H Q => cf p b.2 (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)))) branches) ∧
    cf p (Lannot e v0) = (fun env H Q => cf p e (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) ∧
    cf p (Tannot e v1) = (fun env H Q => cf p e (STOP (@STOP β γ) env) (STOP (@STOP δ ε) H) (STOP (@STOP ζ η) Q)) ∧
    cf v2 (Fun v34 v35) = cf_bottom ∧
    cf v2 (Open v62 v63) = cf_bottom ∧
    cf v2 (Assert v64 v65) = cf_bottom := by
  repeat' apply And.intro
  all_goals rw [cf.eq_def]
  all_goals try rfl
  · simp only [STOP]
    split <;> try rfl
    cases Fun_body e1 <;> rfl
  · exact congrArg (fun t => cf_fun_rec p t (cf p e))
      (@List.attach_map_val _ _ (letrec_pull_params funs) (fun x : Group => (x,cf p x.2.2)))

end xcf
