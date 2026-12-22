-- Translation of CakeML `basis/UnsafeProofScript.sml` (milestone 7).
import CakeML.Basis.UnsafeProg
import CakeML.Characteristic.CfMain

noncomputable section
open Classical
namespace UnsafeProof
open HOL mlstring semanticPrimitives cfHeapsBase cfStore set_sep
variable {φ : Type}

section SpecificationTheorems
set_option autoImplicit false
open «namespace» cfApp evaluate UnsafeProg
open ml_translator hiding Eq And
open Word8Prog (WORD8)
variable {α β γ : Type}

/- HOL4: !a av n nv.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) Unsafe_sub_v [av; nv]
       (ARRAY av a) (POSTv v. cond (v = EL n a) * ARRAY av a) -/
theorem unsafe_array_sub_spec (p : ffi_proj φ) : ∀ (a : List v) av n nv,
    NUM n nv ∧ n < a.length →
    app p Unsafe_sub_v [av, nv] (ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (u = EL n a)) (ARRAY av a)) := by
  rintro a av n nv ⟨hn,lt⟩
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y"] (ml_prog.merge_env ml_prog.empty_env
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Asub_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,by simp [cast]⟩,hh⟩

/- HOL4: !a av n nv v.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) Unsafe_update_v
       [av; nv; v]
       (ARRAY av a)
       (POSTv uv. cond (UNIT_TYPE () uv) * ARRAY av (LUPDATE v n a)) -/
theorem unsafe_array_update_spec (p : ffi_proj φ) : ∀ (a : List v) av n nv x,
    NUM n nv ∧ n < a.length →
    app p Unsafe_update_v [av, nv, x] (ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (ARRAY av (LUPDATE x n a))) := by
  rintro a av n nv x ⟨hn,lt⟩
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y",mlit "z"] (ml_prog.merge_env UnsafeProg_env
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Aupdate_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), x, ?_, ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · rintro h ⟨e,k,hk,he,ha⟩
    change e = EMPTY at he
    subst e
    rw [SPLIT_emp1] at hk
    subst k
    rw [cast] at ha
    exact ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,ha⟩

/- HOL4: !a av n nv.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) Unsafe_w8sub_v [av; nv]
       (W8ARRAY av a) (POSTv v. cond (WORD (EL n a) v) * W8ARRAY av a) -/
theorem w8array_sub_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv,
    NUM n nv ∧ n < a.length →
    app p Unsafe_w8sub_v [av, nv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (WORD8 (EL n a) u)) (W8ARRAY av a)) := by
  rintro a av n nv ⟨hn,lt⟩
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y"] (ml_prog.merge_env UnsafeProg_env_0
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Aw8sub_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,by rw [cast,WORD8,_root_.Aux.M5PartA.word8Eq]⟩,hh⟩

/- HOL4: !a av n nv w wv.
     NUM n nv /\ n < LENGTH a /\ WORD w wv ==>
     app (p:'ffi ffi_proj) Unsafe_w8update_v
       [av; nv; wv]
       (W8ARRAY av a)
       (POSTv v. cond (UNIT_TYPE () v) * W8ARRAY av (LUPDATE w n a)) -/
theorem w8array_update_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv w wv,
    NUM n nv ∧ n < a.length ∧ WORD8 w wv →
    app p Unsafe_w8update_v [av, nv, wv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (W8ARRAY av (LUPDATE w n a))) := by
  rintro a av n nv w t ⟨hn,lt,hx⟩
  rw [WORD8,_root_.Aux.M5PartA.word8Eq] at hx
  subst t
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y",mlit "z"] (ml_prog.merge_env UnsafeProg_env_1
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Aw8update_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), w, ?_, ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · rintro h ⟨e,k,hk,he,ha⟩
    change e = EMPTY at he
    subst e
    rw [SPLIT_emp1] at hk
    subst k
    rw [cast] at ha
    exact ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,ha⟩

/- HOL4: !a av n nv.
     NUM n nv /\ n < 8 * LENGTH a ==>
     app (p:'ffi ffi_proj) Unsafe_w8subBit_v [av; nv]
       (W8ARRAY av a)
       (POSTv v. cond (BOOL ((EL (n DIV 8) a) ' (n MOD 8)) v) * W8ARRAY av a) -/
theorem w8array_subBit_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv,
    NUM n nv ∧ n < 8 * a.length →
    app p Unsafe_w8subBit_v [av, nv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (BOOL (fcp_index (EL (n / 8) a) (n % 8)) u)) (W8ARRAY av a)) := by
  rintro a av n nv ⟨hn,lt⟩
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y"] (ml_prog.merge_env UnsafeProg_env_2
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Aw8subBit_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,by rw [cast]; rfl⟩,hh⟩

/- HOL4: !a av n nv b bv.
     NUM n nv /\ n < 8 * LENGTH a /\ BOOL b bv ==>
     app (p:'ffi ffi_proj) Unsafe_w8updateBit_v
       [av; nv; bv]
       (W8ARRAY av a)
       (POSTv v. cond (UNIT_TYPE () v) *
                 W8ARRAY av (LUPDATE (((n MOD 8) :+ b) (EL (n DIV 8) a))
                                     (n DIV 8) a)) -/
theorem w8array_updateBit_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv b bv,
    NUM n nv ∧ n < 8 * a.length ∧ BOOL b bv →
    app p Unsafe_w8updateBit_v [av, nv, bv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (W8ARRAY av (LUPDATE (FCP_UPDATE (n % 8) b (EL (n / 8) a)) (n / 8) a))) := by
  rintro a av n nv b t ⟨hn,lt,hx⟩
  unfold BOOL BOOL_v at hx
  subst t
  unfold NUM at hn
  subst nv
  have cast : Num (↑n : Int) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (↑n : Int) = ↑k)
      ⟨n,rfl⟩)).symm
  refine cf.app_of_cf p [mlit "x",mlit "y",mlit "z"] (ml_prog.merge_env UnsafeProg_env_3
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.Aw8updateBit_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨av, (n : Int), b, ?_, ?_, ?_, a, emp, by omega, ?_, ?_, ?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · simpa [cast] using lt
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · rintro h ⟨e,k,hk,he,ha⟩
    change e = EMPTY at he
    subst e
    rw [SPLIT_emp1] at hk
    subst k
    rw [cast] at ha
    exact ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,ha⟩

/- HOL4: !bs av n nv.
     NUM n nv /\ n < LENGTH bs ==>
     app (p:'ffi ffi_proj) Unsafe_w8subBit_v [av; nv]
       (BITARRAY av bs) (POSTv v. cond (BOOL (EL n bs) v) * BITARRAY av bs) -/
theorem bitarray_subBit_spec (p : ffi_proj φ) : ∀ (bs : List Prop) av n nv,
    NUM n nv ∧ n < bs.length →
    app p Unsafe_w8subBit_v [av, nv] (BITARRAY av bs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (EL n bs) u)) (BITARRAY av bs)) := by
  rintro bs av n nv ⟨hn,lt⟩
  rw [app]
  rintro h k st sp ⟨ws,j,e,spl,hj,he,eq⟩
  change e = EMPTY at he
  subst e
  rw [SPLIT_emp2] at spl
  subst j
  change bs = bytes_to_bits ws at eq
  subst bs
  have bound : n < 8 * ws.length := by
    change n < LENGTH (bytes_to_bits ws) at lt
    rw [LENGTH_bytes_to_bits] at lt
    exact lt
  rw [EL_bytes_to_bits ws n bound]
  have orig := w8array_subBit_spec p ws av n nv ⟨hn,bound⟩
  refine app_weaken p _ _ _ _ _ orig ?_ h k st sp hj
  intro r m hm
  cases r with
  | Val v =>
    obtain ⟨u,t,hs,hu,ht⟩ := hm
    exact ⟨u,t,hs,hu,_,t,EMPTY,(SPLIT_emp2 _ _).mpr rfl,ht,rfl,rfl⟩
  | _ => exact hm

/- HOL4: !bs av n nv b bv.
     NUM n nv /\ n < LENGTH bs /\ BOOL b bv ==>
     app (p:'ffi ffi_proj) Unsafe_w8updateBit_v
       [av; nv; bv]
       (BITARRAY av bs)
       (POSTv v. cond (UNIT_TYPE () v) * BITARRAY av (LUPDATE b n bs)) -/
theorem bitarray_updateBit_spec (p : ffi_proj φ) : ∀ (bs : List Prop) av n nv b bv,
    NUM n nv ∧ n < bs.length ∧ BOOL b bv →
    app p Unsafe_w8updateBit_v [av, nv, bv] (BITARRAY av bs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (BITARRAY av (LUPDATE b n bs))) := by
  rintro bs av n nv b bv ⟨hn,lt,hb⟩
  rw [app]
  rintro h k st sp ⟨ws,j,e,spl,hj,he,eq⟩
  change e = EMPTY at he
  subst e
  rw [SPLIT_emp2] at spl
  subst j
  change bs = bytes_to_bits ws at eq
  subst bs
  have bound : n < 8 * ws.length := by
    change n < LENGTH (bytes_to_bits ws) at lt
    rw [LENGTH_bytes_to_bits] at lt
    exact lt
  rw [LUPDATE_bytes_to_bits ws n b bound]
  have orig := w8array_updateBit_spec p ws av n nv b bv ⟨hn,bound,hb⟩
  refine app_weaken p _ _ _ _ _ orig ?_ h k st sp hj
  intro r m hm
  cases r with
  | Val v =>
    obtain ⟨u,t,hs,hu,ht⟩ := hm
    exact ⟨u,t,hs,hu,_,t,EMPTY,(SPLIT_emp2 _ _).mpr rfl,ht,rfl,rfl⟩
  | _ => exact hm

/- HOL4: !s sv n nv xor_res a.
     STRING_TYPE s sv /\ LENGTH (explode s) ≤ LENGTH a ==>
     app (p:'ffi ffi_proj) Unsafe_w8xor_str_v [av; sv]
       (W8ARRAY av a)
       (POSTv v. cond (UNIT_TYPE () v) *
         W8ARRAY av (THE (xor_bytes (MAP (n2w o ORD) (explode s)) a))) -/
theorem w8xor_str_spec (p : ffi_proj φ) (av : v) :
    ∀ s sv (_n : α) (_nv : β) (_xor_res : γ) (a : List word8),
      STRING_TYPE s sv ∧ (explode s).length ≤ a.length →
      app p Unsafe_w8xor_str_v [av, sv] (W8ARRAY av a)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
          (W8ARRAY av (THE (xor_bytes (MAP (n2w ∘ ORD) (explode s)) a)))) := by
  rintro s sv _ _ _ a ⟨hs,le⟩
  unfold STRING_TYPE at hs
  subst sv
  refine cf.app_of_cf p [mlit "x",mlit "y"] (ml_prog.merge_env UnsafeProg_env_4
    (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env))
    (ast.App ast.XorAw8Str_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])
    _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨s,av,?_,?_,a,emp,?_,?_,?_⟩
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · exact (_root_.Aux.M7PartC.lookup _ _).trans rfl
  · rw [← LENGTH_explode]; exact le
  · exact fun h hh => ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,rfl,hh⟩
  · rintro h ⟨e,k,hk,he,ha⟩
    change e = EMPTY at he
    subst e
    rw [SPLIT_emp1] at hk
    subst k
    exact ⟨EMPTY,h,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,ha⟩

/- HOL4: app (p:'ffi ffi_proj)
    (Closure (env with v := nsBind x xv env.v) y body) (yv::ys) H Q ==>
  app p (Closure env x (Fun y body)) (xv::yv::ys) H Q -/
theorem unsafe_arith_curry (p : ffi_proj φ) (env : sem_env v) (x y : ast.varN) (xv yv : v)
    (body : ast.exp) (ys : List v) (H : hprop) (Q : res → hprop) :
    app p (Closure {env with v := nsBind x xv env.v} y body) (yv :: ys) H Q →
    app p (Closure env x (ast.Fun y body)) (xv :: yv :: ys) H Q := by
  intro h
  rw [app]
  intro i k st sp hi
  let e := {env with v := nsBind x xv env.v}
  refine ⟨e, ast.Fun y body, Val (Closure e y body), i, EMPTY, st2heap p st,
    SPLIT3_of_SPLIT_emp3 _ _ _ sp, rfl, ?_, ?_⟩
  · exact ⟨H, i, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hi, rfl, h⟩
  · exact ⟨0, {st with clock := 0}, evaluate_def.2.2.2.2.2.2.2.1 _ _ _ _, rfl, rfl, rfl⟩

/- HOL4: (!st h_i h_k.
    SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
    evaluate (st with clock := 0)
      (env with v := nsBind parameter arg env.v) [body] =
      (st with clock := 0,Rval [result])) ==>
  app (p:'ffi ffi_proj) (Closure env parameter body) [arg]
    H (POSTv v. &(v = result) * H) -/
theorem unsafe_arith_apply (p : ffi_proj φ) (env : sem_env v) (parameter : ast.varN)
    (arg result : v) (body : ast.exp) (H : hprop) :
    (∀ (st : state φ) h_i h_k, SPLIT (st2heap p st) (h_i, h_k) → H h_i →
      evaluate {st with clock := 0} {env with v := nsBind parameter arg env.v} [body] =
        ({st with clock := 0}, Rval [result])) →
    app p (Closure env parameter body) [arg] H
      (POSTv fun u => STAR (set_sep.cond (u = result)) H) := by
  intro h
  rw [app]
  intro i k st sp hi
  refine ⟨{env with v := nsBind parameter arg env.v}, body, Val result, i, EMPTY, st2heap p st,
    SPLIT3_of_SPLIT_emp3 _ _ _ sp, rfl, ?_, ?_⟩
  · exact ⟨EMPTY, i, (SPLIT_emp1 _ _).mpr rfl, ⟨rfl,rfl⟩, hi⟩
  · exact ⟨0, {st with clock := 0}, h st i k sp hi, rfl, rfl, rfl⟩

/- HOL4: oper ≠ Opapp /\ oper ≠ ThunkOp ForceThunk /\ oper ≠ Eval /\ oper ≠ PtrEq /\
  (!st h_i h_k.
    SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
    do_app (st.refs,st.ffi) oper [x;y] =
      SOME ((st.refs,st.ffi),Rval result)) ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y»
      (App oper [Var (Short «x»); Var (Short «y»)]))) [x;y]
    H (POSTv v. &(v = result) * H) -/
theorem unsafe_arith_app2 (p : ffi_proj φ) (env : sem_env v) (oper : ast.op) (x y result : v) (H : hprop) :
    oper ≠ ast.Opapp ∧ oper ≠ ast.ThunkOp ast.ForceThunk ∧ oper ≠ ast.Eval ∧ oper ≠ ast.PtrEq ∧
    (∀ (st : state φ) h_i h_k, SPLIT (st2heap p st) (h_i, h_k) → H h_i →
      do_app (st.refs, st.ffi) oper [x, y] = some ((st.refs, st.ffi), Rval result)) →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y")
        (ast.App oper [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))) [x, y]
      H (POSTv fun u => STAR (set_sep.cond (u = result)) H) := by
  rintro ⟨ha,hb,hc,hd,op⟩
  apply unsafe_arith_curry
  apply unsafe_arith_apply
  intro st i k sp hi
  have hop := op st i k sp hi
  have appEq := evaluate_def (φ := φ) |>.2.2.2.2.2.2.2.2.1
  have varEq := evaluate_def (φ := φ) |>.2.2.2.2.2.2.1
  have seqEq := evaluate_def (φ := φ) |>.2.1
  have xy : mlit "x" ≠ mlit "y" := by
      intro e
      have eq := congrArg (fun s => ORD (strsub s 0)) e
      exact (by decide : (120 : Nat) ≠ 121) eq
  have yx := Ne.symm xy
  cases env with
  | mk vs cs =>
    cases vs
    rw [appEq]
    simp [REVERSE, seqEq, varEq, nsBind, nsLookup, ALOOKUP, HD, list_result, xy, yx, ha, hb, hc, hd, hop]

/- HOL4: oper ≠ Opapp /\ oper ≠ ThunkOp ForceThunk /\ oper ≠ Eval /\ oper ≠ PtrEq /\
  (!st h_i h_k.
    SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
    do_app (st.refs,st.ffi) oper [x;y;witness] =
      SOME ((st.refs,st.ffi),Rval result)) ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y» (Fun «witness»
      (App oper [Var (Short «x»); Var (Short «y»);
                 Var (Short «witness»)])))) [x;y;witness]
    H (POSTv v. &(v = result) * H) -/
theorem unsafe_arith_app3 (p : ffi_proj φ) (env : sem_env v) (oper : ast.op) (x y witness result : v)
    (H : hprop) :
    oper ≠ ast.Opapp ∧ oper ≠ ast.ThunkOp ast.ForceThunk ∧ oper ≠ ast.Eval ∧ oper ≠ ast.PtrEq ∧
    (∀ (st : state φ) h_i h_k, SPLIT (st2heap p st) (h_i, h_k) → H h_i →
      do_app (st.refs, st.ffi) oper [x, y, witness] = some ((st.refs, st.ffi), Rval result)) →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness")
        (ast.App oper [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")),
          ast.Var (Short (mlit "witness"))])))) [x, y, witness]
      H (POSTv fun u => STAR (set_sep.cond (u = result)) H) := by
  rintro ⟨ha,hb,hc,hd,op⟩
  apply unsafe_arith_curry
  apply unsafe_arith_curry
  apply unsafe_arith_apply
  intro st i k sp hi
  have hop := op st i k sp hi
  have appEq := evaluate_def (φ := φ) |>.2.2.2.2.2.2.2.2.1
  have varEq := evaluate_def (φ := φ) |>.2.2.2.2.2.2.1
  have seqEq := evaluate_def (φ := φ) |>.2.1
  have xy : mlit "x" ≠ mlit "y" := by
      intro e
      have eq := congrArg (fun s => ORD (strsub s 0)) e
      exact (by decide : (120 : Nat) ≠ 121) eq
  have yx := Ne.symm xy
  have wx : mlit "witness" ≠ mlit "x" := by
      intro e
      have eq := congrArg (fun s => ORD (strsub s 0)) e
      exact (by decide : (119 : Nat) ≠ 120) eq
  have wy : mlit "witness" ≠ mlit "y" := by
      intro e
      have eq := congrArg (fun s => ORD (strsub s 0)) e
      exact (by decide : (119 : Nat) ≠ 121) eq
  cases env with
  | mk vs cs =>
    cases vs
    rw [appEq]
    simp [REVERSE, seqEq, varEq, nsBind, nsLookup, ALOOKUP, HD, list_result, xy, yx, wx, wy, Ne.symm wx, Ne.symm wy, ha, hb, hc, hd, hop]

end SpecificationTheorems

/- HOL4: Definition index_witness_heap_def:
  index_witness_heap (p:'ffi ffi_proj) H witness len <=>
    !st h_i h_k.
      SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
      index_witness_length st.refs witness = SOME len -/
def index_witness_heap (p : ffi_proj φ) (H : hprop) (witness : v) (len : Nat) : Prop :=
  ∀ (st : state φ) h_i h_k, SPLIT (st2heap p st) (h_i, h_k) → H h_i →
    index_witness_length st.refs witness = some len

section SpecificationTheorems
set_option autoImplicit false
open «namespace» cfApp UnsafeProg
open ml_translator hiding Eq And
variable {α : Type}

/- HOL4: VECTOR_TYPE a xs witness ==>
  index_witness_heap p emp witness (256 * length xs) -/
theorem index_witness_vector (p : ffi_proj φ) (a : α → v → Prop) (xs : regexp_compiler.vector α) (witness : v) :
    VECTOR_TYPE a xs witness →
    index_witness_heap p emp witness (256 * regexp_compiler.length xs) := by
  cases xs with
  | Vector l =>
    rw [VECTOR_TYPE]
    rintro ⟨vs,rfl,hlen,_⟩ st hi hk hs h
    rw [index_witness_length]
    simp [regexp_compiler.length, LENGTH, hlen]

/- HOL4: STRING_TYPE str witness ==>
  index_witness_heap p emp witness (32 * strlen str) -/
theorem index_witness_string (p : ffi_proj φ) (str : mlstring) (witness : v) :
    STRING_TYPE str witness →
    index_witness_heap p emp witness (32 * strlen str) := by
  intro h
  rw [show witness = Litv (ast.StrLit str) from h]
  intro st hi hk hs he
  rfl

/- HOL4: SPLIT (st2heap p st) ({Mem location value},h) ==>
  store_lookup location st.refs = SOME value -/
theorem witness_store_lookup (p : ffi_proj φ) (st : state φ) (location : Nat) (value : store_v v) (h : heap) :
    SPLIT (st2heap p st) (INSERT (Mem location value) EMPTY, h) →
    store_lookup location st.refs = some value := by
  intro hs
  have mem : Mem location value ∈ st2heap p st := by
    rw [← hs.1]
    exact Or.inl (Or.inl rfl)
  have hm : Mem location value ∈ store2heap st.refs :=
    Or.resolve_right mem (Mem_NOT_IN_ffi2heap _ _ _ _)
  rw [store_lookup, if_pos (store2heap_IN_LENGTH _ _ _ hm), store2heap_IN_EL _ _ _ hm]

/- HOL4: index_witness_heap p (ARRAY witness xs) witness (256 * LENGTH xs) -/
theorem index_witness_array (p : ffi_proj φ) (witness : v) (xs : List v) :
    index_witness_heap p (ARRAY witness xs) witness (256 * xs.length) := by
  intro st hi hk hs he
  obtain ⟨l, u, v, huv, ⟨hu, hw⟩, hv⟩ := he
  change u = EMPTY at hu
  change v = INSERT (Mem l (Varray xs)) EMPTY at hv
  subst u v
  have eq := (SPLIT_emp1 _ _).mp huv
  subst hi
  rw [hw, index_witness_length, witness_store_lookup _ _ _ _ _ hs]

/- HOL4: index_witness_heap p (W8ARRAY witness xs) witness (32 * LENGTH xs) -/
theorem index_witness_w8array (p : ffi_proj φ) (witness : v) (xs : List word8) :
    index_witness_heap p (W8ARRAY witness xs) witness (32 * xs.length) := by
  intro st hi hk hs he
  obtain ⟨l, u, v, huv, ⟨hu, hw⟩, hv⟩ := he
  change u = EMPTY at hu
  change v = INSERT (Mem l (W8array xs)) EMPTY at hv
  subst u v
  have eq := (SPLIT_emp1 _ _).mp huv
  subst hi
  rw [hw, index_witness_length, witness_store_lookup _ _ _ _ _ hs]

/- HOL4: index_in_bounds NONE x /\ index_in_bounds NONE y /\
  index_in_bounds NONE result /\
  do_arith arith IntT [Litv (IntLit x); Litv (IntLit y)] =
    SOME (INR (Litv (IntLit result))) ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y» (App (UnsafeIndexArith arith)
      [Var (Short «x»); Var (Short «y»)])))
    [Litv (IntLit x); Litv (IntLit y)]
    emp (POSTv v. &INT result v * emp) -/
theorem unsafe_index_arith_spec (p : ffi_proj φ) (env : sem_env v) (arith : ast.arith) (x y result : Int) :
    index_in_bounds none x ∧ index_in_bounds none y ∧
    index_in_bounds none result ∧
    do_arith arith ast.IntT [Litv (ast.IntLit x), Litv (ast.IntLit y)] =
      some (Sum.inr (Litv (ast.IntLit result))) →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith arith)
        [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])))
      [Litv (ast.IntLit x), Litv (ast.IntLit y)]
      emp (POSTv fun u => STAR (set_sep.cond (INT result u)) emp) := by
  rintro ⟨hx, hy, hr, op⟩
  refine unsafe_arith_app2 p env (ast.UnsafeIndexArith arith) (Litv (ast.IntLit x))
    (Litv (ast.IntLit y)) (Litv (ast.IntLit result)) emp ?_
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro st hi hk hs hh
  have res : do_unsafe_index_arith st.refs arith
      [Litv (ast.IntLit x), Litv (ast.IntLit y)] = some (Sum.inr (Litv (ast.IntLit result))) := by
    simp only [ do_unsafe_index_arith, unsafe_index_bound, hx, hy, hr, op, and_self, if_true]
  change (match do_unsafe_index_arith st.refs arith [Litv (ast.IntLit x), Litv (ast.IntLit y)] with
    | some (.inr r) => some ((st.refs, st.ffi), Rval r)
    | some (.inl ex) => some ((st.refs, st.ffi), Rerr (Rraise ex))
    | none => none) = _
  rw [res]
  <;> rfl

/- HOL4: index_in_bounds NONE x /\ index_in_bounds NONE y /\
  do_test test IntT (Litv (IntLit x)) (Litv (IntLit y)) = Eq_val result ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y» (App (UnsafeIndexTest test)
      [Var (Short «x»); Var (Short «y»)])))
    [Litv (IntLit x); Litv (IntLit y)]
    emp (POSTv v. &BOOL result v * emp) -/
theorem unsafe_index_test_spec (p : ffi_proj φ) (env : sem_env v) (test : ast.test) (x y : Int) (result : Prop) :
    index_in_bounds none x ∧ index_in_bounds none y ∧
    do_test test ast.IntT (Litv (ast.IntLit x)) (Litv (ast.IntLit y)) = Eq_val result →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest test)
        [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])))
      [Litv (ast.IntLit x), Litv (ast.IntLit y)]
      emp (POSTv fun u => STAR (set_sep.cond (BOOL result u)) emp) := by
  rintro ⟨hx, hy, op⟩
  refine unsafe_arith_app2 p env (ast.UnsafeIndexTest test) (Litv (ast.IntLit x))
    (Litv (ast.IntLit y)) (Boolv result) emp ?_
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro st hi hk hs hh
  have res : do_unsafe_index_test st.refs test
      [Litv (ast.IntLit x), Litv (ast.IntLit y)] = some result := by
    simp only [ do_unsafe_index_test, unsafe_index_bound, hx, hy, op, and_self, if_true]
  change (match do_unsafe_index_test st.refs test [Litv (ast.IntLit x), Litv (ast.IntLit y)] with
    | some r => some ((st.refs, st.ffi), Rval (Boolv r))
    | none => none) = _
  rw [res]
  <;> rfl

/- HOL4: index_witness_heap p H witness len ==>
  index_in_bounds (SOME len) x /\ index_in_bounds (SOME len) y /\
  index_in_bounds (SOME len) result /\
  do_arith arith IntT [Litv (IntLit x); Litv (IntLit y)] =
    SOME (INR (Litv (IntLit result))) ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y» (Fun «witness»
      (App (UnsafeIndexArith arith)
        [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))))
    [Litv (IntLit x); Litv (IntLit y); witness]
    H (POSTv v. &INT result v * H) -/
theorem unsafe_index_arith_witness_spec (p : ffi_proj φ) (H : hprop) (witness : v) (len : Nat)
    (env : sem_env v) (arith : ast.arith) (x y result : Int) :
    index_witness_heap p H witness len →
    index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
    index_in_bounds (some len) result ∧
    do_arith arith ast.IntT [Litv (ast.IntLit x), Litv (ast.IntLit y)] =
      some (Sum.inr (Litv (ast.IntLit result))) →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness")
        (ast.App (ast.UnsafeIndexArith arith)
          [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))]))))
      [Litv (ast.IntLit x), Litv (ast.IntLit y), witness]
      H (POSTv fun u => STAR (set_sep.cond (INT result u)) H) := by
  intro witnessOK
  rintro ⟨hx, hy, hr, op⟩
  refine unsafe_arith_app3 p env (ast.UnsafeIndexArith arith) (Litv (ast.IntLit x))
    (Litv (ast.IntLit y)) witness (Litv (ast.IntLit result)) H ?_
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro st hi hk hs hh
  have res : do_unsafe_index_arith st.refs arith
      [Litv (ast.IntLit x), Litv (ast.IntLit y), witness] = some (Sum.inr (Litv (ast.IntLit result))) := by
    simp only [ do_unsafe_index_arith, unsafe_index_bound, witnessOK st hi hk hs hh, OPTION_MAP, hx, hy, hr, op, and_self, if_true]
  change (match do_unsafe_index_arith st.refs arith [Litv (ast.IntLit x), Litv (ast.IntLit y), witness] with
    | some (.inr r) => some ((st.refs, st.ffi), Rval r)
    | some (.inl ex) => some ((st.refs, st.ffi), Rerr (Rraise ex))
    | none => none) = _
  rw [res]
  <;> rfl

/- HOL4: index_witness_heap p H witness len ==>
  index_in_bounds (SOME len) x /\ index_in_bounds (SOME len) y /\
  do_test test IntT (Litv (IntLit x)) (Litv (IntLit y)) = Eq_val result ==>
  app (p:'ffi ffi_proj)
    (Closure env «x» (Fun «y» (Fun «witness»
      (App (UnsafeIndexTest test)
        [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))))
    [Litv (IntLit x); Litv (IntLit y); witness]
    H (POSTv v. &BOOL result v * H) -/
theorem unsafe_index_test_witness_spec (p : ffi_proj φ) (H : hprop) (witness : v) (len : Nat)
    (env : sem_env v) (test : ast.test) (x y : Int) (result : Prop) :
    index_witness_heap p H witness len →
    index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
    do_test test ast.IntT (Litv (ast.IntLit x)) (Litv (ast.IntLit y)) = Eq_val result →
    app p
      (Closure env (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness")
        (ast.App (ast.UnsafeIndexTest test)
          [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))]))))
      [Litv (ast.IntLit x), Litv (ast.IntLit y), witness]
      H (POSTv fun u => STAR (set_sep.cond (BOOL result u)) H) := by
  intro witnessOK
  rintro ⟨hx, hy, op⟩
  refine unsafe_arith_app3 p env (ast.UnsafeIndexTest test) (Litv (ast.IntLit x))
    (Litv (ast.IntLit y)) witness (Boolv result) H ?_
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro st hi hk hs hh
  have res : do_unsafe_index_test st.refs test
      [Litv (ast.IntLit x), Litv (ast.IntLit y), witness] = some result := by
    simp only [ do_unsafe_index_test, unsafe_index_bound, witnessOK st hi hk hs hh, OPTION_MAP, hx, hy, op, and_self, if_true]
  change (match do_unsafe_index_test st.refs test [Litv (ast.IntLit x), Litv (ast.IntLit y), witness] with
    | some r => some ((st.refs, st.ffi), Rval (Boolv r))
    | none => none) = _
  rw [res]
  <;> rfl

/- HOL4: INT x xv /\ INT y yv ==>
  app p f (Litv (IntLit x)::Litv (IntLit y)::args) H Q ==>
  app p f (xv::yv::args) H Q -/
theorem unsafe_arith_inputs (p : ffi_proj φ) (f : v) (x y : Int) (xv yv : v) (args : List v)
    (H : hprop) (Q : res → hprop) :
    INT x xv ∧ INT y yv →
    app p f (Litv (ast.IntLit x) :: Litv (ast.IntLit y) :: args) H Q →
    app p f (xv :: yv :: args) H Q := by
  rintro ⟨hx,hy⟩
  rw [show xv = Litv (ast.IntLit x) from hx, show yv = Litv (ast.IntLit y) from hy]
  exact id

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y ∧ index_in_bounds NONE (x + y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_plus_v [xv; yv] emp (POSTv v. &INT (x + y) v) -/
theorem unsafe_arith_add_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_plus_v [xv, yv] emp (POSTv fun u => set_sep.cond (INT (x + y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_arith_spec p (ml_prog.merge_env ml_prog.empty_env (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Add x y (x + y) ⟨hx, hy, hr, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y ∧
     index_in_bounds (SOME len) (x + y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_addWitness_v [xv; yv; witness] H (POSTv v. &INT (x + y) v * H) -/
theorem unsafe_arith_add_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
      index_in_bounds (some len) (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_addWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (INT (x + y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_arith_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_17 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Add x y (x + y) hw ⟨hx, hy, hr, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧
     index_in_bounds (SOME (256 * length xs)) y ∧ index_in_bounds (SOME (256 * length xs)) (x + y)) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_addWitness_v [xv; yv; witness] emp (POSTv v. &INT (x + y) v) -/
theorem unsafe_arith_add_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_addWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x + y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_add_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y ∧
     index_in_bounds (SOME (256 * LENGTH xs)) (x + y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_addWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &INT (x + y) v * ARRAY witness xs) -/
theorem unsafe_arith_add_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y ∧
      index_in_bounds (some (256 * xs.length)) (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_addWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x + y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_add_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y ∧
     index_in_bounds (SOME (32 * LENGTH xs)) (x + y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_addWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &INT (x + y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_add_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y ∧
      index_in_bounds (some (32 * xs.length)) (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_addWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x + y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_add_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y ∧
     index_in_bounds (SOME (32 * strlen str)) (x + y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_addWitness_v [xv; yv; witness] emp (POSTv v. &INT (x + y) v) -/
theorem unsafe_arith_add_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y ∧
      index_in_bounds (some (32 * strlen str)) (x + y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_addWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x + y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_add_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y ∧ index_in_bounds NONE (x − y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_minus_v [xv; yv] emp (POSTv v. &INT (x − y) v) -/
theorem unsafe_arith_sub_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_minus_v [xv, yv] emp (POSTv fun u => set_sep.cond (INT (x - y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_arith_spec p (ml_prog.merge_env UnsafeProg_env_8 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Sub x y (x - y) ⟨hx, hy, hr, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y ∧
     index_in_bounds (SOME len) (x − y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_subWitness_v [xv; yv; witness] H (POSTv v. &INT (x − y) v * H) -/
theorem unsafe_arith_sub_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
      index_in_bounds (some len) (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_subWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (INT (x - y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_arith_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_18 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Sub x y (x - y) hw ⟨hx, hy, hr, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧
     index_in_bounds (SOME (256 * length xs)) y ∧ index_in_bounds (SOME (256 * length xs)) (x − y)) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_subWitness_v [xv; yv; witness] emp (POSTv v. &INT (x − y) v) -/
theorem unsafe_arith_sub_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_subWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x - y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_sub_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y ∧
     index_in_bounds (SOME (256 * LENGTH xs)) (x − y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_subWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &INT (x − y) v * ARRAY witness xs) -/
theorem unsafe_arith_sub_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y ∧
      index_in_bounds (some (256 * xs.length)) (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_subWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x - y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_sub_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y ∧
     index_in_bounds (SOME (32 * LENGTH xs)) (x − y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_subWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &INT (x − y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_sub_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y ∧
      index_in_bounds (some (32 * xs.length)) (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_subWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x - y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_sub_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y ∧
     index_in_bounds (SOME (32 * strlen str)) (x − y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_subWitness_v [xv; yv; witness] emp (POSTv v. &INT (x − y) v) -/
theorem unsafe_arith_sub_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y ∧
      index_in_bounds (some (32 * strlen str)) (x - y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_subWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x - y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_sub_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y ∧ index_in_bounds NONE (x * y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_times_v [xv; yv] emp (POSTv v. &INT (x * y) v) -/
theorem unsafe_arith_mul_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_times_v [xv, yv] emp (POSTv fun u => set_sep.cond (INT (x * y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_arith_spec p (ml_prog.merge_env UnsafeProg_env_9 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Mul x y (x * y) ⟨hx, hy, hr, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y ∧
     index_in_bounds (SOME len) (x * y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_mulWitness_v [xv; yv; witness] H (POSTv v. &INT (x * y) v * H) -/
theorem unsafe_arith_mul_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
      index_in_bounds (some len) (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_mulWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (INT (x * y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy, hr⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_arith_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_19 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Mul x y (x * y) hw ⟨hx, hy, hr, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧
     index_in_bounds (SOME (256 * length xs)) y ∧ index_in_bounds (SOME (256 * length xs)) (x * y)) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_mulWitness_v [xv; yv; witness] emp (POSTv v. &INT (x * y) v) -/
theorem unsafe_arith_mul_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_mulWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x * y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_mul_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y ∧
     index_in_bounds (SOME (256 * LENGTH xs)) (x * y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_mulWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &INT (x * y) v * ARRAY witness xs) -/
theorem unsafe_arith_mul_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y ∧
      index_in_bounds (some (256 * xs.length)) (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_mulWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x * y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_mul_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y ∧
     index_in_bounds (SOME (32 * LENGTH xs)) (x * y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_mulWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &INT (x * y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_mul_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y ∧
      index_in_bounds (some (32 * xs.length)) (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_mulWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (x * y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_mul_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y ∧
     index_in_bounds (SOME (32 * strlen str)) (x * y)) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_mulWitness_v [xv; yv; witness] emp (POSTv v. &INT (x * y) v) -/
theorem unsafe_arith_mul_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y ∧
      index_in_bounds (some (32 * strlen str)) (x * y)) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_mulWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (x * y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_mul_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y ∧ index_in_bounds NONE (x / y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_div_v [xv; yv] emp (POSTv v. &INT (x / y) v) -/
theorem unsafe_arith_div_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (int_div x y) ∧ y ≠ 0) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_div_v [xv, yv] emp (POSTv fun u => set_sep.cond (INT (int_div x y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy, hr, nz⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_arith_spec p (ml_prog.merge_env UnsafeProg_env_10 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Div ast.RoundDown) x y (int_div x y) ⟨hx, hy, hr, by simp [do_arith, MAP, the_Litv_IntLit, nz]⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y ∧
     index_in_bounds (SOME len) (x / y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_divWitness_v [xv; yv; witness] H (POSTv v. &INT (x / y) v * H) -/
theorem unsafe_arith_div_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
      index_in_bounds (some len) (int_div x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_divWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (INT (int_div x y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy, hr, nz⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_arith_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_20 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Div ast.RoundDown) x y (int_div x y) hw ⟨hx, hy, hr, by simp [do_arith, MAP, the_Litv_IntLit, nz]⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧
     index_in_bounds (SOME (256 * length xs)) y ∧ index_in_bounds (SOME (256 * length xs)) (x / y) ∧ y ≠ 0) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_divWitness_v [xv; yv; witness] emp (POSTv v. &INT (x / y) v) -/
theorem unsafe_arith_div_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) (int_div x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_divWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (int_div x y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_div_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y ∧
     index_in_bounds (SOME (256 * LENGTH xs)) (x / y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_divWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &INT (x / y) v * ARRAY witness xs) -/
theorem unsafe_arith_div_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y ∧
      index_in_bounds (some (256 * xs.length)) (int_div x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_divWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (int_div x y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_div_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y ∧
     index_in_bounds (SOME (32 * LENGTH xs)) (x / y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_divWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &INT (x / y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_div_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y ∧
      index_in_bounds (some (32 * xs.length)) (int_div x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_divWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (int_div x y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_div_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y ∧
     index_in_bounds (SOME (32 * strlen str)) (x / y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_divWitness_v [xv; yv; witness] emp (POSTv v. &INT (x / y) v) -/
theorem unsafe_arith_div_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y ∧
      index_in_bounds (some (32 * strlen str)) (int_div x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_divWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (int_div x y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_div_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y ∧ index_in_bounds NONE (x % y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_mod_v [xv; yv] emp (POSTv v. &INT (x % y) v) -/
theorem unsafe_arith_mod_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (int_mod x y) ∧ y ≠ 0) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_mod_v [xv, yv] emp (POSTv fun u => set_sep.cond (INT (int_mod x y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy, hr, nz⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_arith_spec p (ml_prog.merge_env UnsafeProg_env_11 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Mod ast.RoundDown) x y (int_mod x y) ⟨hx, hy, hr, by simp [do_arith, MAP, the_Litv_IntLit, nz]⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y ∧
     index_in_bounds (SOME len) (x % y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_modWitness_v [xv; yv; witness] H (POSTv v. &INT (x % y) v * H) -/
theorem unsafe_arith_mod_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y ∧
      index_in_bounds (some len) (int_mod x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_modWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (INT (int_mod x y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy, hr, nz⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_arith_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_21 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Mod ast.RoundDown) x y (int_mod x y) hw ⟨hx, hy, hr, by simp [do_arith, MAP, the_Litv_IntLit, nz]⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧
     index_in_bounds (SOME (256 * length xs)) y ∧ index_in_bounds (SOME (256 * length xs)) (x % y) ∧ y ≠ 0) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_modWitness_v [xv; yv; witness] emp (POSTv v. &INT (x % y) v) -/
theorem unsafe_arith_mod_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) (int_mod x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_modWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (int_mod x y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_mod_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y ∧
     index_in_bounds (SOME (256 * LENGTH xs)) (x % y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_modWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &INT (x % y) v * ARRAY witness xs) -/
theorem unsafe_arith_mod_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y ∧
      index_in_bounds (some (256 * xs.length)) (int_mod x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_modWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (int_mod x y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_mod_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y ∧
     index_in_bounds (SOME (32 * LENGTH xs)) (x % y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_modWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &INT (x % y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_mod_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y ∧
      index_in_bounds (some (32 * xs.length)) (int_mod x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_modWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (INT (int_mod x y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_mod_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y ∧
     index_in_bounds (SOME (32 * strlen str)) (x % y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_modWitness_v [xv; yv; witness] emp (POSTv v. &INT (x % y) v) -/
theorem unsafe_arith_mod_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y ∧
      index_in_bounds (some (32 * strlen str)) (int_mod x y) ∧ y ≠ 0) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_modWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (INT (int_mod x y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_mod_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_lt_v [xv; yv] emp (POSTv v. &BOOL (x < y) v) -/
theorem unsafe_arith_lt_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_lt_v [xv, yv] emp (POSTv fun u => set_sep.cond (BOOL (x < y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_test_spec p (ml_prog.merge_env UnsafeProg_env_12 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Lt) x y (x < y) ⟨hx, hy, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_ltWitness_v [xv; yv; witness] H (POSTv v. &BOOL (x < y) v * H) -/
theorem unsafe_arith_lt_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_ltWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (BOOL (x < y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_test_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_22 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Lt) x y (x < y) hw ⟨hx, hy, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧ index_in_bounds (SOME (256 * length xs)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_ltWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x < y) v) -/
theorem unsafe_arith_lt_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_ltWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x < y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_lt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_ltWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &BOOL (x < y) v * ARRAY witness xs) -/
theorem unsafe_arith_lt_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_ltWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x < y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_lt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_ltWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &BOOL (x < y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_lt_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_ltWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x < y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_lt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_ltWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x < y) v) -/
theorem unsafe_arith_lt_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_ltWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x < y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_lt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_le_v [xv; yv] emp (POSTv v. &BOOL (x ≤ y) v) -/
theorem unsafe_arith_le_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_le_v [xv, yv] emp (POSTv fun u => set_sep.cond (BOOL (x ≤ y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_test_spec p (ml_prog.merge_env UnsafeProg_env_13 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Leq) x y (x ≤ y) ⟨hx, hy, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_leWitness_v [xv; yv; witness] H (POSTv v. &BOOL (x ≤ y) v * H) -/
theorem unsafe_arith_le_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_leWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≤ y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_test_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_23 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Leq) x y (x ≤ y) hw ⟨hx, hy, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧ index_in_bounds (SOME (256 * length xs)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_leWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x ≤ y) v) -/
theorem unsafe_arith_le_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_leWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x ≤ y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_le_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_leWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &BOOL (x ≤ y) v * ARRAY witness xs) -/
theorem unsafe_arith_le_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_leWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≤ y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_le_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_leWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &BOOL (x ≤ y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_le_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_leWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≤ y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_le_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_leWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x ≤ y) v) -/
theorem unsafe_arith_le_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_leWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x ≤ y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_le_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_gt_v [xv; yv] emp (POSTv v. &BOOL (x > y) v) -/
theorem unsafe_arith_gt_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_gt_v [xv, yv] emp (POSTv fun u => set_sep.cond (BOOL (x > y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_test_spec p (ml_prog.merge_env UnsafeProg_env_14 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Gt) x y (x > y) ⟨hx, hy, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_gtWitness_v [xv; yv; witness] H (POSTv v. &BOOL (x > y) v * H) -/
theorem unsafe_arith_gt_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_gtWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (BOOL (x > y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_test_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_24 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Gt) x y (x > y) hw ⟨hx, hy, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧ index_in_bounds (SOME (256 * length xs)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_gtWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x > y) v) -/
theorem unsafe_arith_gt_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_gtWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x > y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_gt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_gtWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &BOOL (x > y) v * ARRAY witness xs) -/
theorem unsafe_arith_gt_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_gtWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x > y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_gt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_gtWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &BOOL (x > y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_gt_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_gtWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x > y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_gt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_gtWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x > y) v) -/
theorem unsafe_arith_gt_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_gtWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x > y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_gt_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_ge_v [xv; yv] emp (POSTv v. &BOOL (x ≥ y) v) -/
theorem unsafe_arith_ge_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_ge_v [xv, yv] emp (POSTv fun u => set_sep.cond (BOOL (x ≥ y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_test_spec p (ml_prog.merge_env UnsafeProg_env_15 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Geq) x y (x ≥ y) ⟨hx, hy, rfl⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_geWitness_v [xv; yv; witness] H (POSTv v. &BOOL (x ≥ y) v * H) -/
theorem unsafe_arith_ge_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_geWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≥ y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_test_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_25 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    (ast.Compare ast.Geq) x y (x ≥ y) hw ⟨hx, hy, rfl⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧ index_in_bounds (SOME (256 * length xs)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_geWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x ≥ y) v) -/
theorem unsafe_arith_ge_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_geWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x ≥ y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_ge_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_geWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &BOOL (x ≥ y) v * ARRAY witness xs) -/
theorem unsafe_arith_ge_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_geWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≥ y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_ge_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_geWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &BOOL (x ≥ y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_ge_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_geWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x ≥ y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_ge_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_geWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x ≥ y) v) -/
theorem unsafe_arith_ge_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_geWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x ≥ y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_ge_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x p.
    (index_in_bounds NONE x ∧ index_in_bounds NONE y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_eq_v [xv; yv] emp (POSTv v. &BOOL (x = y) v) -/
theorem unsafe_arith_eq_spec : ∀ yv (y : Int) xv (x : Int) (p : ffi_proj φ),
    (index_in_bounds none x ∧ index_in_bounds none y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_eq_v [xv, yv] emp (POSTv fun u => set_sep.cond (BOOL (x = y) u)) := by
  rintro yv y xv x p ⟨⟨hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  have h := unsafe_index_test_spec p (ml_prog.merge_env UnsafeProg_env_16 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Equal x y (x = y) ⟨hx, hy, by simp [do_test, check_type, do_eq, lit_same_type]⟩
  simpa only [unit] using h

/- HOL4: ∀yv y xv x witness p len H.
    (index_witness_heap p H witness len ∧ index_in_bounds (SOME len) x ∧ index_in_bounds (SOME len) y) ∧ INT x xv ∧
    INT y yv ⇒
    app p Unsafe_eqWitness_v [xv; yv; witness] H (POSTv v. &BOOL (x = y) v * H) -/
theorem unsafe_arith_eq_witness_spec : ∀ yv (y : Int) xv (x : Int) witness (p : ffi_proj φ) len H,
    (index_witness_heap p H witness len ∧ index_in_bounds (some len) x ∧ index_in_bounds (some len) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_eqWitness_v [xv, yv, witness] H
      (POSTv fun u => STAR (set_sep.cond (BOOL (x = y) u)) H) := by
  rintro yv y xv x witness p len H ⟨⟨hw, hx, hy⟩, inputs⟩
  apply unsafe_arith_inputs _ _ x y _ _ _ _ _ inputs
  have h := unsafe_index_test_witness_spec p H witness len (ml_prog.merge_env UnsafeProg_env_26 (ml_prog.merge_env UnsafeProg_env_7 (ml_prog.merge_env basisProg.basisProg_env_9 ml_prog.init_env)))
    ast.Equal x y (x = y) hw ⟨hx, hy, by simp [do_test, check_type, do_eq, lit_same_type]⟩
  exact h

/- HOL4: ∀yv y xv xs x witness p a.
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (SOME (256 * length xs)) x ∧ index_in_bounds (SOME (256 * length xs)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_eqWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x = y) v) -/
theorem unsafe_arith_eq_vector_spec : ∀ yv (y : Int) xv (xs : regexp_compiler.vector α) (x : Int) witness
    (p : ffi_proj φ) (a : α → v → Prop),
    (VECTOR_TYPE a xs witness ∧ index_in_bounds (some (256 * regexp_compiler.length xs)) x ∧
      index_in_bounds (some (256 * regexp_compiler.length xs)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_eqWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x = y) u)) := by
  rintro yv y xv xs x witness p a ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_eq_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_vector p a xs witness h, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (256 * LENGTH xs)) x ∧ index_in_bounds (SOME (256 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_eqWitness_v [xv; yv; witness] (ARRAY witness xs) (POSTv v. &BOOL (x = y) v * ARRAY witness xs) -/
theorem unsafe_arith_eq_array_spec : ∀ yv (y : Int) xv (xs : List v) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (256 * xs.length)) x ∧ index_in_bounds (some (256 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_eqWitness_v [xv, yv, witness] (ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x = y) u)) (ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_eq_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv xs x witness p.
    (index_in_bounds (SOME (32 * LENGTH xs)) x ∧ index_in_bounds (SOME (32 * LENGTH xs)) y) ∧ INT x xv ∧ INT y yv ⇒
    app p Unsafe_eqWitness_v [xv; yv; witness] (W8ARRAY witness xs) (POSTv v. &BOOL (x = y) v * W8ARRAY witness xs) -/
theorem unsafe_arith_eq_w8array_spec : ∀ yv (y : Int) xv (xs : List word8) (x : Int) witness (p : ffi_proj φ),
    (index_in_bounds (some (32 * xs.length)) x ∧ index_in_bounds (some (32 * xs.length)) y) ∧
      INT x xv ∧ INT y yv →
    app p Unsafe_eqWitness_v [xv, yv, witness] (W8ARRAY witness xs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (x = y) u)) (W8ARRAY witness xs)) := by
  rintro yv y xv xs x witness p ⟨bounds, inputs⟩
  exact unsafe_arith_eq_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_w8array p witness xs, bounds⟩, inputs⟩

/- HOL4: ∀yv y xv x witness str p.
    (STRING_TYPE str witness ∧ index_in_bounds (SOME (32 * strlen str)) x ∧ index_in_bounds (SOME (32 * strlen str)) y) ∧
    INT x xv ∧ INT y yv ⇒
    app p Unsafe_eqWitness_v [xv; yv; witness] emp (POSTv v. &BOOL (x = y) v) -/
theorem unsafe_arith_eq_string_spec : ∀ yv (y : Int) xv (x : Int) witness str (p : ffi_proj φ),
    (STRING_TYPE str witness ∧ index_in_bounds (some (32 * strlen str)) x ∧
      index_in_bounds (some (32 * strlen str)) y) ∧ INT x xv ∧ INT y yv →
    app p Unsafe_eqWitness_v [xv, yv, witness] emp (POSTv fun u => set_sep.cond (BOOL (x = y) u)) := by
  rintro yv y xv x witness str p ⟨⟨h, bounds⟩, inputs⟩
  have unit (P : hprop) : STAR P emp = P := congrFun (STARPOST_emp (fun _ => P)) (Val xv)
  simpa only [unit] using unsafe_arith_eq_witness_spec yv y xv x witness p _ _
    ⟨⟨index_witness_string p str witness h, bounds⟩, inputs⟩

end SpecificationTheorems

end UnsafeProof

