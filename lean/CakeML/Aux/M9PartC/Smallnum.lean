import CakeML.Aux.M9PartC.Arithmetic

namespace Aux.M9PartC
open Classical HOL backend_common flat_to_clos closLang
variable {κ φ : Type} {xs : List exp} {env vs : List closSem.v} {s t : closSem.state κ φ}
  {tr : tra} {x y : Int} {bound : Option Nat}

theorem eval_op {o : op} {v : closSem.v}
    (he : closSem.evaluate (xs,env,s) = (.Rval vs,t))
    (hi : o ≠ .Install) (hf : o ≠ .ThunkOp .ForceThunk)
    (hd : closSem.do_app o (REVERSE vs) t = .Rval (v,t)) :
    closSem.evaluate ([Op tr o xs],env,s) = (.Rval [v],t) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
  simp [he,hi,hf,hd]

theorem eval_small {w : List closSem.v} {op : smallnum_op} {r : Sum Int Prop}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound)
    (hr : backendProps.bounded_smallnum_app bound op x y = some r) :
    closSem.evaluate ([Op tr (.IntOp (.Smallnum op)) xs],env,s) =
      (.Rval [match r with | .inl n => .Number n | .inr b => closSem.Boolv b],t) := by
  apply eval_op he (by simp) (by simp)
  rcases w with _ | ⟨a,_ | w⟩
  · simp [backendProps.unsafe_index_bound] at hb
    subst bound
    cases r <;> simp [REVERSE,closSem.do_app,closSem.do_int_app,hr,OPTION_MAP]
  · cases h : closSem.smallnum_witness_length t.refs a <;>
      simp [backendProps.unsafe_index_bound,h,OPTION_MAP] at hb
    subst bound
    cases r <;> simp [REVERSE,closSem.do_app,h,hr]
  · simp [backendProps.unsafe_index_bound] at hb

theorem small_test {w : List closSem.v} {test : ast.test} {result : Prop}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound)
    (hr : semanticPrimitives.do_test test .IntT (.Litv (.IntLit x)) (.Litv (.IntLit y)) =
        .Eq_val result)
    (hx : semanticPrimitives.index_in_bounds bound x) (hy : semanticPrimitives.index_in_bounds bound y) :
    closSem.evaluate ([compile_smallnum_test tr test xs],env,s) = (.Rval [closSem.Boolv result],t) := by
  cases test with
  | AltCompare => simp [semanticPrimitives.do_test] at hr
  | Equal =>
    simp [semanticPrimitives.do_test,semanticPrimitives.check_type,semanticPrimitives.do_eq,
      semanticPrimitives.lit_same_type] at hr
    have h : result = (x = y) := by grind
    subst result
    exact eval_small (r := .inr (x = y)) (op := .SmallEqual) he hb
      (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy])
  | Compare cmp =>
    cases cmp <;> simp only [semanticPrimitives.do_test,semanticPrimitives.dest_Litv,
      semanticPrimitives.int_cmp,semanticPrimitives.eq_result.Eq_val.injEq] at hr
    all_goals
      subst result
      rw [compile_smallnum_test]
      first
        | exact eval_small (r := .inr (x < y)) (op := .SmallLess) he hb
            (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy])
        | exact eval_small (r := .inr (x ≤ y)) (op := .SmallLessEq) he hb
            (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy])
        | exact eval_small (r := .inr (x > y)) (op := .SmallGreater) he hb
            (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy])
        | exact eval_small (r := .inr (x ≥ y)) (op := .SmallGreaterEq) he hb
            (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy])

theorem eval_let {body : exp} (he : closSem.evaluate (xs,env,s) = (.Rval vs,t)) :
    closSem.evaluate ([Let tr xs body],env,s) = closSem.evaluate ([body],vs ++ env,t) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1, he]

theorem eval_if {c a b : exp} {p : Prop}
    (he : closSem.evaluate ([c],env,s) = (.Rval [closSem.Boolv p],s)) :
    closSem.evaluate ([If tr c a b],env,s) =
    if p then closSem.evaluate ([a],env,s) else closSem.evaluate ([b],env,s) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.1, he]
  by_cases hp : p <;> simp [HD,closSem.Boolv,hp,true_tag,false_tag]

theorem eval_pair {a b : exp} {u v : closSem.v}
    (ha : closSem.evaluate ([a],env,s) = (.Rval [u],s))
    (hb : closSem.evaluate ([b],env,s) = (.Rval [v],s)) :
    closSem.evaluate ([a,b],env,s) = (.Rval [u,v],s) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,ha]
  simp [hb,HD]

theorem eval_var {n : Nat} (hn : n < LENGTH env) :
    closSem.evaluate ([Var tr n],env,s) = (.Rval [EL n env],s) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.1,if_pos hn]

theorem eval_const :
    closSem.evaluate ([Op tr (.IntOp (.Const x)) []],env,s) = (.Rval [.Number x],s) := by
  apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
  rfl

theorem eval_int {o : int_op} {v : closSem.v} (hn : ∀ z, o ≠ .Smallnum z)
    (he : closSem.evaluate (xs,env,s) = (.Rval vs,s))
    (hd : closSem.do_int_app o (REVERSE vs) = some v) :
    closSem.evaluate ([Op tr (.IntOp o) xs],env,s) = (.Rval [v],s) := by
  apply eval_op he (by simp) (by simp)
  cases o <;> simp [closSem.do_app,hd] <;> simp_all

theorem eval_eq_zero {a : exp}
    (ha : closSem.evaluate ([a],env,s) = (.Rval [.Number x],s)) :
    closSem.evaluate ([Op tr (.BlockOp .Equal) [a,Op tr (.IntOp (.Const 0)) []]],env,s) =
      (.Rval [closSem.Boolv (x = 0)],s) := by
  apply eval_op (eval_pair ha eval_const) (by simp) (by simp)
  have eq : semanticPrimitives.compare_int 0 x = 0 ↔ x = 0 := by
    unfold semanticPrimitives.compare_int; split <;> try split
    all_goals omega
  simp [closSem.do_app,REVERSE,closSem.do_cmp,eq]

theorem eval_div_raise :
    closSem.evaluate ([Raise tr (Op tr (.BlockOp (.Cons (runtime_exn_tag div_tag))) [])],env,s) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])),s) := by
  have hc : closSem.evaluate ([Op tr (.BlockOp (.Cons (runtime_exn_tag div_tag))) []],env,s) =
      (.Rval [.Block (runtime_exn_tag div_tag) []],s) := by
    apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
    rfl
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1,hc]
  rfl

theorem eval_sign {k : Nat}
    (hy : closSem.evaluate ([Var tr k],env,s) = (.Rval [.Number y],s))
    (hx : closSem.evaluate ([Var tr (k+1)],env,s) = (.Rval [.Number x],s)) :
    closSem.evaluate ([compile_sign_differs tr k],env,s) =
      (.Rval [closSem.Boolv (if x < 0 then 0 ≤ y else y < 0)],s) := by
  have hl := eval_int (tr := tr) (o := .Less) (v := closSem.Boolv (x < 0)) (by simp)
    (eval_pair (eval_const (tr := tr) (x := 0)) hx) rfl
  rw [compile_sign_differs,eval_if hl]
  split
  · exact eval_int (by simp) (eval_pair eval_const hy) rfl
  · exact eval_int (by simp) (eval_pair eval_const hy) rfl

theorem el_append {α : Type} [Nonempty α] (as bs : List α) (i : Nat) (hi : i < LENGTH as) :
    EL i (as ++ bs) = EL i as := by
  induction as generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (Nat.lt_of_succ_lt_succ hi)

theorem eval_trunc {k : Nat} {d : Prop}
    (he : closSem.evaluate (xs,env,s) = (.Rval vs,t)) (hl : 2 ≤ LENGTH vs)
    (hk : k = LENGTH vs - 2) (ey : EL k vs = .Number y) (ex : EL (k+1) vs = .Number x) :
    closSem.evaluate ([compile_trunc_div tr d k xs],env,s) =
      if y = 0 then (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t)
      else (.Rval [.Number (if d then int_quot x y else int_rem x y)], t) := by
  let db := vs ++ env
  have hl' : LENGTH db = LENGTH vs + LENGTH env := List.length_append
  have hy : closSem.evaluate ([Var tr k],db,t) = (.Rval [.Number y],t) := by
    rw [eval_var (by omega),el_append _ _ _ (by omega),ey]
  have hx : closSem.evaluate ([Var tr (k+1)],db,t) = (.Rval [.Number x],t) := by
    rw [eval_var (by omega),el_append _ _ _ (by omega),ex]
  rw [compile_trunc_div,eval_let he,eval_if (eval_eq_zero hy)]
  by_cases h : y = 0
  · rw [if_pos h,if_pos h]; exact eval_div_raise
  rw [if_neg h,if_neg h]
  have hm := eval_int (tr := tr) (o := .Mod) (v := .Number (int_mod x y))
    (by simp) (eval_pair hy hx) (by simp [REVERSE,closSem.do_int_app,h])
  have hd := eval_int (tr := tr) (o := .Div) (v := .Number (int_div x y))
    (by simp) (eval_pair hy hx) (by simp [REVERSE,closSem.do_int_app,h])
  obtain ⟨hq,hr⟩ := quot_rem (x := x) h
  by_cases isd : d
  · rw [if_pos isd,if_pos isd,compile_quot,eval_let (eval_pair hm hd),hq]
    let db' := closSem.v.Number (int_mod x y) :: .Number (int_div x y) :: db
    have h0 := eval_var (tr := tr) (s := t) (env := db') (n := 0) (by simp [db'])
    have h1 := eval_var (tr := tr) (s := t) (env := db') (n := 1) (by simp [db'])
    have hy' : closSem.evaluate ([Var tr (k+2)],db',t) = (.Rval [.Number y],t) := by
      rw [eval_var (by simp [db']; simp only [LENGTH] at *; omega)]
      change (semanticPrimitives.Rval [EL k (vs ++ env)],t) = _
      rw [el_append _ _ _ (by omega),ey]
    have hx' : closSem.evaluate ([Var tr (k+2+1)],db',t) = (.Rval [.Number x],t) := by
      rw [eval_var (by simp [db']; simp only [LENGTH] at *; omega)]
      change (semanticPrimitives.Rval [EL (k+1) (vs ++ env)],t) = _
      rw [el_append _ _ _ (by omega),ex]
    change closSem.evaluate ([Var tr 0],db',t) = (.Rval [.Number (int_mod x y)],t) at h0
    simp only [List.cons_append,List.nil_append]
    rw [eval_if (eval_eq_zero h0),eval_if (eval_sign hy' hx')]
    by_cases hz : int_mod x y = 0
    · rw [if_pos hz,if_neg (by simp [hz])]; exact h1
    · simp only [if_neg hz, and_iff_right hz]
      by_cases test : (if x < 0 then 0 ≤ y else y < 0)
      · rw [if_pos test,if_pos test]
        exact eval_int (by simp) (eval_pair h1 eval_const)
          (by simp [REVERSE,closSem.do_int_app,db',EL,HD,TL,Int.add_comm])
      · rw [if_neg test,if_neg test]; exact h1
  · rw [if_neg isd,if_neg isd,compile_rem,eval_let hm,hr]
    let db' := closSem.v.Number (int_mod x y) :: db
    have h0 : closSem.evaluate ([Var tr 0],db',t) = (.Rval [.Number (int_mod x y)],t) :=
      eval_var (by simp [db'])
    have hy' : closSem.evaluate ([Var tr (k+1)],db',t) = (.Rval [.Number y],t) := by
      rw [eval_var (by simp [db']; simp only [LENGTH] at *; omega)]
      change (semanticPrimitives.Rval [EL k (vs ++ env)],t) = _
      rw [el_append _ _ _ (by omega),ey]
    have hx' : closSem.evaluate ([Var tr (k+1+1)],db',t) = (.Rval [.Number x],t) := by
      rw [eval_var (by simp [db']; simp only [LENGTH] at *; omega)]
      change (semanticPrimitives.Rval [EL (k+1) (vs ++ env)],t) = _
      rw [el_append _ _ _ (by omega),ex]
    simp only [List.cons_append,List.nil_append]
    rw [eval_if (eval_eq_zero h0),eval_if (eval_sign hy' hx')]
    by_cases hz : int_mod x y = 0
    · rw [if_pos hz,if_neg (by simp [hz])]; exact h0
    · simp only [if_neg hz, and_iff_right hz]
      by_cases test : (if x < 0 then 0 ≤ y else y < 0)
      · rw [if_pos test,if_pos test]
        exact eval_int (by simp) (eval_pair hy' h0) rfl
      · rw [if_neg test,if_neg test]; exact h0

theorem eval_round_down {w : List closSem.v} {op : smallnum_op} {z : Int}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound)
    (hy : semanticPrimitives.index_in_bounds bound y)
    (hr : y ≠ 0 → backendProps.bounded_smallnum_app bound op x y = some (.inl z)) :
    closSem.evaluate ([compile_smallnum_div tr op xs],env,s) =
      if y = 0 then (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t)
      else (.Rval [.Number z], t) := by
  have hl := closProps.evaluate_IMP_LENGTH he
  have h0 : semanticPrimitives.index_in_bounds bound 0 := by
    cases bound <;> simp [semanticPrimitives.index_in_bounds]
  have hz : backendProps.bounded_smallnum_app bound .SmallEqual 0 y = some (.inr (y = 0)) := by
    simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,h0,hy,eq_comm]
  rw [compile_smallnum_div,eval_let he]
  rcases w with _ | ⟨a, _ | more⟩
  · simp only [List.nil_append,List.cons_append] at hl ⊢
    have hn : LENGTH xs = 2 := hl
    rw [hn,if_neg (by decide)]
    let db := closSem.v.Number y :: .Number x :: env
    have v0 := eval_var (s := t) (tr := tr) (env := db) (n := 0) (by simp [db])
    have v1 := eval_var (s := t) (tr := tr) (env := db) (n := 1) (by simp [db])
    have test := eval_small (tr := tr) (op := .SmallEqual) (eval_pair v0 (eval_const (tr := tr))) hb hz
    rw [eval_if test]
    split
    · exact eval_div_raise
    · rename_i ne
      exact eval_small (op := op) (eval_pair v0 v1) hb (hr ne)
  · have hn : LENGTH xs = 3 := hl
    rw [hn,if_pos rfl]
    let db := a :: closSem.v.Number y :: .Number x :: env
    have v0 := eval_var (s := t) (tr := tr) (env := db) (n := 0) (by simp [db])
    have v1 := eval_var (s := t) (tr := tr) (env := db) (n := 1) (by simp [db])
    have v2 := eval_var (s := t) (tr := tr) (env := db) (n := 2) (by simp [db])
    have triple {e f : exp} {u v : closSem.v}
        (h : closSem.evaluate ([e,f],db,t) = (.Rval [u,v],t)) :
        closSem.evaluate ([Var tr 0,e,f],db,t) = (.Rval [a,u,v],t) := by
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,v0]
      simp [h,db,HD,EL]
    have hz' : backendProps.bounded_smallnum_app bound .SmallEqual y 0 = some (.inr (y = 0)) := by
      simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,h0,hy]
    have test := eval_small (tr := tr) (op := .SmallEqual)
      (triple (eval_pair (eval_const (tr := tr)) v1)) hb hz'
    simp only [List.nil_append,List.cons_append]
    rw [eval_if test]
    split
    · exact eval_div_raise
    · rename_i ne
      exact eval_small (op := op) (triple (eval_pair v1 v2)) hb (hr ne)
  · simp [backendProps.unsafe_index_bound] at hb

theorem trunc_witness {w : List closSem.v} {d : Prop}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound) :
    closSem.evaluate ([compile_trunc_div tr d (if LENGTH xs = 3 then 1 else 0) xs],env,s) =
      if y = 0 then (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t)
      else (.Rval [.Number (if d then int_quot x y else int_rem x y)], t) := by
  have hl := closProps.evaluate_IMP_LENGTH he
  rw [hl]
  apply eval_trunc he
  all_goals rcases w with _ | ⟨a, _ | more⟩ <;>
    simp [backendProps.unsafe_index_bound] at hb ⊢ <;> rfl

theorem arith_success {w : List closSem.v} {a : ast.arith} {z : Int}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound)
    (ha : semanticPrimitives.do_arith a .IntT [.Litv (.IntLit x), .Litv (.IntLit y)] =
        some (.inr (.Litv (.IntLit z))))
    (hx : semanticPrimitives.index_in_bounds bound x) (hy : semanticPrimitives.index_in_bounds bound y)
    (hz : semanticPrimitives.index_in_bounds bound z) :
    closSem.evaluate ([compile_smallnum_arith tr a xs],env,s) = (.Rval [.Number z],t) := by
  cases a <;> simp [semanticPrimitives.do_arith,MAP,semanticPrimitives.the_Litv_IntLit] at ha
  case Add =>
    subst z
    exact eval_small (op := .SmallAdd) (r := .inl (x+y)) he hb
      (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy,hz])
  case Sub =>
    subst z
    exact eval_small (op := .SmallSub) (r := .inl (x-y)) he hb
      (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy,hz])
  case Mul =>
    subst z
    exact eval_small (op := .SmallMult) (r := .inl (x*y)) he hb
      (by simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,hx,hy,hz])
  all_goals
    rename_i mode
    cases mode <;> by_cases h : y = 0 <;> simp [h] at ha
    all_goals
      subst z
      rw [compile_smallnum_arith]
      first
        | (rw [trunc_witness he hb,if_neg h]; simp)
        | (rw [eval_round_down he hb hy (op := .SmallDiv) (z := int_div x y) (by
            simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,h,hx,hy,hz]),if_neg h])
        | (rw [eval_round_down he hb hy (op := .SmallMod) (z := int_mod x y) (by
            simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,h,hx,hy,hz]),if_neg h])

theorem arith_exception {w : List closSem.v} {a : ast.arith} {z : semanticPrimitives.v}
    (he : closSem.evaluate (xs,env,s) = (.Rval (w ++ [.Number y,.Number x]),t))
    (hb : backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) w = some bound)
    (ha : semanticPrimitives.do_arith a .IntT [.Litv (.IntLit x), .Litv (.IntLit y)] = some (.inl z))
    (hy : semanticPrimitives.index_in_bounds bound y) :
    closSem.evaluate ([compile_smallnum_arith tr a xs],env,s) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])),t) := by
  cases a <;> simp [semanticPrimitives.do_arith,MAP,semanticPrimitives.the_Litv_IntLit] at ha
  all_goals
    rename_i mode
    cases mode <;> by_cases h : y = 0 <;> simp [h] at ha
    all_goals
      rw [compile_smallnum_arith]
      first
        | rw [trunc_witness he hb,if_pos h]
        | rw [eval_round_down he hb hy (z := 0) (fun hn => False.elim (hn h)),if_pos h]

section
open closLang
variable {κ φ : Type} {xs : List exp} {env vs : List closSem.v} {s t : closSem.state κ φ}
  {tr : tra} {a b c : closSem.v} {check action : op} {p : Prop}

theorem eval_subscript :
    closSem.evaluate ([Raise tr (Op tr (.BlockOp (.Cons (runtime_exn_tag subscript_tag))) [])],env,s) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),s) := by
  have hc : closSem.evaluate ([Op tr (.BlockOp (.Cons (runtime_exn_tag subscript_tag))) []],env,s) =
      (.Rval [.Block (runtime_exn_tag subscript_tag) []],s) := by
    apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
    rfl
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1,hc]
  rfl

theorem checked_two (he : closSem.evaluate (xs,env,s) = (.Rval [a,b],t))
    (hi : check ≠ .Install) (hf : check ≠ .ThunkOp .ForceThunk)
    (hc : closSem.do_app check [b,a] t = .Rval (closSem.Boolv p,t))
    :
    closSem.evaluate ([Let tr xs (If tr (Op tr check [Var tr 0,Var tr 1])
        (Op tr action [Var tr 0,Var tr 1])
        (Raise tr (Op tr (.BlockOp (.Cons (runtime_exn_tag subscript_tag))) [])))],env,s) =
    if p then closSem.evaluate ([Op tr action xs],env,s)
    else (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),t) := by
  have hv : closSem.evaluate ([Var tr 0,Var tr 1],[a,b] ++ env,t) = (.Rval [a,b],t) :=
    eval_pair (eval_var (by simp)) (eval_var (by simp))
  rw [eval_let he,eval_if (eval_op hv hi hf hc),eval_subscript]
  split
  · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,hv,
      (closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
  · rfl

theorem checked_three (he : closSem.evaluate (xs,env,s) = (.Rval [a,b,c],t))
    (hi : check ≠ .Install) (hf : check ≠ .ThunkOp .ForceThunk)
    (hc : closSem.do_app check [c,b] t = .Rval (closSem.Boolv p,t))
    :
    closSem.evaluate ([Let tr xs (If tr (Op tr check [Var tr 1,Var tr 2])
        (Op tr action [Var tr 0,Var tr 1,Var tr 2])
        (Raise tr (Op tr (.BlockOp (.Cons (runtime_exn_tag subscript_tag))) [])))],env,s) =
    if p then closSem.evaluate ([Op tr action xs],env,s)
    else (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),t) := by
  have hv : closSem.evaluate ([Var tr 1,Var tr 2],[a,b,c] ++ env,t) = (.Rval [b,c],t) :=
    eval_pair (eval_var (by simp)) (eval_var (by simp))
  have hv' : closSem.evaluate ([Var tr 0,Var tr 1,Var tr 2],[a,b,c] ++ env,t) = (.Rval [a,b,c],t) := by
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,eval_var (by simp)]
    dsimp only
    rw [hv]; rfl
  rw [eval_let he,eval_if (eval_op hv hi hf hc),eval_subscript]
  split
  · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,hv',
      (closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
  · rfl
end


theorem num_cast {i : Int} (hi : 0 ≤ i) : (Num i : Int) = i := by
  have hex : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
    ⟨i.toNat,by simp [hi]; omega⟩
  have h' := Classical.epsilon_spec hex
  change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h'
  rw [if_pos hi] at h'; exact h'.symm

theorem word_roundtrip (w : word8) : i2w ((w2n w : Int)) = w := by
  have h : 0 ≤ (w2n w : Int) := Int.natCast_nonneg _
  have hn : Num ((w2n w : Int)) = w2n w := Int.ofNat_inj.mp (num_cast h)
  rw [i2w,if_neg (Int.not_lt.mpr h),hn]
  apply BitVec.eq_of_toNat_eq
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt w.isLt)


section
open closLang
theorem eval_scan {κ φ : Type} {xs : List exp} {env : List closSem.v} {s t : closSem.state κ φ}
    {tr : tra} {x : closSem.v} {a b w : Int} {neq p q : Prop}
    (he : closSem.evaluate (xs,env,s) = (.Rval [x,.Number w,.Number b,.Number a],t))
    (ha : closSem.do_app (.MemOp (.BoundsCheckByte True)) [x,.Number a] t = .Rval (closSem.Boolv p,t))
    (hb : closSem.do_app (.MemOp (.BoundsCheckByte True)) [x,.Number b] t = .Rval (closSem.Boolv q,t)) :
    closSem.evaluate ([compile_scan tr neq xs],env,s) =
      if p ∧ q then closSem.evaluate ([Op tr (.MemOp (.ScanByte neq)) xs],env,s)
      else (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),t) := by
  let db := [x,closSem.Number w,.Number b,.Number a] ++ env
  have v0 : closSem.evaluate ([Var tr 0],db,t) = (.Rval [x],t) := eval_var (by simp [db])
  have v1 : closSem.evaluate ([Var tr 1],db,t) = (.Rval [.Number w],t) := eval_var (by simp [db])
  have v2 : closSem.evaluate ([Var tr 2],db,t) = (.Rval [.Number b],t) := eval_var (by simp [db])
  have v3 : closSem.evaluate ([Var tr 3],db,t) = (.Rval [.Number a],t) := eval_var (by simp [db])
  have v123 : closSem.evaluate ([Var tr 1,Var tr 2,Var tr 3],db,t) =
      (.Rval [.Number w,.Number b,.Number a],t) := by
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,v1]
    simp [eval_pair v2 v3,HD]
  have vs : closSem.evaluate ([Var tr 0,Var tr 1,Var tr 2,Var tr 3],db,t) =
      (.Rval [x,.Number w,.Number b,.Number a],t) := by
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,v0]
    simp [v123,HD]
  rw [compile_scan,eval_let he,eval_if (eval_op (eval_pair v3 v0) (by simp) (by simp) ha),
    eval_if (eval_op (eval_pair v2 v0) (by simp) (by simp) hb),eval_subscript]
  by_cases h : p <;> by_cases j : q <;> simp only [h,j,true_and,false_and,if_true,if_false]
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,vs,
      (closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
end


section
open closLang
theorem word_mod (i : Int) : (w2n (i2w i : word8) : Int) = int_mod i 256 := by
  have eq : (i2w i : word8) = BitVec.ofInt (dimindex (Fin 8)) i := by
    rw [i2w]
    split
    · rename_i hi
      have hn := num_cast (i := -i) (by omega)
      have e : i = -(Num (-i) : Int) := by omega
      conv => rhs; rw [e,BitVec.ofInt_neg,BitVec.ofInt_natCast]
    · rename_i hi
      have hn := num_cast (i := i) (by omega)
      conv => rhs; rw [← hn,BitVec.ofInt_natCast]
  rw [eq,int_mod,if_neg (by decide),Int.fmod_eq_emod_of_nonneg _ (by decide)]
  change (↑(BitVec.ofInt (dimindex (Fin 8)) i).toNat : Int) = _
  rw [BitVec.toNat_ofInt,Aux.dimindex_8]
  change ((i % 256).toNat : Int) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))

theorem eval_chr_exn {κ φ : Type} {s : closSem.state κ φ} {env : List closSem.v} {tr : tra} :
    closSem.evaluate ([Raise tr (Op tr (.BlockOp (.Cons (runtime_exn_tag chr_tag))) [])],env,s) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag chr_tag) [])),s) := by
  have hc : closSem.evaluate ([Op tr (.BlockOp (.Cons (runtime_exn_tag chr_tag))) []],env,s) =
      (.Rval [.Block (runtime_exn_tag chr_tag) []],s) := by
    apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
    rfl
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1,hc]
  rfl
end


section
open closLang
variable {α β : Type} {R : α → β → Prop} {κ φ : Type} {t : closSem.state κ φ}
    {env : List closSem.v} {tr : tra} {o : op}

theorem rel_take {as : List α} {bs : List β} (hr : LIST_REL R as bs) (n : Nat) :
    LIST_REL R (TAKE n as) (TAKE n bs) := by
  induction n generalizing as bs with
  | zero => simp [TAKE,LIST_REL]
  | succ n ih =>
    cases as <;> cases bs <;> simp [TAKE,LIST_REL] at hr ⊢
    exact ⟨hr.1,ih hr.2⟩

theorem rel_drop {as : List α} {bs : List β} (hr : LIST_REL R as bs) (n : Nat) :
    LIST_REL R (DROP n as) (DROP n bs) := by
  induction n generalizing as bs with
  | zero => exact hr
  | succ n ih =>
    cases as <;> cases bs <;> simp [DROP,LIST_REL] at hr ⊢
    exact ih hr.2

theorem rel_append {as cs : List α} {bs ds : List β} (hr : LIST_REL R as bs)
    (ht : LIST_REL R cs ds) : LIST_REL R (as ++ cs) (bs ++ ds) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [LIST_REL] at hr ⊢; exact ht
  | cons a as ih =>
    cases bs <;> simp [LIST_REL] at hr ⊢
    exact ⟨hr.1,ih hr.2⟩

theorem copy_new (as : List α) (off len : Int) :
    semanticPrimitives.copy_array (as,off) len none =
      if off < 0 ∨ len < 0 ∨ (LENGTH as : Int) < off + len then none
      else some (TAKE (Num len) (DROP (Num off) as)) := by
  rw [semanticPrimitives.copy_array]
  by_cases ho : off < 0
  · simp [ho]
  by_cases hl : len < 0
  · simp [hl]
  have hp : ¬off + len < 0 := by omega
  have he := num_cast (i := off+len) (by omega)
  simp only [I,ABS,if_neg ho,if_neg hl,if_neg hp]
  split <;> split <;> first | rfl | omega

theorem copy_write (as ds : List α) (off len dst : Int) :
    semanticPrimitives.copy_array (as,off) len (some (ds,dst)) =
      if off < 0 ∨ len < 0 ∨ (LENGTH as : Int) < off + len ∨
          dst < 0 ∨ (LENGTH ds : Int) < dst + len then none
      else some (TAKE (Num dst) ds ++ TAKE (Num len) (DROP (Num off) as) ++ DROP (Num (dst+len)) ds) := by
  rw [semanticPrimitives.copy_array]
  by_cases ho : off < 0
  · simp [ho]
  by_cases hl : len < 0
  · simp [hl]
  by_cases hd : dst < 0
  · simp [hd]
  have hp : ¬off + len < 0 := by omega
  have hq : ¬dst + len < 0 := by omega
  have he := num_cast (i := off+len) (by omega)
  have hf := num_cast (i := dst+len) (by omega)
  simp only [I,ABS,if_neg ho,if_neg hl,if_neg hd,if_neg hp,if_neg hq]
  repeat' first | rfl | split | omega

theorem vars3 {a b c : closSem.v} :
    closSem.evaluate ([Var tr 0,Var tr 1,Var tr 2],a :: b :: c :: env,t) =
      (.Rval [a,b,c],t) := by
  have h : closSem.evaluate ([Var tr 1,Var tr 2],a :: b :: c :: env,t) = (.Rval [b,c],t) :=
    eval_pair (eval_var (by simp)) (eval_var (by simp))
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,eval_var (by simp)]
  dsimp only
  rw [h]; rfl

theorem vars5 {a b c d e : closSem.v} :
    closSem.evaluate ([Var tr 0,Var tr 1,Var tr 2,Var tr 3,Var tr 4],a :: b :: c :: d :: e :: env,t) =
      (.Rval [a,b,c,d,e],t) := by
  have h : closSem.evaluate ([Var tr 3,Var tr 4],a :: b :: c :: d :: e :: env,t) = (.Rval [d,e],t) :=
    eval_pair (eval_var (by simp)) (eval_var (by simp))
  iterate 3
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,eval_var (by simp)]
    dsimp only
  rw [h]; rfl

theorem eval_store {xs : List exp} {vs : List closSem.v} {s t' : closSem.state κ φ} {v : closSem.v}
    (he : closSem.evaluate (xs,env,s) = (.Rval vs,t))
    (hi : o ≠ .Install) (hf : o ≠ .ThunkOp .ForceThunk)
    (hd : closSem.do_app o (REVERSE vs) t = .Rval (v,t')) :
    closSem.evaluate ([Op tr o xs],env,s) = (.Rval [v],t') := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
  simp [he,hi,hf,hd]
end


section
open closLang
variable {κ φ : Type} {s : closSem.state κ φ} {env : List closSem.v} {tr : tra}

theorem bytes_new {src : closSem.v} {n : Nat} {len off : Int}
    (hc : ∀ i, closSem.do_app (.MemOp (.BoundsCheckByte True)) [src,.Number i] s =
      .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (n : Int)),s))
    (hw : closSem.smallnum_witness_length s.refs src = some (32*n)) :
    closSem.evaluate ([CopyByteStr tr],.Number len :: .Number off :: src :: env,s) =
    if off < 0 ∨ len < 0 ∨ (n : Int) < off + len then
      (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),s)
    else closSem.evaluate ([Op tr (.MemOp (.CopyByte True)) [Var tr 0,Var tr 1,Var tr 2]],
      .Number len :: .Number off :: src :: env,s) := by
  let db : List closSem.v := .Number len :: .Number off :: src :: env
  have v0 : closSem.evaluate ([Var tr 0],db,s) = (.Rval [.Number len],s) := eval_var (by simp [db])
  have v1 : closSem.evaluate ([Var tr 1],db,s) = (.Rval [.Number off],s) := eval_var (by simp [db])
  have v2 : closSem.evaluate ([Var tr 2],db,s) = (.Rval [src],s) := eval_var (by simp [db])
  rw [CopyByteStr,eval_if (eval_op (eval_pair v0 v2) (by simp) (by simp) (hc len)),
    eval_if (eval_op (eval_pair v1 v2) (by simp) (by simp) (hc off)),eval_subscript]
  split
  case isFalse => split <;> first | rfl | omega
  rename_i hl
  split
  case isFalse => split <;> first | rfl | omega
  rename_i ho
  have args : closSem.evaluate ([Var tr 2,Var tr 0,Var tr 1],db,s) =
      (.Rval [src,.Number len,.Number off],s) := by
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,v2]
    simp [eval_pair v0 v1,HD]
  have bound : backendProps.unsafe_index_bound (closSem.smallnum_witness_length s.refs) [src] =
      some (some (32*n)) := by simp [backendProps.unsafe_index_bound,hw,OPTION_MAP]
  have ha : backendProps.bounded_smallnum_app (some (32*n)) .SmallAdd off len = some (.inl (off+len)) := by
    simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,semanticPrimitives.index_in_bounds]
    (repeat' split) <;> first | rfl | omega
  have add : closSem.evaluate ([Op tr (.IntOp (.Smallnum .SmallAdd))
      [Var tr 2,Var tr 0,Var tr 1]],db,s) = (.Rval [.Number (off+len)],s) :=
    eval_small (w := [src]) args bound ha
  rw [eval_if (eval_op (eval_pair add v2) (by simp) (by simp) (hc (off+len)))]
  repeat' first | rfl | exact eval_subscript | split | omega

theorem bytes_write {src : closSem.v} {n : Nat} {len off : Int}
    {dst : Nat} {flag : Prop} {d : Int} {ds : List word8}
    (hc : ∀ i, closSem.do_app (.MemOp (.BoundsCheckByte True)) [src,.Number i] s =
      .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (n : Int)),s))
    (hw : closSem.smallnum_witness_length s.refs src = some (32*n))
    (hd : FLOOKUP s.refs dst = some (.ByteArray ds)) :
    closSem.evaluate ([CopyByteAw8 tr],.Number d :: .RefPtr flag dst :: .Number len :: .Number off :: src :: env,s) =
    if off < 0 ∨ len < 0 ∨ (n : Int) < off + len ∨ d < 0 ∨ (LENGTH ds : Int) < d + len then
      (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])),s)
    else closSem.evaluate ([Op tr (.MemOp (.CopyByte False)) [Var tr 0,Var tr 1,Var tr 2,Var tr 3,Var tr 4]],
      .Number d :: .RefPtr flag dst :: .Number len :: .Number off :: src :: env,s) := by
  let db : List closSem.v := .Number d :: .RefPtr flag dst :: .Number len :: .Number off :: src :: env
  have v0 : closSem.evaluate ([Var tr 0],db,s) = (.Rval [.Number d],s) := eval_var (by simp [db])
  have v1 : closSem.evaluate ([Var tr 1],db,s) = (.Rval [.RefPtr flag dst],s) := eval_var (by simp [db])
  have v2 : closSem.evaluate ([Var tr 2],db,s) = (.Rval [.Number len],s) := eval_var (by simp [db])
  have v3 : closSem.evaluate ([Var tr 3],db,s) = (.Rval [.Number off],s) := eval_var (by simp [db])
  have v4 : closSem.evaluate ([Var tr 4],db,s) = (.Rval [src],s) := eval_var (by simp [db])
  rw [CopyByteAw8,eval_if (eval_op (eval_pair v2 v4) (by simp) (by simp) (hc len)),
    eval_if (eval_op (eval_pair v3 v4) (by simp) (by simp) (hc off)),eval_subscript]
  split
  case isFalse => split <;> first | rfl | omega
  rename_i hl
  split
  case isFalse => split <;> first | rfl | omega
  rename_i ho
  have args : closSem.evaluate ([Var tr 4,Var tr 2,Var tr 3],db,s) =
      (.Rval [src,.Number len,.Number off],s) := by
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,v4]
    simp [eval_pair v2 v3,HD]
  have bound : backendProps.unsafe_index_bound (closSem.smallnum_witness_length s.refs) [src] =
      some (some (32*n)) := by simp [backendProps.unsafe_index_bound,hw,OPTION_MAP]
  have ha : backendProps.bounded_smallnum_app (some (32*n)) .SmallAdd off len = some (.inl (off+len)) := by
    simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,semanticPrimitives.index_in_bounds]
    (repeat' split) <;> first | rfl | omega
  have add : closSem.evaluate ([Op tr (.IntOp (.Smallnum .SmallAdd))
      [Var tr 4,Var tr 2,Var tr 3]],db,s) = (.Rval [.Number (off+len)],s) :=
    eval_small (w := [src]) args bound ha
  rw [eval_if (eval_op (eval_pair add v4) (by simp) (by simp) (hc (off+len)))]
  have neg : closSem.evaluate ([Op tr (.IntOp .Less) [Op tr (.IntOp (.Const 0)) [],Var tr 0]],db,s) =
      (.Rval [closSem.Boolv (d < 0)],s) := eval_int (by simp) (eval_pair eval_const v0) rfl
  have plus : closSem.evaluate ([Op tr (.IntOp .Add) [Var tr 2,Var tr 0]],db,s) =
      (.Rval [.Number (d+len)],s) := eval_int (by simp) (eval_pair v2 v0) rfl
  have dest : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.RefPtr flag dst,.Number (d+len)] s =
      .Rval (closSem.Boolv (0 ≤ d+len ∧ d+len ≤ (LENGTH ds : Int)),s) := by simp [closSem.do_app,hd]
  rw [eval_if neg,eval_if (eval_op (eval_pair plus v1) (by simp) (by simp) dest)]
  repeat' first | rfl | exact eval_subscript | split | omega

end

theorem map_ws_chars (bs : List word8) :
    MAP (n2w ∘ ORD) (semanticPrimitives.ws_to_chars bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (n2w (ORD (CHR (w2n b))) : word8) :: MAP (n2w ∘ ORD) (semanticPrimitives.ws_to_chars bs) = b :: bs
    rw [misc.n2w_ORD_CHR_w2n_simp,ih]

theorem chars_ws_map (cs : List char) :
    semanticPrimitives.chars_to_ws cs = MAP (n2w ∘ ORD) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : Num (ORD c : Int) = ORD c := Int.ofNat_inj.mp (num_cast (Int.natCast_nonneg _))
    change (i2w (ORD c : Int) : word8) :: semanticPrimitives.chars_to_ws cs =
      n2w (ORD c) :: MAP (n2w ∘ ORD) cs
    rw [i2w,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),h,ih]

theorem map_slice (cs : List char) (off n : Nat) :
    MAP (n2w ∘ ORD) (TAKE n (DROP off cs)) =
      TAKE n (DROP off (MAP (n2w ∘ ORD) cs : List word8)) := by
  simp [MAP,TAKE,DROP]

theorem bytes_write_map (cs : List char) (ds : List word8) (d n : Nat) :
    semanticPrimitives.chars_to_ws (TAKE d (semanticPrimitives.ws_to_chars ds) ++ cs ++
        DROP n (semanticPrimitives.ws_to_chars ds)) =
      TAKE d ds ++ MAP (n2w ∘ ORD) cs ++ DROP n ds := by
  have h := map_ws_chars ds
  unfold MAP at h
  rw [chars_ws_map]
  simp only [MAP,List.map_append,TAKE,DROP,List.map_take,List.map_drop,h]

end Aux.M9PartC
