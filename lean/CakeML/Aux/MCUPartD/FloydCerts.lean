/-
  Auxiliary (part D): the certificates of `FloydWarshallProg`.
-/
import CakeML.Aux.MCUPartD.FloydOps

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL cfHeapsBase semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_monad_translator ml_prog
open ml_translator hiding Eq And write_list
open Aux.M7PartE
open floyd_warshallProg
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {γ δ φ : Type} {env : sem_env v} {st : graph} {a : exp}

theorem flo_none (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    ml_translator.Eval env (Con (some (Short (mlit "None"))) []) (floyd_warshallProg.OPTION_TYPE NUM none) :=
  con0 h (rfl : _ = _)

theorem flo_some {n : Nat} (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (ha : ml_translator.Eval env a (NUM n)) :
    ml_translator.Eval env (Con (some (Short (mlit "Some"))) [a]) (floyd_warshallProg.OPTION_TYPE NUM (some n)) :=
  con1 h ha fun w hw => ⟨w, rfl, hw⟩

theorem flo_mk_graph (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) mk_graph mk_graph_v := by
  refine clM fun st w n hn => ?_
  refine bindM (x := set_dim n) (f := fun _ => alloc_adj_mat (n * n) none)
    (flo_set_dim p (var_ok rfl) (varE rfl hn)) fun _ _ _ => ?_
  exact flo_alloc p (var_ok rfl) (numMul (varE rfl hn) (varE rfl hn)) (flo_none rfl)

theorem flo_reind (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE))
      reind reind_v := by
  refine clM fun st w i hi => funM fun st w j hj => ?_
  refine bindM (x := get_dim) (f := fun d => st_ex_return (i * d + j)) (flo_get_dim p (var_ok rfl)) fun d w hd => ?_
  exact retM (numAdd (numMul (varE rfl hi) (varE rfl hd)) (varE rfl hj))

theorem flo_set_weight (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p) (PURE NUM)
      (ArrowM False (GRAPH, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) set_weight set_weight_v := by
  refine clM fun st w i hi => funM fun st w j hj => funM fun st w x hx => ?_
  refine bindM (x := reind i j) (f := fun k => update_adj_mat k (some x))
    (appM (apM rfl (flo_reind p) (varE rfl hi)) (varE rfl hj)) fun k w hk => ?_
  exact flo_update p (cons_ok rfl) (var_ok rfl) (varE rfl hk) (flo_some rfl (varE rfl hx))

theorem flo_get_weight (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p) (PURE NUM)
      (MONAD (floyd_warshallProg.OPTION_TYPE NUM) STATE_EXN_TYPE)) get_weight get_weight_v := by
  refine clM fun st w i hi => funM fun st w j hj => ?_
  refine bindM (x := reind i j) (f := adj_mat_sub)
    (appM (apM rfl (flo_reind p) (varE rfl hi)) (varE rfl hj)) fun k w hk => ?_
  exact flo_sub p (cons_ok rfl) (var_ok rfl) (varE rfl hk)

/-- the relation of the function argument of `st_ex_FOR` and `st_ex_FOREACH` -/
abbrev Act (p : ffi_proj φ) (c : γ → v → Prop) (d : δ → v → Prop) : (γ → M graph δ state_exn) → v → Prop :=
  ArrowP False (GRAPH, p) (PURE c) (MONAD d STATE_EXN_TYPE)

theorem flo_for (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p) (PURE NUM)
      (ArrowM False (GRAPH, p) (PURE (Act p NUM c)) (MONAD UNIT_TYPE STATE_EXN_TYPE))) st_ex_FOR st_ex_for_v := by
  let W : Nat → Nat → (Nat → M graph γ state_exn) → Prop := fun i j f =>
    ArrowP False (GRAPH, p) (PURE (ml_translator.Eq NUM i)) (ArrowM False (GRAPH, p) (PURE (ml_translator.Eq NUM j))
      (ArrowM False (GRAPH, p) (PURE (ml_translator.Eq (Act p NUM c) f)) (MONAD UNIT_TYPE STATE_EXN_TYPE)))
      st_ex_FOR st_ex_for_v
  have body : ∀ i j f (st : graph) (w1 w2 w3 : v), NUM i w1 → NUM j w2 → Act p NUM c f w3 → (i < j → W (i+1) j f) →
      EvalM False (write (mlit "v2") w3 (write (mlit "v4") w2 (write (mlit "v3") w1
        (recEnv [((mlit "st_ex_for"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]) (ast.Con none []) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))])))))]
          (merge_env floyd_warshallProg_env_7 init_env))))) st
        (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]) (ast.Con none []) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))])))
        (MONAD UNIT_TYPE STATE_EXN_TYPE (st_ex_FOR i j f)) (GRAPH, p) := by
    intro i j f st w1 w2 w3 h1 h2 h3 hw
    refine ifM (numGe (varE rfl h1) (varE rfl h2)) (fun h => ?_) (fun h => ?_)
    · refine congrM (f := st_ex_return ()) (retM unitE) ?_
      rw [st_ex_FOR, if_pos h]
    · refine congrM (f := st_ex_bind (f i) fun _ => st_ex_FOR (i+1) j f) ?_ (by rw [st_ex_FOR.eq_def i, if_neg h])
      refine bindM (apM rfl h3 (varE rfl h1)) fun _ w _ => ?_
      exact appEqM (x := f) (appEqM (x := j) (appEqM (x := i+1) (varM rfl (hw (Nat.lt_of_not_le h)))
        (numAdd (varE rfl h1) (litNum 1 (by decide)))) (varE rfl h2)) (varE rfl h3)
  have all : ∀ n i j f, j - i ≤ n → W i j f := by
    intro n
    induction n with
    | zero =>
      intro i j f hn
      refine recM rfl rfl ?_
      rintro _ w1 _ ⟨rfl, h1⟩
      refine funM ?_
      rintro _ w2 _ ⟨rfl, h2⟩
      refine funM ?_
      rintro st w3 _ ⟨rfl, h3⟩
      exact body _ _ _ st w1 w2 w3 h1 h2 h3 fun h => absurd h (by omega)
    | succ n ih =>
      intro i j f hn
      refine recM rfl rfl ?_
      rintro _ w1 _ ⟨rfl, h1⟩
      refine funM ?_
      rintro _ w2 _ ⟨rfl, h2⟩
      refine funM ?_
      rintro st w3 _ ⟨rfl, h3⟩
      exact body _ _ _ st w1 w2 w3 h1 h2 h3 fun h => ih _ _ _ (by omega)
  exact recM rfl rfl fun _ w1 i h1 => funM fun _ w2 j h2 => funM fun st w3 f h3 =>
    body i j f st w1 w2 w3 h1 h2 h3 fun _ => all _ _ _ _ (Nat.le_refl _)

theorem flo_foreach (c : γ → v → Prop) (d : δ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE (LIST_TYPE c)) (ArrowM False (GRAPH, p) (PURE (Act p c d))
      (MONAD UNIT_TYPE STATE_EXN_TYPE)) st_ex_FOREACH st_ex_foreach_v := by
  let W : List γ → (γ → M graph δ state_exn) → Prop := fun l f =>
    ArrowP False (GRAPH, p) (PURE (ml_translator.Eq (LIST_TYPE c) l)) (ArrowM False (GRAPH, p)
      (PURE (ml_translator.Eq (Act p c d) f)) (MONAD UNIT_TYPE STATE_EXN_TYPE)) st_ex_FOREACH st_ex_foreach_v
  have body : ∀ l f (st : graph) (w1 w2 : v), LIST_TYPE c l w1 → Act p c d f w2 → (∀ x xs, l = x :: xs → W xs f) →
      EvalM False (write (mlit "v4") w2 (write (mlit "v5") w1
        (recEnv [((mlit "st_ex_foreach"),(mlit "v5"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_foreach")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]))]))]
          (merge_env floyd_warshallProg_env_8 init_env)))) st
        (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_foreach")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]))])
        (MONAD UNIT_TYPE STATE_EXN_TYPE (st_ex_FOREACH l f)) (GRAPH, p) := by
    intro l f st w1 w2 h1 h2 hw
    cases l with
    | nil =>
      have h1 : w1 = _ := h1
      subst h1
      exact matMV rfl rfl (retM unitE)
    | cons x xs =>
      obtain ⟨u1, u2, rfl, hx, hxs⟩ := h1
      refine matMV rfl rfl ?_
      refine bindM (x := f x) (f := fun _ => st_ex_FOREACH xs f) (apM rfl h2 (varE rfl hx)) fun _ w _ => ?_
      exact appEqM (x := f) (appEqM (x := xs) (varM rfl (hw x xs rfl)) (varE rfl hxs)) (varE rfl h2)
  have all : ∀ l f, W l f := by
    intro l f
    induction l with
    | nil =>
      refine recM rfl rfl ?_
      rintro _ w1 _ ⟨rfl, h1⟩
      refine funM ?_
      rintro st w2 _ ⟨rfl, h2⟩
      exact body _ _ st w1 w2 h1 h2 fun x xs h => by cases h
    | cons y ys ih =>
      refine recM rfl rfl ?_
      rintro _ w1 _ ⟨rfl, h1⟩
      refine funM ?_
      rintro st w2 _ ⟨rfl, h2⟩
      exact body _ _ st w1 w2 h1 h2 fun x xs h => by cases h; exact ih
  exact recM rfl rfl fun _ w1 l h1 => funM fun st w2 f h2 => body l f st w1 w2 h1 h2 fun _ _ _ => all _ _

theorem flo_init_diag (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) init_diag init_diag_v := by
  refine clM fun st w n hn => ?_
  refine appM (f := st_ex_FOR 0 n) (appM (f := st_ex_FOR 0) (apM (x := 0) rfl (flo_for UNIT_TYPE p)
    (litNum 0 (by decide))) (varE rfl hn)) (funP fun st w i hi => ?_)
  exact appM (appM (apM rfl (flo_set_weight p) (varE rfl hi)) (varE rfl hi)) (litNum 0 (by decide))

theorem flo_relax (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p) (PURE NUM)
      (ArrowM False (GRAPH, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) relax relax_v := by
  refine clM fun st w i hi => funM fun st w k hk => funM fun st w j hj => ?_
  refine bindM (appM (apM rfl (flo_get_weight p) (varE rfl hi)) (varE rfl hk)) fun x u hx => ?_
  refine bindM (appM (apM rfl (flo_get_weight p) (varE rfl hk)) (varE rfl hj)) fun y u' hy => ?_
  refine bindM (appM (apM rfl (flo_get_weight p) (varE rfl hi)) (varE rfl hj)) fun z u'' hz => ?_
  cases x with
  | none =>
    have hx : u = _ := hx
    subst hx
    exact matMV rfl rfl (retM unitE)
  | some x =>
    obtain ⟨u1, rfl, hx⟩ := hx
    refine matMV rfl rfl (matM (pairE (varE rfl hy) (varE rfl hz)) ?_)
    rintro _ ⟨r1, r2, rfl, hy, hz⟩
    refine ⟨_, _, rfl, ?_⟩
    cases y with
    | none =>
      have hy : r1 = _ := hy
      subst hy
      exact matMV rfl rfl (retM unitE)
    | some y =>
      obtain ⟨u2, rfl, hy⟩ := hy
      refine matMV rfl rfl ?_
      cases z with
      | none =>
        have hz : r2 = _ := hz
        subst hz
        refine matMV rfl rfl ?_
        refine congrM (f := set_weight i j (x + y)) ?_ rfl
        exact appM (appM (apM rfl (flo_set_weight p) (varE rfl hi)) (varE rfl hj)) (numAdd (varE rfl hx) (varE rfl hy))
      | some z =>
        obtain ⟨u3, rfl, hz⟩ := hz
        refine matMV rfl rfl ?_
        refine ifM (numLt (numAdd (varE rfl hx) (varE rfl hy)) (varE rfl hz)) (fun h => ?_) (fun h => ?_)
        · refine congrM (f := set_weight i j (x + y)) ?_ (if_pos h).symm
          exact appM (appM (apM rfl (flo_set_weight p) (varE rfl hi)) (varE rfl hj))
            (numAdd (varE rfl hx) (varE rfl hy))
        · exact congrM (f := st_ex_return ()) (retM unitE) (if_neg h).symm

theorem flo_floyd_warshall (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) floyd_warshall floyd_warshall_v := by
  refine clM fun st w n hn => ?_
  refine appM (f := st_ex_FOR 0 n) (appM (f := st_ex_FOR 0) (apM (x := 0) rfl (flo_for UNIT_TYPE p)
    (litNum 0 (by decide))) (varE rfl hn)) (funP fun st w k hk => ?_)
  refine appM (f := st_ex_FOR 0 n) (appM (f := st_ex_FOR 0) (apM (x := 0) rfl (flo_for UNIT_TYPE p)
    (litNum 0 (by decide))) (varE rfl hn)) (funP fun st w i hi => ?_)
  refine appM (f := st_ex_FOR 0 n) (appM (f := st_ex_FOR 0) (apM (x := 0) rfl (flo_for UNIT_TYPE p)
    (litNum 0 (by decide))) (varE rfl hn)) (funP fun st w j hj => ?_)
  exact appM (appM (apM rfl (flo_relax p) (varE rfl hi)) (varE rfl hk)) (varE rfl hj)

theorem flo_init_from_ls (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE)
      init_from_ls init_from_ls_v := by
  refine clM fun st w l hl => ?_
  refine bindM (x := get_dim) (flo_get_dim p (var_ok rfl)) fun d w hd => ?_
  refine bindM (x := init_diag d) (f := fun _ => st_ex_FOREACH l fun (i,j,w) => set_weight i j w)
    (apM rfl (flo_init_diag p) (varE rfl hd)) fun _ _ _ => ?_
  refine appM (f := st_ex_FOREACH l) (apM rfl (flo_foreach (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) UNIT_TYPE p)
    (varE rfl hl)) (funP ?_)
  rintro st _ ⟨i, j, x⟩ ⟨w1, _, rfl, hi, w2, w3, rfl, hj, hx⟩
  refine matMV rfl rfl (matMV rfl rfl ?_)
  refine congrM (f := set_weight i j x) ?_ rfl
  exact appM (appM (apM rfl (flo_set_weight p) (varE rfl hi)) (varE rfl hj)) (varE rfl hx)

theorem flo_do_floyd (p : ffi_proj φ) :
    ArrowP False (GRAPH, p) (PURE NUM) (ArrowM False (GRAPH, p)
      (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE)) do_floyd do_floyd_v := by
  refine clM fun st w n hn => funM fun st w l hl => ?_
  refine bindM (x := mk_graph n) (f := fun _ => st_ex_ignore_bind (init_from_ls l) (floyd_warshall n))
    (apM rfl (flo_mk_graph p) (varE rfl hn)) fun _ _ _ => ?_
  refine bindM (x := init_from_ls l) (f := fun _ => floyd_warshall n)
    (apM rfl (flo_init_from_ls p) (varE rfl hl)) fun _ _ _ => ?_
  exact apM rfl (flo_floyd_warshall p) (varE rfl hn)

end Aux.MCUPartD
