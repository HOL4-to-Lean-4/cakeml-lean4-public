/-
  Auxiliary (milestone 7, part E): evaluation rules, certificates of basis functions and a syntax directed
  tactic for the certificates of the s-expression reader and writer (`AstSexpProg`).
-/
import CakeML.Aux.M7PartE.IntCerts
import CakeML.Aux.M7PartE.ListCerts
import CakeML.Basis.Pure.AstSexp
import CakeML.Basis.AstProg

noncomputable section
open Classical
namespace Aux.M7PartE
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open SexpProg (SEXP_TYPE)
open AstProg
open mlsexp (sexp)
open mllist (nth)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type} {env : sem_env v} {a b c d e : exp}

/-! the list instances inside the recursive type relations -/

theorem sexp_list : SexpProg.Aux.SEXP_TYPE_list = LIST_TYPE SEXP_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [SexpProg.Aux.SEXP_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [SexpProg.Aux.SEXP_TYPE_list, LIST_TYPE, ih]

theorem ast_t_list : AstProg.Aux.AST_T_TYPE_list = LIST_TYPE AST_T_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.AST_T_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [AstProg.Aux.AST_T_TYPE_list, LIST_TYPE, ih]

theorem pat_list : AstProg.Aux.PAT_TYPE_list = LIST_TYPE PAT_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.PAT_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [AstProg.Aux.PAT_TYPE_list, LIST_TYPE, ih]

theorem shape_list : AstProg.Aux.SHAPE_ASSERT_TYPE_list = LIST_TYPE SHAPE_ASSERT_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.SHAPE_ASSERT_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [AstProg.Aux.SHAPE_ASSERT_TYPE_list, LIST_TYPE, ih]

theorem exp_list : AstProg.Aux.EXP_TYPE_list = LIST_TYPE EXP_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.EXP_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [AstProg.Aux.EXP_TYPE_list, LIST_TYPE, ih]

theorem exp_pes : AstProg.Aux.EXP_TYPE_pes = LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.EXP_TYPE_pes, LIST_TYPE]
  | cons x l ih =>
    obtain ⟨p, q⟩ := x
    funext u; simp only [AstProg.Aux.EXP_TYPE_pes, AstProg.Aux.EXP_TYPE_pe, LIST_TYPE, PAIR_TYPE, ih]

theorem exp_funs : AstProg.Aux.EXP_TYPE_funs =
    LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.EXP_TYPE_funs, LIST_TYPE]
  | cons x l ih =>
    obtain ⟨p, q, r⟩ := x
    funext u
    simp only [AstProg.Aux.EXP_TYPE_funs, AstProg.Aux.EXP_TYPE_fun, AstProg.Aux.EXP_TYPE_arg, LIST_TYPE,
      PAIR_TYPE, ih]

theorem dec_list : AstProg.Aux.DEC_TYPE_list = LIST_TYPE DEC_TYPE := by
  funext l
  induction l with
  | nil => funext u; simp only [AstProg.Aux.DEC_TYPE_list, LIST_TYPE]
  | cons x l ih => funext u; simp only [AstProg.Aux.DEC_TYPE_list, LIST_TYPE, ih]

theorem listP {T U : α → v → Prop} {x : α} (h : T = U) (g : Eval env e (U x)) : Eval env e (T x) := h ▸ g

/-! rules -/

theorem atomE {s : mlstring}
    (h : getName env.c (Long (mlit "Sexp") (Short (mlit "Atom"))) = some (1, TypeStamp (mlit "Atom") 16 0))
    (ha : Eval env a (STRING_TYPE s)) :
    Eval env (ast.Con (some (Long (mlit "Sexp") (Short (mlit "Atom")))) [a]) (SEXP_TYPE (.Atom s)) :=
  con1 h ha fun u hu => by rw [SEXP_TYPE]; exact ⟨u, rfl, hu⟩

theorem exprE {l : List sexp}
    (h : getName env.c (Long (mlit "Sexp") (Short (mlit "Expr"))) = some (1, TypeStamp (mlit "Expr") 16 1))
    (ha : Eval env a (LIST_TYPE SEXP_TYPE l)) :
    Eval env (ast.Con (some (Long (mlit "Sexp") (Short (mlit "Expr")))) [a]) (SEXP_TYPE (.Expr l)) :=
  con1 h ha fun u hu => by rw [SEXP_TYPE, sexp_list]; exact ⟨u, rfl, hu⟩

theorem iteE {T : α → v → Prop} {p : Prop} {_ : Decidable p} {x y : α} (h : Eval env a (BOOL p))
    (g : p → Eval env b (T x)) (k : ¬p → Eval env c (T y)) : Eval env (ast.If a b c) (T (if p then x else y)) :=
  ifE h (fun h => by rw [if_pos h]; exact g h) (fun h => by rw [if_neg h]; exact k h)

theorem ditE {T : α → v → Prop} {p : Prop} {_ : Decidable p} {x : p → α} {y : ¬p → α}
    (h : Eval env a (BOOL p)) (g : ∀ h : p, Eval env b (T (x h))) (k : ∀ h : ¬p, Eval env c (T (y h))) :
    Eval env (ast.If a b c) (T (if h : p then x h else y h)) :=
  ifE h (fun h => by rw [dif_pos h]; exact g h) (fun h => by rw [dif_neg h]; exact k h)

theorem guardE {B : β → v → Prop} {p : Prop} {m : Option β} (h : Eval env a (BOOL p))
    (g : p → Eval env b (OPTION_TYPE B m)) (k : Eval env c (OPTION_TYPE B none)) :
    Eval env (ast.If a b c) (OPTION_TYPE B (OPTION_IGNORE_BIND (OPTION_GUARD p) m)) := by
  refine ifE h (fun h => ?_) (fun h => ?_)
  · rw [OPTION_GUARD, if_pos h]; exact g h
  · rw [OPTION_GUARD, if_neg h]; exact k

theorem optSome {A : α → v → Prop} {Q : v → Prop} {n : mlstring} {o : Option α} {x : α} (ho : o = some x)
    (h0 : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0))
    (h1 : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (h : Eval env a (OPTION_TYPE A o)) (g : ∀ u, A x u → Eval (bindAll [(n, u)] env) e Q) :
    Eval env (ast.Mat a [(ast.Pcon (some (Short (mlit "None"))) [], d),
      (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar n], e)]) Q := by
  subst ho
  refine matE h ?_
  rintro w ⟨u, rfl, hu⟩
  refine ⟨[(n, u)], e, ?_, g u hu⟩
  simp only [pick, pm, h0, h1]
  rfl

theorem optNone {A : α → v → Prop} {Q : v → Prop} {n : mlstring} {o : Option α} (ho : o = none)
    (h0 : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0))
    (h1 : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (h : Eval env a (OPTION_TYPE A o)) (g : Eval (bindAll [] env) d Q) :
    Eval env (ast.Mat a [(ast.Pcon (some (Short (mlit "None"))) [], d),
      (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar n], e)]) Q := by
  subst ho
  refine matE h ?_
  rintro w rfl
  refine ⟨[], d, ?_, g⟩
  simp only [pick, pm, allFine, h0, h1]
  rfl

theorem bindE {A : α → v → Prop} {B : β → v → Prop} {n : mlstring} {o : Option α} {f : α → Option β}
    (h0 : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0))
    (h1 : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (h : Eval env a (OPTION_TYPE A o))
    (g : ∀ x u, o = some x → A x u → Eval (bindAll [(n, u)] env) e (OPTION_TYPE B (f x))) :
    Eval env (ast.Mat a [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []),
      (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar n], e)]) (OPTION_TYPE B (OPTION_BIND o f)) := by
  cases ho : o with
  | none => exact optNone ho h0 h1 h (noneE h0)
  | some x => exact optSome ho h0 h1 h fun u hu => g x u ho hu

theorem pairMatE {A : α → v → Prop} {B : β → v → Prop} {Q : v → Prop} {n1 n2 : mlstring} {x : α × β}
    (h : Eval env a (PAIR_TYPE A B x))
    (hn : nodup (pat_bindings (ast.Pcon none [ast.Pvar n1, ast.Pvar n2])) = true)
    (g : ∀ y z u w, x = (y, z) → A y u → B z w → Eval (bindAll [(n2, w), (n1, u)] env) e Q) :
    Eval env (ast.Mat a [(ast.Pcon none [ast.Pvar n1, ast.Pvar n2], e)]) Q := by
  obtain ⟨y, z⟩ := x
  refine matE h ?_
  rintro w ⟨u, w, rfl, hu, hw⟩
  refine ⟨[(n2, w), (n1, u)], e, ?_, g y z u w rfl hu hw⟩
  rw [pick, hn]
  rfl

theorem app2E {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {f : α → β → γ} {x : α} {y : β}
    {n : «namespace».id mlstring mlstring} {w : v} (h : Arrow A (Arrow B C) f w)
    (hn : getName env.v n = some w) (hb : Eval env b (B y)) (ha : Eval env a (A x)) :
    Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var n, a], b]) (C (f x y)) :=
  apE (apE (varE hn (arr2 h)) ha) hb

/-- the functions of a recursive closure (keeps the goals small) -/
def closFs : v → List (mlstring × mlstring × exp)
  | .Recclosure _ fs _ => fs
  | _ => []

theorem recE2 {P Q : v → Prop} {V w : v} {f n : mlstring} (hw : w = Recclosure env (closFs V) f)
    (h1 : nodup ((closFs V).map Prod.fst) = true) (h2 : findR f (closFs V) = some (n, e))
    (h : ∀ u, P u → Eval (write n u (recEnv (closFs V) env)) e Q) : Ap P Q w := by
  rw [hw]; exact recE h1 h2 h

/-! words -/

theorem w2n8E {w : word8} (h : Eval env a (WORD w)) :
    Eval env (ast.App (ast.FromTo (ast.WordT ast.W8) ast.IntT) [a]) (NUM (w2n w)) := by
  have := Eval_w2n env a w h
  rwa [if_pos Aux.dimindex_8] at this

theorem w2n64E {w : word64} (h : Eval env a (WORD w)) :
    Eval env (ast.App (ast.FromTo (ast.WordT ast.W64) ast.IntT) [a]) (NUM (w2n w)) := by
  have := Eval_w2n env a w h
  rwa [if_neg (by rw [Aux.dimindex_64]; decide), if_pos Aux.dimindex_64] at this

theorem n2w8E {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (ast.App (ast.FromTo ast.IntT (ast.WordT ast.W8)) [a]) (WORD (n2w n : word8)) := by
  have := Eval_n2w (α := Fin 8) env a n (by rw [Aux.dimindex_8]; decide) h
  rwa [if_pos Aux.dimindex_8] at this

theorem n2w64E {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (ast.App (ast.FromTo ast.IntT (ast.WordT ast.W64)) [a]) (WORD (n2w n : word64)) := by
  have := Eval_n2w (α := Fin 64) env a n (by rw [Aux.dimindex_64]; decide) h
  rwa [if_neg (by rw [Aux.dimindex_64]; decide), if_pos Aux.dimindex_64] at this

theorem lit8E : Eval env (ast.Lit (ast.IntLit 256)) (NUM (dimword (Fin 8))) :=
  congrE (litNum 256 (by decide)) (by rw [dimword, Aux.dimindex_8]; rfl)

theorem lit64E : Eval env (ast.Lit (ast.IntLit 18446744073709551616)) (NUM (dimword (Fin 64))) :=
  congrE (litNum 18446744073709551616 (by decide)) (by rw [dimword, Aux.dimindex_64]; rfl)

/-! functions of the basis; the name `c_M_f` is the certificate of `M.f` -/

theorem length_aux_cert {A : α → v → Prop} : ∀ (l : List α) (n : Nat),
    Ap (LIST_TYPE A l) (Ap (NUM n) (NUM (LENGTH l + n))) ListProg.length_aux_v := by
  intro l
  induction l with
  | nil =>
    intro n
    unfold ListProg.length_aux_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (congrE (varE rfl h2) (Nat.zero_add n).symm)
  | cons x l ih =>
    intro n
    have ih := ih (n + 1)
    unfold ListProg.length_aux_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    refine matV rfl rfl (congrE (apE (apE (varE rfl ih) (varE rfl g2))
      (numAdd (varE rfl h2) (litNum 1 (by decide)))) ?_)
    simp only [LENGTH, List.length_cons]; omega

theorem c_List_length {A : α → v → Prop} : Arrow (LIST_TYPE A) NUM LENGTH ListProg.length_v :=
  clA fun l u h => apE (apE (varE rfl (length_aux_cert l 0)) (varE rfl h)) (litNum 0 (by decide))

theorem hd_cert {A : α → v → Prop} (x : α) (l : List α) : Ap (LIST_TYPE A (x :: l)) (A x) ListProg.hd_v := by
  refine clE fun u h => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h
  exact matV rfl rfl (varE rfl g1)

theorem tl_cert {A : α → v → Prop} (x : α) (l : List α) :
    Ap (LIST_TYPE A (x :: l)) (LIST_TYPE A l) ListProg.tl_v := by
  refine clE fun u h => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h
  exact matV rfl rfl (varE rfl g2)

theorem nth_cert [Nonempty α] {A : α → v → Prop} : ∀ (n : Nat) (l : List α), n < LENGTH l →
    Ap (LIST_TYPE A l) (Ap (NUM n) (A (nth l n))) ListProg.nth_v := by
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons x l =>
      unfold ListProg.nth_v
      refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
      exact ifE (p := 0 = 0) (numEq (varE rfl h2) (litNum 0 (by decide)))
        (fun _ => apE (varE rfl (hd_cert x l)) (varE rfl h1)) (fun e => (e rfl).elim)
  | succ n ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons x l =>
      have ih := ih l (Nat.lt_of_succ_lt_succ hl)
      unfold ListProg.nth_v at ih ⊢
      refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
      exact ifE (p := n + 1 = 0) (numEq (varE rfl h2) (litNum 0 (by decide)))
        (fun e => (Nat.succ_ne_zero n e).elim)
        (fun _ => apE (apE (varE rfl ih) (apE (varE rfl (tl_cert x l)) (varE rfl h1)))
          (numSub (m := n + 1) (n := 1) (by omega) (varE rfl h2) (litNum 1 (by decide))))

theorem nthE [Nonempty α] {A : α → v → Prop} {l : List α} {n : Nat}
    (h : getName env.v (Long (mlit "List") (Short (mlit "nth"))) = some ListProg.nth_v)
    (ha : Eval env a (LIST_TYPE A l)) (hb : Eval env b (NUM n)) (hn : n < LENGTH l) :
    Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "nth"))), a], b])
      (A (nth l n)) := apE (apE (varE h (nth_cert n l hn)) ha) hb

theorem map_cert {A : α → v → Prop} {B : β → v → Prop} (f : α → β) : ∀ l : List α,
    Ap (Arrow A B f) (Ap (LIST_TYPE A l) (LIST_TYPE B (MAP f l))) ListProg.map_1_v := by
  intro l
  induction l with
  | nil =>
    unfold ListProg.map_1_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (nilE rfl)
  | cons x l ih =>
    unfold ListProg.map_1_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (letE (apE (varE rfl (arr1 h1)) (varE rfl g1)) fun w hw =>
      consE rfl (varE rfl hw) (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)))

theorem mapE {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {l : List α}
    (h : getName env.v (Long (mlit "List") (Short (mlit "map"))) = some ListProg.map_1_v)
    (hb : Eval env b (LIST_TYPE A l)) (ha : Eval env a (Arrow A B f)) :
    Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), a], b])
      (LIST_TYPE B (MAP f l)) := apE (apE (varE h (map_cert f l)) ha) hb

theorem c_Int_toString : Arrow INT STRING_TYPE mlint.toString IntProg.tostring_v := tostring_cert
theorem c_Int_fromString : Arrow STRING_TYPE (OPTION_TYPE INT) mlint.fromString IntProg.fromstring_v :=
  fromstring_cert

theorem c_Int_fromNatString :
    Arrow STRING_TYPE (OPTION_TYPE NUM) mlint.fromNatString IntProg.fromnatstring_v := by
  refine clA fun s u h => ?_
  have e : mlint.fromNatString s =
      OPTION_BIND (mlint.fromString s) (fun i => if 0 ≤ i then some (Num i) else none) := by
    rw [mlint.fromNatString]
    cases mlint.fromString s <;> rfl
  rw [e]
  refine bindE rfl rfl (apE (varE rfl (arr1 fromstring_cert :)) (varE rfl h)) fun i w he hw => ?_
  refine iteE (intLe (intE 0) (varE rfl hw)) (fun h0 => someE rfl (varE rfl ?_)) (fun _ => noneE rfl)
  show w = Litv (ast.IntLit ↑(Num i))
  rw [num_toNat h0, Int.toNat_of_nonneg h0]
  exact hw

theorem c_String_str : Arrow CHAR STRING_TYPE chr_to_str StringProg.chr_to_str_v :=
  clA fun x u h => congrE (implodeE (consE rfl (varE rfl h) (nilE rfl))) rfl

end Aux.M7PartE
end

/-! the tactic -/

namespace Aux.M7PartE
open Lean Elab Tactic Meta

/-- the parts of a name `Short (mlit s)` or `Long (mlit m) (Short (mlit s))` -/
def sxName (e : Expr) : MetaM (List String) := do
  let lit (t : Expr) : MetaM String :=
    match t with
    | .app _ (.lit (.strVal s)) => pure s
    | _ => throwError "sx: not a name {t}"
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some (.str _ "Short") => return [← lit args.back!]
  | some (.str _ "Long") => return [← lit args[args.size - 2]!, ← lit args.back!.appArg!]
  | _ => throwError "sx: not a name {e}"

def sxHead (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some (.str _ s) => s
  | _ => ""

/-- like `refine`; implicit arguments that are still unknown are determined by later goals -/
elab "sx_refine" e:term : tactic => withMainContext do
  let g ← getMainGoal
  let (val, gs) ← elabTermWithHoles e (some (← g.getType)) (← getMainTag) (allowNaturalHoles := true)
  g.assign val
  let gs ← gs.filterM fun m => return (← m.getKind).isSyntheticOpaque
  replaceMainGoal gs

/-- evaluate the code of the goal `Eval env e P`, directed by the syntax of `e` -/
syntax "sx" : tactic
/-- the recursive call is on a smaller argument -/
syntax "sx_dec" : tactic

/-- the step for an application of a function to one or two arguments -/
elab "sx_call" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let e := t.getAppArgs[1]!
  let some (_, [f, _]) := e.appArg!.listLit? | throwError "sx: application {e}"
  let f ← whnf f
  let two := sxHead f == "App"
  let fn ← if two then
      let some (_, [f1, _]) := f.appArg!.listLit? | throwError "sx: application {f}"
      whnf f1
    else pure f
  let key := "_".intercalate (← sxName fn.appArg!)
  if key == "List_nth" then
    evalTactic (← `(tactic| (sx_refine nthE rfl ?_ ?_ (by omega) <;> sx)))
  else if key == "List_map" then
    evalTactic (← `(tactic| (sx_refine mapE rfl ?_ ?_; (· sx); sx)))
  else
    let hyp := Name.mkSimple ("ih_" ++ key)
    if ((← getLCtx).findFromUserName? hyp).isSome then
      let h := mkIdent hyp
      evalTactic (← `(tactic| (sx_refine apE (varE rfl ($h _ ?_)) ?_; (· sx_dec); sx)))
    else
      let cn := `Aux.M7PartE ++ Name.mkSimple ("c_" ++ key)
      if (← getEnv).contains cn then
        let h := mkIdent cn
        if two then
          evalTactic (← `(tactic| (sx_refine app2E $h rfl ?_ ?_; (· sx); sx)))
        else
          evalTactic (← `(tactic| (sx_refine apE (varE rfl (arr1 $h :)) ?_; sx)))
      else
        evalTactic (← `(tactic| (sx_refine apE (varE rfl (arr1 (by assumption))) ?_; sx)))

/-- a function used as a value -/
elab "sx_fnvar" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let e ← whnf t.getAppArgs[1]!
  let key := "_".intercalate (← sxName e.appArg!)
  let h := mkIdent (`Aux.M7PartE ++ Name.mkSimple ("c_" ++ key))
  evalTactic (← `(tactic| exact varE rfl $h))

/-- a match on an option whose value is a dependent `match` -/
elab "sx_split" : tactic => do
  let g ← getMainGoal
  let gs ← evalTacticAt (← `(tactic| split)) g
  for g1 in gs do
    g1.withContext do
      let mut h? : Option FVarId := none
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          match (← instantiateMVars d.type).eq? with
          | some (ty, _, _) => if (← whnfR ty).getAppFn.isConstOf ``Option then h? := some d.fvarId
          | none => pure ()
      let some h := h? | throwError "sx: no equation after split"
      let hs ← Term.exprToSyntax (mkFVar h)
      setGoals [g1]
      evalTactic (← `(tactic| first
        | (sx_refine optNone $hs rfl rfl ?_ ?_; (· sx); sx)
        | (sx_refine optSome $hs rfl rfl ?_ ?_; (· sx); intro u hu; sx)))
      let rest ← getUnsolvedGoals
      unless rest.isEmpty do throwError "sx: goals left {rest}"
  setGoals []

elab "sx_core" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``ml_translator.Eval && args.size == 3 do throwError "sx: not Eval: {t}"
  let e ← whnf args[1]!
  let mut P := args[2]!.headBeta.eta
  -- the list instances
  let lemmas : List (Name × Name) := [(``SexpProg.Aux.SEXP_TYPE_list, ``sexp_list),
    (``AstProg.Aux.AST_T_TYPE_list, ``ast_t_list), (``AstProg.Aux.PAT_TYPE_list, ``pat_list),
    (``AstProg.Aux.SHAPE_ASSERT_TYPE_list, ``shape_list), (``AstProg.Aux.EXP_TYPE_list, ``exp_list),
    (``AstProg.Aux.EXP_TYPE_pes, ``exp_pes), (``AstProg.Aux.EXP_TYPE_funs, ``exp_funs),
    (``AstProg.Aux.DEC_TYPE_list, ``dec_list)]
  let hd := P.getAppFn.constName?.getD .anonymous
  if let some l := lemmas.lookup hd then
    let g1 ← g.replaceTargetDefEq (mkAppN t.getAppFn #[args[0]!, e, P])
    replaceMainGoal [g1]
    evalTactic (← `(tactic| (refine listP $(mkIdent l) ?_; sx)))
    return
  let mut r : String := ""
  let mut isMatch := false
  if hd == ``std_prelude.OPTION_TYPE || hd == ``SexpProg.SEXP_TYPE then
    let v ← whnfCore P.appArg!
    P := mkApp P.appFn! v
    r := sxHead v
    isMatch := (← matchMatcherApp? v).isSome
  let g1 ← g.replaceTargetDefEq (mkAppN t.getAppFn #[args[0]!, e, P])
  replaceMainGoal [g1]
  match sxHead e with
  | "Ident" => evalTactic (← `(tactic| first | exact varE rfl (by assumption) | sx_fnvar))
  | "Lit" =>
    evalTactic (← `(tactic| first
      | exact strE _ | exact lit8E | exact lit64E | exact litNum _ (by decide) | exact intE _))
  | "Fun" => evalTactic (← `(tactic| (refine funA fun x u hu => ?_; sx)))
  | "Log" => evalTactic (← `(tactic| (refine andE ?_ ?_ <;> sx)))
  | "If" =>
    match r with
    | "ite" => evalTactic (← `(tactic| (refine iteE ?_ (fun _ => ?_) (fun _ => ?_) <;> sx)))
    | "dite" => evalTactic (← `(tactic| (refine ditE ?_ (fun _ => ?_) (fun _ => ?_) <;> sx)))
    | "OPTION_IGNORE_BIND" => evalTactic (← `(tactic| (refine guardE ?_ (fun _ => ?_) ?_ <;> sx)))
    | _ => throwError "sx: conditional with value {P}"
  | "Mat" =>
    let s ← whnf e.appFn!.appArg!
    if sxHead s == "Ident" then
      let ps ← whnf e.appArg!
      unless ps.isAppOfArity ``List.cons 3 do throwError "sx: match without branches"
      let br ← whnf ps.appFn!.appArg!
      let p ← whnf br.appFn!.appArg!
      if sxHead p == "Pcon" && sxHead (← whnf p.appFn!.appArg!) == "none" then
        let g0 ← getMainGoal
        let s0 ← saveState
        try
          evalTactic (← `(tactic| (refine pairMatE (varE rfl (by assumption)) rfl ?_
                                   intro y z u w hx h1 h2
                                   cases hx)))
        catch _ =>
          restoreState s0
          setGoals [g0]
          evalTactic (← `(tactic| refine matV rfl rfl ?_))
      else evalTactic (← `(tactic| refine matV rfl rfl ?_))
      evalTactic (← `(tactic| sx))
    else if r == "OPTION_BIND" then
      evalTactic (← `(tactic| (sx_refine bindE rfl rfl ?_ ?_; (· sx); intro x u he hu; sx)))
    else if isMatch then evalTactic (← `(tactic| sx_split))
    else throwError "sx: match with value {P}"
  | "Con" =>
    let o := e.appFn!.appArg!
    let some (_, cs) := e.appArg!.listLit? | throwError "sx: constructor {e}"
    if sxHead o == "none" then
      if cs.isEmpty then evalTactic (← `(tactic| exact unitE))
      else evalTactic (← `(tactic| (refine pairE ?_ ?_ <;> sx)))
    else
      match ← sxName o.appArg! with
      | ["None"] => evalTactic (← `(tactic| exact noneE rfl))
      | ["Some"] => evalTactic (← `(tactic| (refine someE rfl ?_; sx)))
      | ["[]"] => evalTactic (← `(tactic| exact nilE rfl))
      | ["::"] => evalTactic (← `(tactic| (refine consE rfl ?_ ?_ <;> sx)))
      | ["Sexp", "Atom"] => evalTactic (← `(tactic| (refine atomE rfl ?_; sx)))
      | ["Sexp", "Expr"] => evalTactic (← `(tactic| (refine exprE rfl ?_; sx)))
      | _ =>
        match cs.length with
        | 0 => evalTactic (← `(tactic| exact con0 rfl rfl))
        | 1 => evalTactic (← `(tactic| (refine con1 rfl ?_ (fun x h1 => ⟨x, rfl, h1⟩); sx)))
        | 2 => evalTactic (← `(tactic|
            (refine con2 rfl ?_ ?_ (fun x y h1 h2 => ⟨x, y, rfl, h1, h2⟩) <;> sx)))
        | 3 => evalTactic (← `(tactic|
            (refine con3 rfl ?_ ?_ ?_ (fun x y z h1 h2 h3 => ⟨x, y, z, rfl, h1, h2, h3⟩) <;> sx)))
        | _ => evalTactic (← `(tactic|
            (refine con4 rfl ?_ ?_ ?_ ?_ (fun x y z w h1 h2 h3 h4 => ⟨x, y, z, w, rfl, h1, h2, h3, h4⟩) <;> sx)))
  | "App" =>
    let o ← whnf e.appFn!.appArg!
    match sxHead o with
    | "Opapp" => evalTactic (← `(tactic| sx_call))
    | "Test" => evalTactic (← `(tactic| first
        | (refine strEq ?_ ?_ <;> sx) | (refine numEq ?_ ?_ <;> sx) | (refine numLt ?_ ?_ <;> sx)))
    | "Strlen" => evalTactic (← `(tactic| (refine strlenE ?_; sx)))
    | "Strsub" => evalTactic (← `(tactic| (refine strsubE ?_ ?_ (by omega) <;> sx)))
    | "FromTo" => evalTactic (← `(tactic| (first
        | refine w2n8E ?_ | refine w2n64E ?_ | refine n2w8E ?_ | refine n2w64E ?_
        | exact varE rfl (by assumption)) <;> sx))
    | s => throwError "sx: operator {s}"
  | s => throwError "sx: expression {s}"

macro_rules | `(tactic| sx) => `(tactic| sx_core)

macro_rules | `(tactic| sx_dec) => `(tactic| first
  | exact Nat.lt_of_lt_of_le (ast_sexp.Aux.tagged_lt ‹ast_sexp.dest_tagged _ = some _›
      (ast_sexp.Aux.lt_length (‹_ ∧ HOL.LENGTH _ = _›).2 (by decide))) (Nat.le_of_lt_succ (by assumption))
  | exact Nat.lt_of_lt_of_le (Nat.lt_trans (ast_sexp.Aux.expr_lt ‹ast_sexp.dest_expr _ = some _›)
      (ast_sexp.Aux.tagged_lt ‹ast_sexp.dest_tagged _ = some _›
        (ast_sexp.Aux.lt_length (‹_ ∧ HOL.LENGTH _ = _›).2 (by decide)))) (Nat.le_of_lt_succ (by assumption))
  | (refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ (by assumption))
     exact Nat.lt_trans (Nat.lt_trans
      (ast_sexp.Aux.nth_lt (ast_sexp.Aux.lt_length ‹HOL.LENGTH _ = _› (by decide)))
      (ast_sexp.Aux.expr_lt ‹ast_sexp.dest_expr _ = some _›)) (by simp <;> omega))
  | (have hle := Nat.le_of_lt_succ ‹_ < _ + 1›; simp at hle ⊢; omega))

/-- the certificate `c_f` for a goal about the value `f_v` -/
elab "sx_thm" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (.str _ s) := t.appArg!.getAppFn.constName? | throwError "sx_thm: {t}"
  let h := mkIdent (`Aux.M7PartE ++ Name.mkSimple ("c_" ++ (s.dropEnd 2).toString))
  evalTactic (← `(tactic| exact $h))

/-- take a value of a data type apart: `sx_inv h T` for `h : T x u` -/
macro "sx_inv" h:ident t:ident : tactic => `(tactic| (
  rw [$t:ident] at $h:ident
  try simp only [sexp_list, ast_t_list, pat_list, shape_list, exp_list, exp_pes, exp_funs, dec_list] at $h:ident
  first
  | (have he : _ = _ := $h:ident; clear $h:ident; subst he)
  | (rcases $h:ident with ⟨w1, hw, h1⟩; have he : _ = _ := hw; clear hw; subst he)
  | (rcases $h:ident with ⟨w1, w2, hw, h1, h2⟩; have he : _ = _ := hw; clear hw; subst he)
  | (rcases $h:ident with ⟨w1, w2, w3, hw, h1, h2, h3⟩; have he : _ = _ := hw; clear hw; subst he)
  | (rcases $h:ident with ⟨w1, w2, w3, w4, hw, h1, h2, h3, h4⟩; have he : _ = _ := hw; clear hw; subst he)))

/-- a writer without recursion: `sx_from f T` -/
macro "sx_from" f:ident t:ident : tactic => `(tactic| (
  refine Aux.M7PartE.clA fun x u h => ?_
  cases x <;> sx_inv h $t:ident <;> rw [$f:ident] <;> sx))

/-- a reader defined by cases of the s-expression -/
macro "sx_to" f:ident : tactic => `(tactic| (
  refine Aux.M7PartE.clA fun x u h => ?_
  cases x <;> sx_inv h SexpProg.SEXP_TYPE <;> rw [$f:ident] <;> sx))

/-- a function without cases -/
macro "sx_def" f:ident : tactic => `(tactic| (
  refine Aux.M7PartE.clA fun x u h => ?_
  rw [$f:ident]
  sx))

end Aux.M7PartE
