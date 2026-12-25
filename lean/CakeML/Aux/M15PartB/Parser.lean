import CakeML.Candle.Overloading.MlKernel.MlHolKernelProg
import CakeML.Candle.Overloading.Monadic.HolKernelPmatch

noncomputable section
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And

namespace Aux.M15PartB

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem parser_reverse :
    Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR) List.reverse ListProg.reverse_v := by
  let p : cfHeapsBase.ffi_proj Unit := (fun _ => FEMPTY, [])
  apply cfApp.app_basic_IMP_Arrow p
  intro xs x hx
  have h := Aux.M6PartD.runReverse p CHAR set_sep.emp xs x hx
  have he (H : cfHeapsBase.hprop) : set_sep.STAR H set_sep.emp = H := by
    rw [Aux.M6PartA.comm, Aux.M6PartA.zero]
  simpa only [cfApp.app, he] using h

theorem parser_list_value (cs : HOL.string) (w : v) :
    LIST_TYPE CHAR cs w ↔ w = LIST_v CHAR_v cs := by
  induction cs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [LIST_TYPE, LIST_v, CHAR, ih]

theorem parser_apply {env : sem_env v} {f a : exp} {P Q : v → Prop}
    (hf : Eval env f (fun u => AppReturns P u Q)) (ha : Eval env a P) :
    Eval env (App Opapp [f,a]) Q :=
  Eval_Arrow (fun _ : Unit => P) (fun _ : Unit => Q) id env f a ()
    (Aux.M5PartA.weaken hf (fun _ h _ => h)) ha

def parser_cases (q c n : exp) : List (pat × exp) :=
  [(Pcon (some (Short (mlit "::"))) [Plit (ast.Char (CHR 34)), Pvar (mlit "v3")], q),
   (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v11"), Pvar (mlit "v10")], c),
   (Pcon (some (Short (mlit "[]"))) [], n)]

theorem parser_match {env : sem_env v} {a q c n : exp} {cs : HOL.string} {Q : v → Prop}
    (hc : lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1))
    (hn : lookup_cons (Short (mlit "[]")) env = some (0,TypeStamp (mlit "[]") 1 0))
    (ha : Eval env a (LIST_TYPE CHAR cs))
    (hq : ∀ xs, cs = CHR 34 :: xs → Eval (write (mlit "v3") (LIST_v CHAR_v xs) env) q Q)
    (hcons : ∀ x xs, cs = x :: xs → x ≠ CHR 34 →
      Eval (write (mlit "v10") (LIST_v CHAR_v xs) (write (mlit "v11") (CHAR_v x) env)) c Q)
    (hnil : cs = [] → Eval env n Q) :
    Eval env (Mat a (parser_cases q c n)) Q := by
  apply Aux.M5PartA.matEval ha
  intro w hw s
  obtain rfl := (parser_list_value cs w).mp hw
  unfold lookup_cons at hc hn
  rcases env with ⟨⟨vs,ms⟩,ec⟩
  have hnames : mlit "v10" ≠ mlit "v11" := by
    intro h
    have he := congrArg (fun s => (explode s).map ORD) h
    change [118,49,48] = [118,49,49] at he
    simp at he
  cases cs with
  | nil =>
    refine ⟨?_,_,n,hnil rfl,?_⟩
    · simp [parser_cases, MAP, can_pmatch_all, LIST_v, pmatch, pmatch_list, hc, hn,
        same_type, same_ctor, LENGTH]
    · intro j
      simp [parser_cases, evaluate.evaluate_match_def, LIST_v, pmatch, pmatch_list, hc, hn,
        same_type, same_ctor, LENGTH, pat_bindings, pats_bindings, ALL_DISTINCT,
        alist_to_ns, nsAppend, nsEmpty, hnames]
  | cons x xs =>
    by_cases hx : x = CHR 34
    · subst x
      refine ⟨?_,_,q,hq xs rfl,?_⟩
      · simp [parser_cases, MAP, can_pmatch_all, LIST_v, CHAR_v, pmatch, pmatch_list,
          hc, hn, same_type, same_ctor, LENGTH]
      · intro j
        simp [parser_cases, evaluate.evaluate_match_def, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, hn, same_type, same_ctor, LENGTH, pat_bindings,
          pats_bindings, ALL_DISTINCT, alist_to_ns, nsAppend, nsBind, write]
    · refine ⟨?_,_,c,hcons x xs rfl hx,?_⟩
      · simp [parser_cases, MAP, can_pmatch_all, LIST_v, CHAR_v, pmatch, pmatch_list,
          hc, hn, same_type, same_ctor, LENGTH, hx, Ne.symm hx, lit_same_type]
      · intro j
        simp [parser_cases, evaluate.evaluate_match_def, LIST_v, CHAR_v, pmatch,
          pmatch_list, hc, hn, same_type, same_ctor, LENGTH, hx, Ne.symm hx,
          lit_same_type, pat_bindings, pats_bindings, ALL_DISTINCT,
          alist_to_ns, nsAppend, nsBind, write, hnames]

theorem parser_none {env : sem_env v} {A : α → v → Prop}
    (hn : lookup_cons (Short (mlit "None")) env = some (0,TypeStamp (mlit "None") 2 0)) :
    Eval env (Con (some (Short (mlit "None"))) []) (std_prelude.OPTION_TYPE A none) := by
  apply Eval_Con env _ _ [] (TypeStamp (mlit "None") 2 0)
  exact ⟨hn,by simp [EVERY],by intro vs hv; cases vs <;> simp_all [LIST_REL, std_prelude.OPTION_TYPE]⟩

theorem parser_some {env : sem_env v} {A : α → v → Prop} {x : α} {a : exp}
    (hn : lookup_cons (Short (mlit "Some")) env = some (1,TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) :
    Eval env (Con (some (Short (mlit "Some"))) [a]) (std_prelude.OPTION_TYPE A (some x)) := by
  apply Eval_Con env _ _ [(A x,a)] (TypeStamp (mlit "Some") 2 1)
  refine ⟨hn,by simpa [EVERY] using ha,?_⟩
  intro vs hv
  cases vs with
  | nil => contradiction
  | cons z zs =>
    cases zs <;> simp_all [LIST_REL, std_prelude.OPTION_TYPE]

theorem parser_pair {env : sem_env v} {A : α → v → Prop} {B : β → v → Prop}
    {x : α} {y : β} {a b : exp} (ha : Eval env a (A x)) (hb : Eval env b (B y)) :
    Eval env (Con none [a,b]) (PAIR_TYPE A B (x,y)) := by
  apply Eval_Con_NONE env _ [(A x,a),(B y,b)]
  refine ⟨by simpa [EVERY] using And.intro ha hb,?_⟩
  intro vs hv
  cases vs with
  | nil => contradiction
  | cons z zs =>
    cases zs with
    | nil => simp [LIST_REL] at hv
    | cons w ws =>
      cases ws with
      | nil => exact ⟨z,w,rfl,hv.1,hv.2.1⟩
      | cons => simp [LIST_REL] at hv

def parser_base : sem_env v :=
  merge_env overloading_ml_hol_kernelProg.ml_hol_kernelProg_env_19 init_env

theorem parser_base_cons : lookup_cons (Short (mlit "::")) parser_base =
    some (2, TypeStamp (mlit "::") 1 1) := by
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]
theorem parser_base_nil : lookup_cons (Short (mlit "[]")) parser_base =
    some (0, TypeStamp (mlit "[]") 1 0) := by
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]
theorem parser_base_some : lookup_cons (Short (mlit "Some")) parser_base =
    some (1, TypeStamp (mlit "Some") 2 1) := by
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]
theorem parser_base_none : lookup_cons (Short (mlit "None")) parser_base =
    some (0, TypeStamp (mlit "None") 2 0) := by
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]
theorem parser_base_rev : nsLookup parser_base.v (Long (mlit "List") (Short (mlit "rev"))) =
    some ListProg.reverse_v := by
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]
  change nsLookup (Bind _ _) _ = _
  simp +decide [nsLookup, ALOOKUP, mlit]

end Aux.M15PartB
