import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ast_extras
open HOL
open ast (App Assert Con Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Fun Handle Ident If Lannot Let Letrec Lit Log Mat Open Pany Pas Pcon Plit Pref Ptannot Pvar Raise Tannot ast_t dec exp locs lop op pat pat_bindings shape_assert)
open mlstring (mlstring)
open semanticPrimitives (Closure sem_env stamp v)

/- HOL4: (∀f e. every_exp f (Raise e) ⇔ f (Raise e) ∧ every_exp f e) ∧
  (∀pes f e. every_exp f (Handle e pes) ⇔ f (Handle e pes) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP SND pes)) ∧
  (∀ts f es. every_exp f (Con ts es) ⇔ f (Con ts es) ∧ EVERY (every_exp f) es) ∧
  (∀n f e. every_exp f (Fun n e) ⇔ f (Fun n e) ∧ every_exp f e) ∧
  (∀op f es. every_exp f (App op es) ⇔ f (App op es) ∧ EVERY (every_exp f) es) ∧
  (∀lop f e2 e1. every_exp f (Log lop e1 e2) ⇔ f (Log lop e1 e2) ∧ every_exp f e1 ∧ every_exp f e2) ∧
  (∀f e3 e2 e1. every_exp f (If e1 e2 e3) ⇔ f (If e1 e2 e3) ∧ every_exp f e1 ∧ every_exp f e2 ∧ every_exp f e3) ∧
  (∀pes f e. every_exp f (Mat e pes) ⇔ f (Mat e pes) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP SND pes)) ∧
  (∀x n f e. every_exp f (Let n x e) ⇔ f (Let n x e) ∧ every_exp f x ∧ every_exp f e) ∧
  (∀funs f e.
     every_exp f (Letrec funs e) ⇔ f (Letrec funs e) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP (SND ∘ SND) funs)) ∧
  (∀t f e. every_exp f (Tannot e t) ⇔ f (Tannot e t) ∧ every_exp f e) ∧
  (∀l f e. every_exp f (Lannot e l) ⇔ f (Lannot e l) ∧ every_exp f e) ∧
  (∀path f e. every_exp f (Open path e) ⇔ f (Open path e) ∧ every_exp f e) ∧
  (∀sa f e. every_exp f (Assert e sa) ⇔ f (Assert e sa) ∧ every_exp f e) ∧ (∀v5 f. every_exp f (Lit v5) ⇔ f (Lit v5)) ∧
  ∀v8 f. every_exp f (Var v8) ⇔ f (Var v8) -/
def every_exp : (exp → Prop) → exp → Prop
  | f, Raise e => f (Raise e) ∧ every_exp f e
  | f, Handle e pes => f (Handle e pes) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP Prod.snd pes)
  | f, Con ts es => f (Con ts es) ∧ EVERY (every_exp f) es
  | f, Fun n e => f (Fun n e) ∧ every_exp f e
  | f, App op es => f (App op es) ∧ EVERY (every_exp f) es
  | f, Log lop e1 e2 => f (Log lop e1 e2) ∧ every_exp f e1 ∧ every_exp f e2
  | f, If e1 e2 e3 => f (If e1 e2 e3) ∧ every_exp f e1 ∧ every_exp f e2 ∧ every_exp f e3
  | f, Mat e pes => f (Mat e pes) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP Prod.snd pes)
  | f, Let n x e => f (Let n x e) ∧ every_exp f x ∧ every_exp f e
  | f, Letrec funs e =>
    f (Letrec funs e) ∧ every_exp f e ∧ EVERY (every_exp f) (MAP ((Prod.snd : mlstring × exp → exp) ∘ Prod.snd) funs)
  | f, Tannot e t => f (Tannot e t) ∧ every_exp f e
  | f, Lannot e l => f (Lannot e l) ∧ every_exp f e
  | f, Open path e => f (Open path e) ∧ every_exp f e
  | f, Assert e sa => f (Assert e sa) ∧ every_exp f e
  | f, Lit v5 => f (Lit v5)
  | f, Ident v8 => f (Ident v8)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀ps opt f. every_pat f (Pcon opt ps) ⇔ f (Pcon opt ps) ∧ EVERY (every_pat f) ps) ∧
  (∀p f. every_pat f (Pref p) ⇔ f (Pref p) ∧ every_pat f p) ∧
  (∀s p f. every_pat f (Pas p s) ⇔ f (Pas p s) ∧ every_pat f p) ∧
  (∀t p f. every_pat f (Ptannot p t) ⇔ f (Ptannot p t) ∧ every_pat f p) ∧ (∀f. every_pat f Pany ⇔ f Pany) ∧
  (∀v2 f. every_pat f (Pvar v2) ⇔ f (Pvar v2)) ∧ ∀v3 f. every_pat f (Plit v3) ⇔ f (Plit v3) -/
def every_pat : (pat → Prop) → pat → Prop
  | f, Pcon opt ps => f (Pcon opt ps) ∧ EVERY (every_pat f) ps
  | f, Pref p => f (Pref p) ∧ every_pat f p
  | f, Pas p s => f (Pas p s) ∧ every_pat f p
  | f, Ptannot p t => f (Ptannot p t) ∧ every_pat f p
  | f, Pany => f Pany
  | f, Pvar v2 => f (Pvar v2)
  | f, Plit v3 => f (Plit v3)

/- HOL4: (∀n f ds. every_dec f (Dmod n ds) ⇔ f (Dmod n ds) ∧ EVERY (every_dec f) ds) ∧
  (∀f ds2 ds1. every_dec f (Dlocal ds1 ds2) ⇔ f (Dlocal ds1 ds2) ∧ EVERY (every_dec f) ds1 ∧ EVERY (every_dec f) ds2) ∧
  (∀v4 v3 v2 f. every_dec f (Dlet v2 v3 v4) ⇔ f (Dlet v2 v3 v4)) ∧
  (∀v6 v5 f. every_dec f (Dletrec v5 v6) ⇔ f (Dletrec v5 v6)) ∧
  (∀v8 v7 f. every_dec f (Dtype v7 v8) ⇔ f (Dtype v7 v8)) ∧
  (∀v9 v12 v11 v10 f. every_dec f (Dtabbrev v9 v10 v11 v12) ⇔ f (Dtabbrev v9 v10 v11 v12)) ∧
  (∀v15 v14 v13 f. every_dec f (Dexn v13 v14 v15) ⇔ f (Dexn v13 v14 v15)) ∧
  (∀v20 f. every_dec f (Denv v20) ⇔ f (Denv v20)) ∧ ∀v22 v21 f. every_dec f (Dopen v21 v22) ⇔ f (Dopen v21 v22) -/
def every_dec : (dec → Prop) → dec → Prop
  | f, Dmod n ds => f (Dmod n ds) ∧ EVERY (every_dec f) ds
  | f, Dlocal ds1 ds2 => f (Dlocal ds1 ds2) ∧ EVERY (every_dec f) ds1 ∧ EVERY (every_dec f) ds2
  | f, Dlet v2 v3 v4 => f (Dlet v2 v3 v4)
  | f, Dletrec v5 v6 => f (Dletrec v5 v6)
  | f, Dtype v7 v8 => f (Dtype v7 v8)
  | f, Dtabbrev v9 v10 v11 v12 => f (Dtabbrev v9 v10 v11 v12)
  | f, Dexn v13 v14 v15 => f (Dexn v13 v14 v15)
  | f, Denv v20 => f (Denv v20)
  | f, Dopen v21 v22 => f (Dopen v21 v22)

/- HOL4: (∀l. freevars (Lit l) = ∅) ∧ (∀e. freevars (Raise e) = freevars e) ∧
  (∀pes e.
     freevars (Handle e pes) =
     freevars e ∪ BIGUNION (set (MAP (λ(p,e'). freevars e' DIFF set (MAP Short (pat_bindings p))) pes))) ∧
  (∀es cn. freevars (Con cn es) = BIGUNION (set (MAP freevars es))) ∧ (∀n. freevars (Var n) = {n}) ∧
  (∀n e. freevars (Fun n e) = freevars e DIFF {Short n}) ∧
  (∀xs op. freevars (App op xs) = BIGUNION (set (MAP freevars xs))) ∧
  (∀y x lop. freevars (Log lop x y) = freevars x ∪ freevars y) ∧
  (∀z y x. freevars (If x y z) = freevars x ∪ freevars y ∪ freevars z) ∧
  (∀pes e.
     freevars (Mat e pes) =
     freevars e ∪ BIGUNION (set (MAP (λ(p,e'). freevars e' DIFF set (MAP Short (pat_bindings p))) pes))) ∧
  (∀y x opt. freevars (Let opt x y) = freevars x ∪ (freevars y DIFF case opt of NONE => ∅ | SOME n => {Short n})) ∧
  (∀x f.
     freevars (Letrec f x) =
     BIGUNION (set (MAP (λ(fn,vn,x'). freevars x' DIFF {Short fn; Short vn}) f)) ∪
     (freevars x DIFF set (MAP (Short ∘ FST) f))) ∧ (∀x t. freevars (Tannot x t) = freevars x) ∧
  (∀x l. freevars (Lannot x l) = freevars x) ∧ (∀x sa. freevars (Assert x sa) = freevars x) ∧
  ∀x path. freevars (Open path x) = freevars x ∪ IMAGE (λid. mk_id (path ++ id_to_mods id) (id_to_n id)) (freevars x) -/
def freevars : exp → «namespace».id mlstring mlstring → Prop
  | Lit l => EMPTY
  | Raise e => freevars e
  | Handle e pes =>
    UNION (freevars e)
      (BIGUNION
        (LIST_TO_SET
          (MAP
            (fun x =>
              match hx : x with
              | (p, e') => DIFF (freevars e') (LIST_TO_SET (MAP «namespace».Short (pat_bindings p))))
            pes)))
  | Con cn es => BIGUNION (LIST_TO_SET (MAP freevars es))
  | Ident n => INSERT n EMPTY
  | Fun n e => DIFF (freevars e) (INSERT («namespace».Short n) EMPTY)
  | App op xs => BIGUNION (LIST_TO_SET (MAP freevars xs))
  | Log lop x y => UNION (freevars x) (freevars y)
  | If x y z => UNION (UNION (freevars x) (freevars y)) (freevars z)
  | Mat e pes =>
    UNION (freevars e)
      (BIGUNION
        (LIST_TO_SET
          (MAP
            (fun x =>
              match hx : x with
              | (p, e') => DIFF (freevars e') (LIST_TO_SET (MAP «namespace».Short (pat_bindings p))))
            pes)))
  | Let opt x y =>
    UNION (freevars x)
      (DIFF (freevars y)
        (match hm : opt with
        | none => EMPTY
        | some n => INSERT («namespace».Short n) EMPTY))
  | Letrec f x =>
    UNION
      (BIGUNION
        (LIST_TO_SET
          (MAP
            (fun x =>
              match hx : x with
              | (fn, (vn, x')) =>
                DIFF (freevars x') (INSERT («namespace».Short fn) (INSERT («namespace».Short vn) EMPTY)))
            f)))
      (DIFF (freevars x)
        (LIST_TO_SET (MAP ((«namespace».Short : mlstring → «namespace».id mlstring mlstring) ∘ Prod.fst) f)))
  | Tannot x t => freevars x
  | Lannot x l => freevars x
  | Assert x sa => freevars x
  | Open path x =>
    UNION (freevars x)
      (IMAGE (fun id => «namespace».mk_id (APPEND path («namespace».id_to_mods id)) («namespace».id_to_n id))
        (freevars x))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀f v.
    do_partial_app f v =
    case f of
      Litv v15 => NONE
    | Conv v16 v17 => NONE
    | Closure env n (Raise v61) => NONE
    | Closure env n (Handle v62 v63) => NONE
    | Closure env n (Lit v64) => NONE
    | Closure env n (Con v65 v66) => NONE
    | Closure env n (Var v67) => NONE
    | Closure env n (Fun n' e) => SOME (Closure (env with v := nsBind n v env.v) n' e)
    | Closure env n (App v70 v71) => NONE
    | Closure env n (Log v72 v73 v74) => NONE
    | Closure env n (If v75 v76 v77) => NONE
    | Closure env n (Mat v78 v79) => NONE
    | Closure env n (Let v80 v81 v82) => NONE
    | Closure env n (Letrec v83 v84) => NONE
    | Closure env n (Tannot v85 v86) => NONE
    | Closure env n (Lannot v87 v88) => NONE
    | Closure env n (Open v89 v90) => NONE
    | Closure env n (Assert v91 v92) => NONE
    | Recclosure v21 v22 v23 => NONE
    | Loc v24 v25 => NONE
    | Vectorv v26 => NONE
    | Env v27 v28 => NONE -/
def do_partial_app (f : semanticPrimitives.v) (v : semanticPrimitives.v) : Option semanticPrimitives.v :=
  match f with
  | .Closure env n v20 =>
    (match v20 with
    | .Fun n' e => some (Closure { env with v := «namespace».nsBind n v (sem_env.v env) } n' e)
    | _ => none)
  | _ => none

end ast_extras

namespace ast_extras
open HOL
open ast (exp pat)

/- HOL4: ∀P e. every_exp P e ⇒ P e -/
theorem every_exp_the (P : exp → Prop) (e : exp) : every_exp P e → P e := by
  cases e <;> simp only [every_exp] <;> grind

/- HOL4: ∀P e P'. (∀e. P e ⇒ P' e) ⇒ every_exp P e ⇒ every_exp P' e -/
theorem every_exp_mono (P : exp → Prop) (e : exp) (P' : exp → Prop) :
    (∀ (e : exp), P e → P' e) → every_exp P e → every_exp P' e := by
  intro h
  induction P, e using every_exp.induct <;>
    simp only [every_exp, EVERY_forall, MAP, List.forall_mem_map, Function.comp_apply,
      Subtype.forall] at * <;> grind only

/- HOL4: ∀P p. every_pat P p ⇒ P p -/
theorem every_pat_the (P : pat → Prop) (p : pat) : every_pat P p → P p := by
  cases p <;> simp only [every_pat] <;> grind

/- HOL4: ∀P p P'. (∀p. P p ⇒ P' p) ⇒ every_pat P p ⇒ every_pat P' p -/
theorem every_pat_mono (P : pat → Prop) (p : pat) (P' : pat → Prop) :
    (∀ (p : pat), P p → P' p) → every_pat P p → every_pat P' p := by
  intro h
  induction P, p using every_pat.induct <;>
    simp only [every_pat, EVERY_forall] at * <;> grind only

end ast_extras
