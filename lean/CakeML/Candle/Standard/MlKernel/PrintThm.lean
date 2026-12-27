import CakeML.Basis.Pure.Mlsexp
import CakeML.Candle.Standard.Monadic.HolKernel
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace print_thm
open HOL
open holKernel (Sequent thm)
open holSyntax (Abs Comb Const ConstSpec NewAxiom NewConst NewType Tyapp TypeDefn Tyvar Var term type update)
open mlint (fromNatString num_to_str)
open mlsexp (Atom Expr parse sexp sexp_to_pretty_string)
open mlstring (concat explode implode mlstring)

/- HOL4: (∀s. ty_to_v (Tyvar s) = Expr [Atom «Tyvar»; Atom s]) ∧
  ∀s tys. ty_to_v (Tyapp s tys) = Expr (Atom «Tyapp»::Atom s::MAP ty_to_v tys) -/
def ty_to_v : type → sexp
  | Tyvar s => Expr [Atom (implode (lit "Tyvar")), Atom s]
  | Tyapp s tys => Expr (Atom (implode (lit "Tyapp")) :: Atom s :: MAP ty_to_v tys)

/- HOL4: (∀s ty. term_to_v (Var s ty) = Expr [Atom «Var»; Atom s; ty_to_v ty]) ∧
  (∀s ty. term_to_v (Const s ty) = Expr [Atom «Const»; Atom s; ty_to_v ty]) ∧
  (∀f x. term_to_v (Comb f x) = Expr [Atom «Comb»; term_to_v f; term_to_v x]) ∧
  ∀f x. term_to_v (Abs f x) = Expr [Atom «Abs»; term_to_v f; term_to_v x] -/
def term_to_v : term → sexp
  | Var s ty => Expr [Atom (implode (lit "Var")), Atom s, ty_to_v ty]
  | Const s ty => Expr [Atom (implode (lit "Const")), Atom s, ty_to_v ty]
  | Comb f x => Expr [Atom (implode (lit "Comb")), term_to_v f, term_to_v x]
  | Abs f x => Expr [Atom (implode (lit "Abs")), term_to_v f, term_to_v x]

/- HOL4: ∀ts t. thm_to_v (Sequent ts t) = Expr [Atom «Sequent»; Expr (MAP term_to_v ts); term_to_v t] -/
def thm_to_v : thm → sexp
  | Sequent ts t => Expr [Atom (implode (lit "Sequent")), Expr (MAP term_to_v ts), term_to_v t]

/- HOL4: (∀xs t.
     update_to_v (ConstSpec xs t) =
     Expr [Atom «ConstSpec»; Expr (MAP (λ(s,t). Expr [Atom s; term_to_v t]) xs); term_to_v t]) ∧
  (∀s1 t s2 s3. update_to_v (TypeDefn s1 t s2 s3) = Expr [Atom «TypeDefn»; Atom s1; term_to_v t; Atom s2; Atom s3]) ∧
  (∀s n. update_to_v (NewType s n) = Expr [Atom «NewType»; Atom s; Atom (toString n)]) ∧
  (∀s ty. update_to_v (NewConst s ty) = Expr [Atom «NewConst»; Atom s; ty_to_v ty]) ∧
  ∀t. update_to_v (NewAxiom t) = Expr [Atom «NewAxiom»; term_to_v t] -/
def update_to_v : update → sexp
  | ConstSpec xs t =>
    Expr [Atom (implode (lit "ConstSpec")), Expr (MAP (fun (s, t) => Expr [Atom s, term_to_v t]) xs), term_to_v t]
  | TypeDefn s1 t s2 s3 => Expr [Atom (implode (lit "TypeDefn")), Atom s1, term_to_v t, Atom s2, Atom s3]
  | NewType s n => Expr [Atom (implode (lit "NewType")), Atom s, Atom (num_to_str n)]
  | NewConst s ty => Expr [Atom (implode (lit "NewConst")), Atom s, ty_to_v ty]
  | NewAxiom t => Expr [Atom (implode (lit "NewAxiom")), term_to_v t]

/- HOL4: ∀s. v_to_str (Atom s) = s -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque v_to_str_unspecified : sexp → mlstring
def v_to_str : sexp → mlstring
  | Atom s => s
  | x1 => v_to_str_unspecified x1

/- HOL4: ∀xs.
    v_to_ty (Expr xs) =
    if HD xs = Atom «Tyvar» then Tyvar (v_to_str xs❲1❳)
    else if LENGTH xs < 2 then ARB
    else Tyapp (v_to_str xs❲1❳) (MAP v_to_ty (TL (TL xs))) -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque v_to_ty_unspecified : sexp → type
def v_to_ty : sexp → type
  | Expr xs =>
    if HD xs = Atom (implode (lit "Tyvar")) then Tyvar (v_to_str (EL 1 xs))
    else if LENGTH xs < 2 then ARB else Tyapp (v_to_str (EL 1 xs)) (MAP v_to_ty (TL (TL xs)))
  | x1 => v_to_ty_unspecified x1
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀xs.
    v_to_term (Expr xs) =
    if LENGTH xs < 3 then ARB
    else if HD xs = Atom «Comb» then Comb (v_to_term xs❲1❳) (v_to_term xs❲2❳)
    else if HD xs = Atom «Abs» then Abs (v_to_term xs❲1❳) (v_to_term xs❲2❳)
    else if HD xs = Atom «Var» then Var (v_to_str xs❲1❳) (v_to_ty xs❲2❳)
    else Const (v_to_str xs❲1❳) (v_to_ty xs❲2❳) -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque v_to_term_unspecified : sexp → term
def v_to_term : sexp → term
  | Expr xs =>
    if LENGTH xs < 3 then ARB
    else
      if HD xs = Atom (implode (lit "Comb")) then Comb (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
      else
        if HD xs = Atom (implode (lit "Abs")) then Abs (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
        else
          if HD xs = Atom (implode (lit "Var")) then Var (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
          else Const (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
  | x1 => v_to_term_unspecified x1
  termination_by x => sizeOf x
  decreasing_by all_goals (simp_wf; have h1 := EL_sizeOf 1 xs (by omega); have h2 := EL_sizeOf 2 xs (by omega); omega)

/- HOL4: ∀xs. v_to_thm (Expr xs) = Sequent (case xs❲1❳ of Atom v => ARB | Expr ys => MAP v_to_term ys) (v_to_term xs❲2❳) -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque v_to_thm_unspecified : sexp → thm
def v_to_thm : sexp → thm
  | Expr xs =>
    Sequent
      (match EL 1 xs with
      | .Atom _ => ARB
      | .Expr ys => MAP v_to_term ys)
      (v_to_term (EL 2 xs))
  | x1 => v_to_thm_unspecified x1

/- HOL4: ∀xs.
    v_to_update (Expr xs) =
    if HD xs = Atom «ConstSpec» then
      ConstSpec
        (case xs❲1❳ of
           Atom v1 => ARB
         | Expr ys => MAP (λy. case y of Atom v => ARB | Expr zs => (v_to_str zs❲0❳,v_to_term zs❲1❳)) ys)
        (v_to_term xs❲2❳)
    else if HD xs = Atom «TypeDefn» then TypeDefn (v_to_str xs❲1❳) (v_to_term xs❲2❳) (v_to_str xs❲3❳) (v_to_str xs❲4❳)
    else if HD xs = Atom «NewType» then NewType (v_to_str xs❲1❳) (THE (fromNatString (v_to_str xs❲2❳)))
    else if HD xs = Atom «NewConst» then NewConst (v_to_str xs❲1❳) (v_to_ty xs❲2❳)
    else NewAxiom (v_to_term xs❲1❳) -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque v_to_update_unspecified : sexp → update
def v_to_update : sexp → update
  | Expr xs =>
    if HD xs = Atom (implode (lit "ConstSpec")) then
      ConstSpec
        (match EL 1 xs with
        | .Atom _ => ARB
        | .Expr ys =>
          MAP
            (fun y =>
              match y with
              | .Atom _ => ARB
              | .Expr zs => (v_to_str (EL 0 zs), v_to_term (EL 1 zs)))
            ys)
        (v_to_term (EL 2 xs))
    else
      if HD xs = Atom (implode (lit "TypeDefn")) then
        TypeDefn (v_to_str (EL 1 xs)) (v_to_term (EL 2 xs)) (v_to_str (EL 3 xs)) (v_to_str (EL 4 xs))
      else
        if HD xs = Atom (implode (lit "NewType")) then
          NewType (v_to_str (EL 1 xs)) (THE (fromNatString (v_to_str (EL 2 xs))))
        else
          if HD xs = Atom (implode (lit "NewConst")) then NewConst (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
          else NewAxiom (v_to_term (EL 1 xs))
  | x1 => v_to_update_unspecified x1

/- HOL4: ∀ctxt th.
    thm_to_string ctxt th =
    concat
      ([«# The following is a theorem of higher-order logic\n\n»] ++ [sexp_to_pretty_string (thm_to_v th)] ++
       [«\n# which is proved in the following context\n»] ++
       FLAT (MAP (λdef. [«\n»; sexp_to_pretty_string (update_to_v def)]) ctxt)) -/
def thm_to_string (ctxt : List update) (th : thm) : mlstring :=
  concat
    (APPEND
      (APPEND
        (APPEND [implode (lit "# The following is a theorem of higher-order logic\n\n")]
          [sexp_to_pretty_string (thm_to_v th)])
        [implode (lit "\n# which is proved in the following context\n")])
      (FLAT (MAP (fun «def» => [implode (lit "\n"), sexp_to_pretty_string (update_to_v «def»)]) ctxt)))

/- HOL4: ∀input.
    char_list_to_defs input = case parse input of INL v => [] | INR (x,rest) => v_to_update x::char_list_to_defs rest -/
def char_list_to_defs : List char → List update
  | input =>
    match hm : parse input with
    | .inl _ => []
    | .inr v1 =>
      match hm : v1 with
      | (x, rest) => v_to_update x :: char_list_to_defs rest
  termination_by l => LENGTH l
  decreasing_by
    subst_vars
    exact mlsexp.parse_IMP_LENGTH_LESS _ _ _ (by assumption)

/- HOL4: ∀s. string_to_thm s =
      (let
         rest = dropWhile (λc. c ≠ #"\n") (explode s);
         (th_v,rest) = OUTR (parse rest);
         rest = dropWhile (λc. c ≠ #"\n") (TL (TL rest))
       in
         (char_list_to_defs rest,v_to_thm th_v)) -/
def string_to_thm (s : mlstring) : List update × thm :=
  let rest := dropWhile (fun c => ¬c = CHR 10) (explode s);
  let (th_v, rest) := OUTR (parse rest);
  let rest := dropWhile (fun c => ¬c = CHR 10) (TL (TL rest));
  (char_list_to_defs rest, v_to_thm th_v)

end print_thm

namespace print_thm
open HOL
open holKernel (thm)
open holSyntax (term type update)
open mlsexp (sexp)
open mlstring (explode mlstring)

/- HOL4: ∀ty. v_to_ty (ty_to_v ty) = ty -/
theorem ty_to_v_thm (ty : type) : v_to_ty (ty_to_v ty) = ty := by
  induction ty using holSyntax.type.rec
      (motive_2 := fun ts => MAP v_to_ty (MAP ty_to_v ts) = ts) with
  | Tyvar s => simp [ty_to_v, v_to_ty, HD, EL, TL, v_to_str]
  | Tyapp s ts ih =>
    simp +decide only [ty_to_v, v_to_ty, HD, EL, TL, v_to_str, sexp.Atom.injEq,
      mlstring.mlstring.implode.injEq, LENGTH, List.length_cons, ih, ↓reduceIte]
    rw [if_neg (by omega)]
  | nil => rfl
  | cons t ts ih it =>
    change v_to_ty (ty_to_v t) :: MAP v_to_ty (MAP ty_to_v ts) = t :: ts
    rw [ih, it]

/- HOL4: ∀t. v_to_term (term_to_v t) = t -/
theorem term_to_v_thm (t : term) : v_to_term (term_to_v t) = t := by
  induction t <;>
    simp +decide [term_to_v, v_to_term, LENGTH, EL, HD, TL, v_to_str, ty_to_v_thm, *]

/- HOL4: ∀th. v_to_thm (thm_to_v th) = th -/
theorem thm_to_v_thm (th : thm) : v_to_thm (thm_to_v th) = th := by
  cases th
  simp [thm_to_v, v_to_thm, EL, HD, TL, MAP, Function.comp_def, term_to_v_thm]

/- HOL4: ∀u. v_to_update (update_to_v u) = u -/
theorem update_to_v_update (u : update) : v_to_update (update_to_v u) = u := by
  cases u <;>
    simp +decide [update_to_v, v_to_update, HD, EL, TL, v_to_str, MAP,
      Function.comp_def, term_to_v_thm, ty_to_v_thm, mlint.fromNatString_toString, THE]

/- HOL4: (case s of implode t => t) = explode s -/
theorem to_explode (s : mlstring) :
    (match s with
      | .implode t => t) =
      explode s := by
  cases s with
  | implode t => exact (mlstring.explode_implode t).symm

/- HOL4: string_to_thm (thm_to_string ctxt th) = (ctxt,th) -/
theorem string_to_thm_thm_to_string (ctxt : List update) (th : thm) :
    string_to_thm (thm_to_string ctxt th) = (ctxt, th) := by
  let lines := fun (us : List update) =>
    explode (mlstring.concat (FLAT (MAP (fun u =>
      [mlstring.implode (lit "\n"), mlsexp.sexp_to_pretty_string (update_to_v u)]) us)))
  have nl : lit "\n" = [chr '\n'] := rfl
  have defs (us : List update) : char_list_to_defs (chr '\n' :: lines us) = us := by
    induction us with
    | nil =>
      simp only [lines, MAP, List.map_nil, FLAT, mlstring.concat_nil, mlstring.explode_implode]
      rw [char_list_to_defs]
      split
      · rfl
      · rename_i h
        rw [mlsexp.parse_space] at h
        simp [mlsexp.parse, mlsexp.lex, mlsexp.lex_aux, mlsexp.parse_aux] at h
    | cons u us ih =>
      have step : lines (u :: us) = chr '\n' ::
          (explode (mlsexp.sexp_to_pretty_string (update_to_v u)) ++ lines us) := by
        simp only [lines, MAP, List.map_cons, FLAT, List.cons_append,
          List.nil_append, mlstring.concat_cons, mlstring.explode_strcat,
          mlstring.explode_implode, nl]
      rw [step, char_list_to_defs]
      split <;> rename_i h <;>
        rw [mlsexp.parse_space, mlsexp.parse_space, mlsexp.parse_sexp_to_pretty_string] at h
      · contradiction
      · cases h
        exact congr (congrArg List.cons (update_to_v_update u)) ih
  have skip (xs ys : List char) (h : CHR 10 ∉ xs) :
      dropWhile (fun c => ¬c = CHR 10) (xs ++ chr '\n' :: ys) = chr '\n' :: ys := by
    induction xs with
    | nil => simp [dropWhile, show chr '\n' = CHR 10 from rfl]
    | cons x xs ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.cons_append, dropWhile, if_pos (Ne.symm h.1), ih h.2]
  have start : lit "# The following is a theorem of higher-order logic\n\n" =
      lit "# The following is a theorem of higher-order logic" ++ [chr '\n', chr '\n'] := rfl
  have mid : lit "\n# which is proved in the following context\n" =
      chr '\n' :: (lit "# which is proved in the following context" ++ [chr '\n']) := rfl
  simp only [string_to_thm, thm_to_string, APPEND, List.cons_append, List.nil_append,
    mlstring.concat_cons, mlstring.explode_strcat, mlstring.explode_implode, start, mid,
    List.append_assoc]
  rw [skip _ _ (by decide), mlsexp.parse_space, mlsexp.parse_space,
    mlsexp.parse_sexp_to_pretty_string]
  simp only [OUTR, nl, List.cons_append, List.nil_append, TL, thm_to_v_thm]
  rw [skip _ _ (by decide)]
  exact congrArg (fun us => (us, th)) (defs ctxt)

/- HOL4: thm_to_string ctxt1 th1 = thm_to_string ctxt2 th2 ⇒ ctxt1 = ctxt2 ∧ th1 = th2 -/
theorem thm_to_string_injective (ctxt1 : List update) (th1 : thm) (ctxt2 : List update) (th2 : thm) :
    thm_to_string ctxt1 th1 = thm_to_string ctxt2 th2 → ctxt1 = ctxt2 ∧ th1 = th2 := by
  intro h
  have e := congrArg string_to_thm h
  rw [string_to_thm_thm_to_string, string_to_thm_thm_to_string] at e
  exact Prod.mk.inj e

end print_thm
