import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace typeDecToPP
open HOL
open ast (App Apps Atapp Atfun Attup Atvar Con Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Fun Ident Lit Mat NoLocs Opapp Pcon Pvar StrLit ast_t dec exp locs op pat)
open mlint (toString)
open mlstring (implode mlstring strcat)

/- HOL4: ∀nm. pppre nm = «pp_» ^ nm -/
def pppre (nm : mlstring) : mlstring := strcat (implode (lit "pp_")) nm

/- HOL4: (∀nm. pp_prefix (Short nm) = Short (pppre nm)) ∧ ∀nm id. pp_prefix (Long nm id) = Long nm (pp_prefix id) -/
def pp_prefix {α : Type} : «namespace».id α mlstring → «namespace».id α mlstring
  | «namespace».Short nm => «namespace».Short (pppre nm)
  | «namespace».Long nm id => «namespace».Long nm (pp_prefix id)

/- HOL4: mk_list_exp [] = Con (SOME (Short «[]»)) [] ∧ ∀x xs. mk_list_exp (x::xs) = Con (SOME (Short «::»)) [x; mk_list_exp xs] -/
def mk_list_exp : List exp → exp
  | [] => Con (some («namespace».Short (implode (lit "[]")))) []
  | x :: xs => Con (some («namespace».Short (implode (lit "::")))) [x, mk_list_exp xs]

/- HOL4: ∀cname n. con_x_i_pat cname n = Pcon cname (GENLIST (λi. Pvar («x» ^ toString (&i))) n) -/
def con_x_i_pat (cname : Option («namespace».id mlstring mlstring)) (n : Nat) : pat :=
  Pcon cname (GENLIST (fun i => Pvar (strcat (implode (lit "x")) (mlint.toString (int_of_num i)))) n)

/- HOL4: ∀fs. x_i_list_f_apps fs = mk_list_exp (MAPi (λi f. App Opapp [f; Var (Short («x» ^ toString (&i)))]) fs) -/
def x_i_list_f_apps (fs : List exp) : exp :=
  mk_list_exp
    (MAPi
      (fun i f => App Opapp [f, Ident («namespace».Short (strcat (implode (lit "x")) (mlint.toString (int_of_num i))))])
      fs)

/- HOL4: ∀nm. mod_pp nm = Long «PrettyPrinter» nm -/
def mod_pp {α : Type} (nm : «namespace».id mlstring α) : «namespace».id mlstring α :=
  «namespace».Long (implode (lit "PrettyPrinter")) nm

/- HOL4: (∀s. id_to_str (Short s) = s) ∧ ∀mnm id. id_to_str (Long mnm id) = mnm ^ «.» ^ id_to_str id -/
def id_to_str : «namespace».id mlstring mlstring → mlstring
  | «namespace».Short s => s
  | «namespace».Long mnm id => strcat (strcat mnm (implode (lit "."))) (id_to_str id)

/- HOL4: (∀nm fixes. pp_of_ast_t fixes (Atvar nm) = Var (pp_prefix (Short nm))) ∧
  (∀v1 v0 fixes. pp_of_ast_t fixes (Atfun v0 v1) = Fun «x» (Var (Short «pp_fun»))) ∧
  (∀xs nm fixes.
     pp_of_ast_t fixes (Atapp xs nm) =
     case nsLookup fixes nm of
       NONE => Apps (Var (pp_prefix nm)) (pp_of_ast_ts fixes xs)
     | SOME NONE => Fun «x» (App Opapp [Var (mod_pp (Short «unprintable»)); Lit (StrLit (id_to_str nm))])
     | SOME (SOME nm2) => Apps (Var (pp_prefix nm2)) (pp_of_ast_ts fixes xs)) ∧
  (∀ts fixes.
     pp_of_ast_t fixes (Attup ts) =
     Fun «x»
       (App Opapp
          [Var (mod_pp (Short «tuple»));
           Mat (Var (Short «x»)) [(con_x_i_pat NONE (LENGTH ts),x_i_list_f_apps (pp_of_ast_ts fixes ts))]])) ∧
  (∀fixes. pp_of_ast_ts fixes [] = []) ∧
  ∀tl h fixes. pp_of_ast_ts fixes (h::tl) = pp_of_ast_t fixes h::pp_of_ast_ts fixes tl -/
mutual
def pp_of_ast_t : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → ast_t → exp
  | fixes, Atvar nm => Ident (pp_prefix («namespace».Short nm))
  | fixes, Atfun v0 v1 => Fun (implode (lit "x")) (Ident («namespace».Short (implode (lit "pp_fun"))))
  | fixes, Atapp xs nm =>
    match «namespace».nsLookup fixes nm with
    | none => Apps (Ident (pp_prefix nm)) (pp_of_ast_ts fixes xs)
    | some v =>
      match v with
      | none =>
        Fun (implode (lit "x"))
          (App Opapp [Ident (mod_pp («namespace».Short (implode (lit "unprintable")))), Lit (StrLit (id_to_str nm))])
      | some nm2 => Apps (Ident (pp_prefix nm2)) (pp_of_ast_ts fixes xs)
  | fixes, Attup ts =>
    Fun (implode (lit "x"))
      (App Opapp
        [Ident (mod_pp («namespace».Short (implode (lit "tuple")))),
          Mat (Ident («namespace».Short (implode (lit "x"))))
            [(con_x_i_pat none (LENGTH ts), x_i_list_f_apps (pp_of_ast_ts fixes ts))]])
def pp_of_ast_ts : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → List ast_t → List exp
  | fixes, [] => []
  | fixes, h :: tl => pp_of_ast_t fixes h :: pp_of_ast_ts fixes tl
end

/- HOL4: ∀fixes tvars nm conss.
    mk_pps_for_type fixes (tvars,nm,conss) =
    (let
       (v,exp) =
         FOLDR (λnm (v,exp). (pppre nm,Fun v exp))
           («x»,
            Mat (Var (Short «x»))
              (MAP
                 (λ(conN,ts).
                    (con_x_i_pat (SOME (Short conN)) (LENGTH ts),
                     Apps (Var (mod_pp (Short «app_block»)))
                       [Lit (StrLit conN); x_i_list_f_apps (MAP (pp_of_ast_t fixes) ts)])) conss)) tvars
     in
       (pppre nm,v,exp)) -/
def mk_pps_for_type : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → List mlstring × mlstring × List (mlstring × List ast_t) → mlstring × mlstring × exp
  | fixes, (tvars, nm, conss) =>
    let (v, exp) :=
      FOLDR (fun nm (v, exp) => (pppre nm, Fun v exp))
        (implode (lit "x"),
          Mat (Ident («namespace».Short (implode (lit "x"))))
            (MAP
              (fun (conN, ts) =>
                (con_x_i_pat (some («namespace».Short conN)) (LENGTH ts),
                  Apps (Ident (mod_pp («namespace».Short (implode (lit "app_block")))))
                    [Lit (StrLit conN), x_i_list_f_apps (MAP (pp_of_ast_t fixes) ts)]))
              conss))
        tvars;
    (pppre nm, v, exp)

/- HOL4: ∀fixes funs. mk_pp_type fixes funs = Dletrec NoLocs (MAP (mk_pps_for_type fixes) funs) -/
def mk_pp_type (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (funs : List (List mlstring × mlstring × List (mlstring × List ast_t))) : dec :=
  Dletrec NoLocs (MAP (mk_pps_for_type fixes) funs)

/- HOL4: ∀fixes tvars nm ast_t.
    mk_pp_tabbrev fixes tvars nm ast_t =
    (let
       body = FOLDR (λnm exp. Fun (pppre nm) exp) (pp_of_ast_t fixes ast_t) tvars
     in
       Dlet NoLocs (Pvar (pppre nm)) (Fun «x» (App Opapp [body; Var (Short «x»)]))) -/
def mk_pp_tabbrev (fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))) (tvars : List mlstring) (nm : mlstring) (ast_t : ast.ast_t) : dec :=
  let body := FOLDR (fun nm exp => Fun (pppre nm) exp) (pp_of_ast_t fixes ast_t) tvars;
  Dlet NoLocs (Pvar (pppre nm))
    (Fun (implode (lit "x")) (App Opapp [body, Ident («namespace».Short (implode (lit "x")))]))

/- HOL4: pps_for_dec fixes (Dtype locs type_def) = [mk_pp_type fixes type_def] ∧
  pps_for_dec fixes (Dtabbrev locs tvars nm ast_t) = [mk_pp_tabbrev fixes tvars nm ast_t] ∧
  pps_for_dec v0 (Dlet v2 v3 v4) = [] ∧ pps_for_dec v0 (Dletrec v5 v6) = [] ∧ pps_for_dec v0 (Dexn v13 v14 v15) = [] ∧
  pps_for_dec v0 (Dmod v16 v17) = [] ∧ pps_for_dec v0 (Dlocal v18 v19) = [] ∧ pps_for_dec v0 (Denv v20) = [] ∧
  pps_for_dec v0 (Dopen v21 v22) = [] -/
def pps_for_dec : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → dec → List dec
  | fixes, Dtype locs type_def => [mk_pp_type fixes type_def]
  | fixes, Dtabbrev locs tvars nm ast_t => [mk_pp_tabbrev fixes tvars nm ast_t]
  | v0, Dlet v2 v3 v4 => []
  | v0, Dletrec v5 v6 => []
  | v0, Dexn v13 v14 v15 => []
  | v0, Dmod v16 v17 => []
  | v0, Dlocal v18 v19 => []
  | v0, Denv v20 => []
  | v0, Dopen v21 v22 => []

/- HOL4: (∀fixes. add_pp_decs fixes [] = []) ∧
  (∀modN fixes decs2 decs.
     add_pp_decs fixes (Dmod modN decs::decs2) = Dmod modN (add_pp_decs fixes decs)::add_pp_decs fixes decs2) ∧
  (∀ldecs fixes decs2 decs.
     add_pp_decs fixes (Dlocal ldecs decs::decs2) =
     Dlocal (add_pp_decs fixes ldecs) (add_pp_decs fixes decs)::add_pp_decs fixes decs2) ∧
  (∀v6 v5 v4 fixes decs.
     add_pp_decs fixes (Dlet v4 v5 v6::decs) =
     Dlet v4 v5 v6::pps_for_dec fixes (Dlet v4 v5 v6) ++ add_pp_decs fixes decs) ∧
  (∀v8 v7 fixes decs.
     add_pp_decs fixes (Dletrec v7 v8::decs) =
     Dletrec v7 v8::pps_for_dec fixes (Dletrec v7 v8) ++ add_pp_decs fixes decs) ∧
  (∀v9 v10 fixes decs.
     add_pp_decs fixes (Dtype v9 v10::decs) = Dtype v9 v10::pps_for_dec fixes (Dtype v9 v10) ++ add_pp_decs fixes decs) ∧
  (∀v14 v13 v12 v11 fixes decs.
     add_pp_decs fixes (Dtabbrev v11 v12 v13 v14::decs) =
     Dtabbrev v11 v12 v13 v14::pps_for_dec fixes (Dtabbrev v11 v12 v13 v14) ++ add_pp_decs fixes decs) ∧
  (∀v17 v16 v15 fixes decs.
     add_pp_decs fixes (Dexn v15 v16 v17::decs) =
     Dexn v15 v16 v17::pps_for_dec fixes (Dexn v15 v16 v17) ++ add_pp_decs fixes decs) ∧
  (∀v22 fixes decs.
     add_pp_decs fixes (Denv v22::decs) = Denv v22::pps_for_dec fixes (Denv v22) ++ add_pp_decs fixes decs) ∧
  ∀v24 v23 fixes decs.
    add_pp_decs fixes (Dopen v23 v24::decs) = Dopen v23 v24::pps_for_dec fixes (Dopen v23 v24) ++ add_pp_decs fixes decs -/
def add_pp_decs : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring)) → List dec → List dec
  | fixes, [] => []
  | fixes, Dmod modN decs :: decs2 => Dmod modN (add_pp_decs fixes decs) :: add_pp_decs fixes decs2
  | fixes, Dlocal ldecs decs :: decs2 =>
    Dlocal (add_pp_decs fixes ldecs) (add_pp_decs fixes decs) :: add_pp_decs fixes decs2
  | fixes, Dlet v4 v5 v6 :: decs =>
    APPEND (Dlet v4 v5 v6 :: pps_for_dec fixes (Dlet v4 v5 v6)) (add_pp_decs fixes decs)
  | fixes, Dletrec v7 v8 :: decs =>
    APPEND (Dletrec v7 v8 :: pps_for_dec fixes (Dletrec v7 v8)) (add_pp_decs fixes decs)
  | fixes, Dtype v9 v10 :: decs =>
    APPEND (Dtype v9 v10 :: pps_for_dec fixes (Dtype v9 v10)) (add_pp_decs fixes decs)
  | fixes, Dtabbrev v11 v12 v13 v14 :: decs =>
    APPEND (Dtabbrev v11 v12 v13 v14 :: pps_for_dec fixes (Dtabbrev v11 v12 v13 v14)) (add_pp_decs fixes decs)
  | fixes, Dexn v15 v16 v17 :: decs =>
    APPEND (Dexn v15 v16 v17 :: pps_for_dec fixes (Dexn v15 v16 v17)) (add_pp_decs fixes decs)
  | fixes, Denv v22 :: decs => APPEND (Denv v22 :: pps_for_dec fixes (Denv v22)) (add_pp_decs fixes decs)
  | fixes, Dopen v23 v24 :: decs =>
    APPEND (Dopen v23 v24 :: pps_for_dec fixes (Dopen v23 v24)) (add_pp_decs fixes decs)

end typeDecToPP
