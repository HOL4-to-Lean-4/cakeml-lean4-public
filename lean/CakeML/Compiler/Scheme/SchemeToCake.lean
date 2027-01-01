import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.M16Library
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_to_cake
open HOL
open ast (AallocFixed App Arith Asub Atapp Atfun Atvar Aw8alloc Con Dlet Dletrec Dtype Equality FFI Fun IntLit IntT Let Mat NoLocs Opapp Opassign Opderef Opref Pany Pcon Pvar StrLit Word8 arith ast_t dec locs op pat prim_type)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)
open scheme_ast (prim static_scope)

/- HOL4: (∀p. lit_to_ml_val (LitPrim p) =
       Con (SOME (Short «Prim»))
         [case p of
            SAdd => Con (SOME (Short «SAdd»)) []
          | SMul => Con (SOME (Short «SMul»)) []
          | SMinus => Con (SOME (Short «SMinus»)) []
          | SEqv => Con (SOME (Short «SEqv»)) []
          | CallCC => Con (SOME (Short «CallCC»)) []
          | Cons => Con (SOME (Short «Cons»)) []
          | Car => Con (SOME (Short «Car»)) []
          | Cdr => Con (SOME (Short «Cdr»)) []
          | IsNull => Con (SOME (Short «IsNull»)) []
          | IsPair => Con (SOME (Short «IsPair»)) []]) ∧
  (∀n. lit_to_ml_val (LitNum n) = Con (SOME (Short «SNum»)) [Lit (IntLit n)]) ∧
  (∀b. lit_to_ml_val (LitBool b) = Con (SOME (Short «SBool»)) [Con (SOME (Short (if b then «True» else «False»))) []]) ∧
  lit_to_ml_val LitNull = Con (SOME (Short «Null»)) [] -/
def lit_to_ml_val : scheme_ast.lit → ast.exp
  | scheme_ast.lit.LitPrim p =>
    Con (some («namespace».Short (implode (lit "Prim"))))
      [match p with
        | .SAdd => Con (some («namespace».Short (implode (lit "SAdd")))) []
        | .SMul => Con (some («namespace».Short (implode (lit "SMul")))) []
        | .SMinus => Con (some («namespace».Short (implode (lit "SMinus")))) []
        | .SEqv => Con (some («namespace».Short (implode (lit "SEqv")))) []
        | .CallCC => Con (some («namespace».Short (implode (lit "CallCC")))) []
        | .Cons => Con (some («namespace».Short (implode (lit "Cons")))) []
        | .Car => Con (some («namespace».Short (implode (lit "Car")))) []
        | .Cdr => Con (some («namespace».Short (implode (lit "Cdr")))) []
        | .IsNull => Con (some («namespace».Short (implode (lit "IsNull")))) []
        | .IsPair => Con (some («namespace».Short (implode (lit "IsPair")))) []]
  | scheme_ast.lit.LitNum n => Con (some («namespace».Short (implode (lit "SNum")))) [ast.Lit (IntLit n)]
  | scheme_ast.lit.LitBool b =>
    Con (some («namespace».Short (implode (lit "SBool"))))
      [Con (some («namespace».Short (if b then implode (lit "True") else implode (lit "False")))) []]
  | scheme_ast.lit.LitNull => Con (some («namespace».Short (implode (lit "Null")))) []

/- HOL4: cons_list [] = Con (SOME (Short «[]»)) [] ∧ ∀x xs. cons_list (x::xs) = Con (SOME (Short «::»)) [x; cons_list xs] -/
def cons_list : List ast.exp → ast.exp
  | [] => Con (some («namespace».Short (implode (lit "[]")))) []
  | x :: xs => Con (some («namespace».Short (implode (lit "::")))) [x, cons_list xs]

/- HOL4: (∀ce.
     proc_ml [] NONE ce =
     Mat (Var (Short «ts»))
       [(Pcon (SOME (Short «[]»)) [],ce); (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Wrong number of arguments»)])]) ∧
  (∀x ce.
     proc_ml [] (SOME x) ce =
     Let (SOME («var» ^ x))
       (App Opref [Con (SOME (Short «Some»)) [App Opapp [Var (Short «allocate_list»); Var (Short «ts»)]]]) ce) ∧
  ∀xs xp x ce.
    proc_ml (x::xs) xp ce =
    (let
       inner = proc_ml xs xp ce
     in
       Mat (Var (Short «ts»))
         [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Wrong number of arguments»)]);
          (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
           Let (SOME («var» ^ x)) (App Opref [Con (SOME (Short «Some»)) [Var (Short «t»)]]) inner)]) -/
def proc_ml : List mlstring → Option mlstring → ast.exp → ast.exp
  | [], none, ce =>
    Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [], ce),
        (Pany,
          Con (some («namespace».Short (implode (lit "Ex"))))
            [ast.Lit (StrLit (implode (lit "Wrong number of arguments")))])]
  | [], some x, ce =>
    Let (some (strcat (implode (lit "var")) x))
      (App Opref
        [Con (some («namespace».Short (implode (lit "Some"))))
            [App Opapp
                [ast.Ident («namespace».Short (implode (lit "allocate_list"))),
                  ast.Ident («namespace».Short (implode (lit "ts")))]]])
      ce
  | x :: xs, xp, ce =>
    let inner := proc_ml xs xp ce;
    Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "Ex"))))
            [ast.Lit (StrLit (implode (lit "Wrong number of arguments")))]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
          Let (some (strcat (implode (lit "var")) x))
            (App Opref
              [Con (some («namespace».Short (implode (lit "Some")))) [ast.Ident («namespace».Short (implode (lit "t")))]])
            inner)]

/- HOL4: (∀inner. letpreinit_ml [] inner = inner) ∧
  ∀x xs inner.
    letpreinit_ml (x::xs) inner =
    Let (SOME («var» ^ x)) (App Opref [Con (SOME (Short «None»)) []]) (letpreinit_ml xs inner) -/
def letpreinit_ml : List mlstring → ast.exp → ast.exp
  | [], inner => inner
  | x :: xs, inner =>
    Let (some (strcat (implode (lit "var")) x)) (App Opref [Con (some («namespace».Short (implode (lit "None")))) []])
      (letpreinit_ml xs inner)

/- HOL4: ∀t k x.
    refunc_set t k x =
    Let NONE (App Opassign [Var (Short («var» ^ x)); Con (SOME (Short «Some»)) [t]])
      (App Opapp [Var (Short k); Con (SOME (Short «Wrong»)) [Lit (StrLit «Unspecified»)]]) -/
def refunc_set (t : ast.exp) (k : mlstring) (x : mlstring) : ast.exp :=
  Let none
    (App Opassign
      [ast.Ident («namespace».Short (strcat (implode (lit "var")) x)),
        Con (some («namespace».Short (implode (lit "Some")))) [t]])
    (App Opapp
      [ast.Ident («namespace».Short k),
        Con (some («namespace».Short (implode (lit "Wrong")))) [ast.Lit (StrLit (implode (lit "Unspecified")))]])

/- HOL4: (∀inner. letinit_ml [] inner = inner) ∧
  ∀xts x t inner.
    letinit_ml ((x,t)::xts) inner =
    Let NONE (App Opassign [Var (Short («var» ^ x)); Con (SOME (Short «Some»)) [t]]) (letinit_ml xts inner) -/
def letinit_ml : List (mlstring × ast.exp) → ast.exp → ast.exp
  | [], inner => inner
  | (x, t) :: xts, inner =>
    Let none
      (App Opassign
        [ast.Ident («namespace».Short (strcat (implode (lit "var")) x)),
          Con (some («namespace».Short (implode (lit "Some")))) [t]])
      (letinit_ml xts inner)

/- HOL4: (∀v k. cps_transform (Lit v) k = (let mlv = lit_to_ml_val v in App Opapp [Var (Short k); mlv])) ∧
  (∀t k f c.
     cps_transform (Cond c t f) k =
     Let (SOME «k»)
       (Fun «t»
          (Mat (Var (Short «t»))
             [(Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «False»)) []],cps_transform f k);
              (Pany,cps_transform t k)])) (cps_transform c «k»)) ∧
  (∀k fn args.
     cps_transform (Apply fn args) k =
     Let (SOME «k») (Fun «t» (cps_transform_app (Var (Short «t»)) [] args k)) (cps_transform fn «k»)) ∧
  (∀x k.
     cps_transform (Ident x) k =
     Mat (App Opderef [Var (Short («var» ^ x))])
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Letrec variable touched»)]);
        (Pcon (SOME (Short «Some»)) [Pvar «t»],App Opapp [Var (Short k); Var (Short «t»)])]) ∧
  (∀xs xp k e.
     cps_transform (Lambda xs xp e) k =
     App Opapp [Var (Short k); Con (SOME (Short «Proc»)) [Fun «k» (Fun «ts» (proc_ml xs xp (cps_transform e «k»)))]]) ∧
  (∀k es e. cps_transform (Begin es e) k = cps_transform_seq k es e) ∧
  (∀x k e. cps_transform (Set x e) k = Let (SOME «k») (Fun «t» (refunc_set (Var (Short «t»)) k x)) (cps_transform e «k»)) ∧
  (∀k e bs. cps_transform (Letrec bs e) k = letpreinit_ml (MAP FST bs) (cps_transform_letinit [] bs e k)) ∧
  (∀k e bs.
     cps_transform (Letrecstar bs e) k = letpreinit_ml (MAP FST bs) (cps_transform (Begin (MAP (UNCURRY Set) bs) e) k)) ∧
  (∀ts tfn k es e.
     cps_transform_app tfn ts (e::es) k =
     (let
        t = «t» ^ toString (LENGTH ts);
        inner = cps_transform_app tfn (Var (Short t)::ts) es k
      in
        Let (SOME «k») (Fun t inner) (cps_transform e «k»))) ∧
  (∀ts tfn k.
     cps_transform_app tfn ts [] k =
     App Opapp [App Opapp [App Opapp [Var (Short «app»); Var (Short k)]; tfn]; cons_list (REVERSE ts)]) ∧
  (∀xts k e. cps_transform_letinit xts [] e k = letinit_ml xts (cps_transform e k)) ∧
  (∀xts x k e' e bs.
     cps_transform_letinit xts ((x,e')::bs) e k =
     (let
        t = «t» ^ toString (LENGTH xts);
        inner = cps_transform_letinit ((x,Var (Short t))::xts) bs e k
      in
        Let (SOME «k») (Fun t inner) (cps_transform e' «k»))) ∧ (∀k e. cps_transform_seq k [] e = cps_transform e k) ∧
  ∀k es e' e.
    cps_transform_seq k (e'::es) e = Let (SOME «k») (Fun «_» (cps_transform_seq k es e)) (cps_transform e' «k») -/
mutual
def cps_transform : scheme_ast.exp → mlstring → ast.exp
  | scheme_ast.exp.Lit v, k =>
    let mlv := lit_to_ml_val v;
    App Opapp [ast.Ident («namespace».Short k), mlv]
  | scheme_ast.exp.Cond c t f, k =>
    Let (some (implode (lit "k")))
      (Fun (implode (lit "t"))
        (Mat (ast.Ident («namespace».Short (implode (lit "t"))))
          [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                [Pcon (some («namespace».Short (implode (lit "False")))) []],
              cps_transform f k),
            (Pany, cps_transform t k)]))
      (cps_transform c (implode (lit "k")))
  | scheme_ast.exp.Apply fn args, k =>
    Let (some (implode (lit "k")))
      (Fun (implode (lit "t")) (cps_transform_app (ast.Ident («namespace».Short (implode (lit "t")))) [] args k))
      (cps_transform fn (implode (lit "k")))
  | scheme_ast.exp.Ident x, k =>
    Mat (App Opderef [ast.Ident («namespace».Short (strcat (implode (lit "var")) x))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "Ex"))))
            [ast.Lit (StrLit (implode (lit "Letrec variable touched")))]),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "t"))],
          App Opapp [ast.Ident («namespace».Short k), ast.Ident («namespace».Short (implode (lit "t")))])]
  | scheme_ast.exp.Lambda xs xp e, k =>
    App Opapp
      [ast.Ident («namespace».Short k),
        Con (some («namespace».Short (implode (lit "Proc"))))
          [Fun (implode (lit "k")) (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform e (implode (lit "k")))))]]
  | scheme_ast.exp.Begin es e, k => cps_transform_seq k es e
  | scheme_ast.exp.Set x e, k =>
    Let (some (implode (lit "k")))
      (Fun (implode (lit "t")) (refunc_set (ast.Ident («namespace».Short (implode (lit "t")))) k x))
      (cps_transform e (implode (lit "k")))
  | scheme_ast.exp.Letrec bs e, k => letpreinit_ml (MAP Prod.fst bs) (cps_transform_letinit [] bs e k)
  | scheme_ast.exp.Letrecstar bs e, k =>
    letpreinit_ml (MAP Prod.fst bs)
      (cps_transform (scheme_ast.exp.Begin (MAP (fun (x, x_1) => scheme_ast.exp.Set x x_1) bs) e) k)
  termination_by e _ => (sizeOf e, match e with | .Letrecstar _ _ => 1 | _ => 0)
  decreasing_by
    all_goals
      have hs : ∀ bs : List (mlstring.mlstring × scheme_ast.exp), sizeOf (HOL.MAP (fun (x, y) => scheme_ast.exp.Set x y) bs) = sizeOf bs := by
        intro bs
        induction bs with
        | nil => rfl
        | cons a bs ih => obtain ⟨x, e⟩ := a; simp only [HOL.MAP, List.map] at *; simp [ih]
      simp_wf
      first
      | (apply Prod.Lex.left; first | omega | (simp; done) | (simp; omega) | hol_decreasing)
      | (rw [hs]; exact Prod.Lex.right _ (by decide))
def cps_transform_app : ast.exp → List ast.exp → List scheme_ast.exp → mlstring → ast.exp
  | tfn, ts, e :: es, k =>
    let t := strcat (implode (lit "t")) (num_to_str (LENGTH ts));
    let inner := cps_transform_app tfn (ast.Ident («namespace».Short t) :: ts) es k;
    Let (some (implode (lit "k"))) (Fun t inner) (cps_transform e (implode (lit "k")))
  | tfn, ts, [], k =>
    App Opapp
      [App Opapp [App Opapp [ast.Ident («namespace».Short (implode (lit "app"))), ast.Ident («namespace».Short k)], tfn],
        cons_list (REVERSE ts)]
  termination_by _ _ es _ => (sizeOf es, 2)
  decreasing_by
    all_goals
      have hs : ∀ bs : List (mlstring.mlstring × scheme_ast.exp), sizeOf (HOL.MAP (fun (x, y) => scheme_ast.exp.Set x y) bs) = sizeOf bs := by
        intro bs
        induction bs with
        | nil => rfl
        | cons a bs ih => obtain ⟨x, e⟩ := a; simp only [HOL.MAP, List.map] at *; simp [ih]
      simp_wf
      first
      | (apply Prod.Lex.left; first | omega | (simp; done) | (simp; omega) | hol_decreasing)
      | (rw [hs]; exact Prod.Lex.right _ (by decide))
def cps_transform_letinit : List (mlstring × ast.exp) → List (mlstring × scheme_ast.exp) → scheme_ast.exp → mlstring → ast.exp
  | xts, [], e, k => letinit_ml xts (cps_transform e k)
  | xts, (x, e') :: bs, e, k =>
    let t := strcat (implode (lit "t")) (num_to_str (LENGTH xts));
    let inner := cps_transform_letinit ((x, ast.Ident («namespace».Short t)) :: xts) bs e k;
    Let (some (implode (lit "k"))) (Fun t inner) (cps_transform e' (implode (lit "k")))
  termination_by _ bs e _ => (sizeOf bs + sizeOf e, 2)
  decreasing_by
    all_goals
      have hs : ∀ bs : List (mlstring.mlstring × scheme_ast.exp), sizeOf (HOL.MAP (fun (x, y) => scheme_ast.exp.Set x y) bs) = sizeOf bs := by
        intro bs
        induction bs with
        | nil => rfl
        | cons a bs ih => obtain ⟨x, e⟩ := a; simp only [HOL.MAP, List.map] at *; simp [ih]
      simp_wf
      first
      | (apply Prod.Lex.left; first | omega | (simp; done) | (simp; omega) | hol_decreasing)
      | (rw [hs]; exact Prod.Lex.right _ (by decide))
def cps_transform_seq : mlstring → List scheme_ast.exp → scheme_ast.exp → ast.exp
  | k, [], e => cps_transform e k
  | k, e' :: es, e =>
    Let (some (implode (lit "k"))) (Fun (implode (lit "_")) (cps_transform_seq k es e))
      (cps_transform e' (implode (lit "k")))
  termination_by _ es e => (sizeOf es + sizeOf e, 2)
  decreasing_by
    all_goals
      have hs : ∀ bs : List (mlstring.mlstring × scheme_ast.exp), sizeOf (HOL.MAP (fun (x, y) => scheme_ast.exp.Set x y) bs) = sizeOf bs := by
        intro bs
        induction bs with
        | nil => rfl
        | cons a bs ih => obtain ⟨x, e⟩ := a; simp only [HOL.MAP, List.map] at *; simp [ih]
      simp_wf
      first
      | (apply Prod.Lex.left; first | omega | (simp; done) | (simp; omega) | hol_decreasing)
      | (rw [hs]; exact Prod.Lex.right _ (by decide))
end

/- HOL4: ∀p. compile_scheme_prog p = Let (SOME «k») (Fun «t» (Var (Short «t»))) (cps_transform p «k») -/
def compile_scheme_prog (p : scheme_ast.exp) : ast.exp :=
  Let (some (implode (lit "k"))) (Fun (implode (lit "t")) (ast.Ident («namespace».Short (implode (lit "t")))))
    (cps_transform p (implode (lit "k")))

/- HOL4: ∀e. cake_print e = [Dlet NoLocs Pany (App Opapp [Var (Short «print»); e])] -/
def cake_print (e : ast.exp) : List dec :=
  [Dlet NoLocs Pany (App Opapp [ast.Ident («namespace».Short (implode (lit "print"))), e])]

/- HOL4: scheme_basis_types =
  [Dtype NoLocs [([«'a»],«option»,[(«None»,[]); («Some»,[Atvar «'a»])])];
   Dtype NoLocs
     [([],«sprim»,
       [(«SAdd»,[]); («SMul»,[]); («SMinus»,[]); («SEqv»,[]); («CallCC»,[]); («Cons»,[]); («Car»,[]); («Cdr»,[]);
        («IsNull»,[]); («IsPair»,[])])];
   Dtype NoLocs
     [([],«sval»,
       [(«SNum»,[Atapp [] (Short «int»)]); («SBool»,[Atapp [] (Short «bool»)]); («Prim»,[Atapp [] (Short «sprim»)]);
        («Null»,[]); («PairP»,[Atapp [] (Short «sval»)]); («Wrong»,[Atapp [] (Short «string»)]);
        («Ex»,[Atapp [] (Short «string»)]);
        («Proc»,
         [Atfun (Atfun (Atapp [] (Short «sval»)) (Atapp [] (Short «sval»)))
            (Atfun (Atapp [Atapp [] (Short «sval»)] (Short «list»)) (Atapp [] (Short «sval»)))]);
        («Throw»,[Atfun (Atapp [] (Short «sval»)) (Atapp [] (Short «sval»))])])]] -/
def scheme_basis_types : List dec :=
  [Dtype NoLocs
      [([implode (lit "'a")], implode (lit "option"),
          [(implode (lit "None"), []), (implode (lit "Some"), [Atvar (implode (lit "'a"))])])],
    Dtype NoLocs
      [([], implode (lit "sprim"),
          [(implode (lit "SAdd"), []), (implode (lit "SMul"), []), (implode (lit "SMinus"), []),
            (implode (lit "SEqv"), []), (implode (lit "CallCC"), []), (implode (lit "Cons"), []),
            (implode (lit "Car"), []), (implode (lit "Cdr"), []), (implode (lit "IsNull"), []),
            (implode (lit "IsPair"), [])])],
    Dtype NoLocs
      [([], implode (lit "sval"),
          [(implode (lit "SNum"), [Atapp [] («namespace».Short (implode (lit "int")))]),
            (implode (lit "SBool"), [Atapp [] («namespace».Short (implode (lit "bool")))]),
            (implode (lit "Prim"), [Atapp [] («namespace».Short (implode (lit "sprim")))]), (implode (lit "Null"), []),
            (implode (lit "PairP"), [Atapp [] («namespace».Short (implode (lit "sval")))]),
            (implode (lit "Wrong"), [Atapp [] («namespace».Short (implode (lit "string")))]),
            (implode (lit "Ex"), [Atapp [] («namespace».Short (implode (lit "string")))]),
            (implode (lit "Proc"),
              [Atfun
                  (Atfun (Atapp [] («namespace».Short (implode (lit "sval"))))
                    (Atapp [] («namespace».Short (implode (lit "sval")))))
                  (Atfun
                    (Atapp [Atapp [] («namespace».Short (implode (lit "sval")))]
                      («namespace».Short (implode (lit "list"))))
                    (Atapp [] («namespace».Short (implode (lit "sval")))))]),
            (implode (lit "Throw"),
              [Atfun (Atapp [] («namespace».Short (implode (lit "sval"))))
                  (Atapp [] («namespace».Short (implode (lit "sval"))))])])]]

/- HOL4: scheme_basis =
  [Dletrec NoLocs
     [(«sadd»,«k»,
       Fun «n»
         (Fun «ts»
            (Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                 Mat (Var (Short «t»))
                   [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                           App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                    (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))];
   Dletrec NoLocs
     [(«smul»,«k»,
       Fun «n»
         (Fun «ts»
            (Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                 Mat (Var (Short «t»))
                   [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «smul»); Var (Short «k»)];
                           App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                    (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))];
   Dlet NoLocs (Pvar «sminus»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                    Mat (Var (Short «ts'»))
                      [(Pcon (SOME (Short «[]»)) [],
                        App Opapp
                          [Var (Short «k»);
                           Con (SOME (Short «SNum»)) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «n»)]]]);
                       (Pany,
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Short «sadd»);
                                 Fun «t»
                                   (Mat (Var (Short «t»))
                                      [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                        App Opapp
                                          [Var (Short «k»);
                                           Con (SOME (Short «SNum»))
                                             [App (Arith Sub IntT) [Var (Short «n»); Var (Short «m»)]]]);
                                       (Pany,App Opapp [Var (Short «k»); Var (Short «t»)])])]; Lit (IntLit 0)];
                           Var (Short «ts'»)])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])));
   Dlet NoLocs (Pvar «seqv»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                    Mat (Var (Short «ts''»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Mat (Var (Short «t1»))
                          [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                            Mat (Var (Short «t2»))
                              [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                App Opapp
                                  [Var (Short «k»);
                                   Con (SOME (Short «SBool»)) [App Equality [Var (Short «n»); Var (Short «m»)]]]);
                               (Pany,
                                App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                           (Pcon (SOME (Short «SBool»)) [Pvar «b»],
                            Mat (Var (Short «t2»))
                              [(Pcon (SOME (Short «SBool»)) [Pvar «b'»],
                                App Opapp
                                  [Var (Short «k»);
                                   Con (SOME (Short «SBool»)) [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                               (Pany,
                                App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                           (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                       (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])));
   Dlet NoLocs (Pvar «cons»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                    Mat (Var (Short «ts''»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Let (SOME «t»)
                          (Con (SOME (Short «PairP»)) [App AallocFixed [Var (Short «t1»); Var (Short «t2»)]])
                          (App Opapp [Var (Short «k»); Var (Short «t»)]));
                       (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])));
   Dlet NoLocs (Pvar «car»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «t»))
                      [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                        Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 0)])
                          (App Opapp [Var (Short «k»); Var (Short «t»)]));
                       (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take car of non-pair»)])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])));
   Dlet NoLocs (Pvar «cdr»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «t»))
                      [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                        Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 1)])
                          (App Opapp [Var (Short «k»); Var (Short «t»)]));
                       (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take cdr of non-pair»)])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])));
   Dlet NoLocs (Pvar «isnull»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «t»))
                      [(Pcon (SOME (Short «Null»)) [],
                        App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                       (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])));
   Dlet NoLocs (Pvar «ispair»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «t»))
                      [(Pcon (SOME (Short «PairP»)) [Pany],
                        App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                       (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])));
   Dlet NoLocs (Pvar «throw»)
     (Fun «k»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «ts'»))
                  [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Var (Short «t»)]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))] -/
def scheme_basis : List dec :=
  [Dletrec NoLocs
      [(implode (lit "sadd"), implode (lit "k"),
          Fun (implode (lit "n"))
            (Fun (implode (lit "ts"))
              (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [ast.Ident («namespace».Short (implode (lit "k"))),
                        Con (some («namespace».Short (implode (lit "SNum"))))
                          [ast.Ident («namespace».Short (implode (lit "n")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                      [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  App (Arith ast.Add IntT)
                                    [ast.Ident («namespace».Short (implode (lit "n"))),
                                      ast.Ident («namespace».Short (implode (lit "tn")))]],
                              ast.Ident («namespace».Short (implode (lit "ts'")))]),
                        (Pany,
                          Con (some («namespace».Short (implode (lit "Ex"))))
                            [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))],
    Dletrec NoLocs
      [(implode (lit "smul"), implode (lit "k"),
          Fun (implode (lit "n"))
            (Fun (implode (lit "ts"))
              (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [ast.Ident («namespace».Short (implode (lit "k"))),
                        Con (some («namespace».Short (implode (lit "SNum"))))
                          [ast.Ident («namespace».Short (implode (lit "n")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                    Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                      [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "smul"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  App (Arith ast.Mul IntT)
                                    [ast.Ident («namespace».Short (implode (lit "n"))),
                                      ast.Ident («namespace».Short (implode (lit "tn")))]],
                              ast.Ident («namespace».Short (implode (lit "ts'")))]),
                        (Pany,
                          Con (some («namespace».Short (implode (lit "Ex"))))
                            [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))],
    Dlet NoLocs (Pvar (implode (lit "sminus")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                  [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                      Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "k"))),
                                Con (some («namespace».Short (implode (lit "SNum"))))
                                  [App (Arith ast.Sub IntT)
                                      [ast.Lit (IntLit (int_of_num 0)),
                                        ast.Ident («namespace».Short (implode (lit "n")))]]]),
                          (Pany,
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                        Fun (implode (lit "t"))
                                          (Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                            [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                  [Pvar (implode (lit "m"))],
                                                App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SNum"))))
                                                      [App (Arith ast.Sub IntT)
                                                          [ast.Ident («namespace».Short (implode (lit "n"))),
                                                            ast.Ident («namespace».Short (implode (lit "m")))]]]),
                                              (Pany,
                                                App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Ident («namespace».Short (implode (lit "t")))])])],
                                    ast.Lit (IntLit (int_of_num 0))],
                                ast.Ident («namespace».Short (implode (lit "ts'")))])]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])]))),
    Dlet NoLocs (Pvar (implode (lit "seqv")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                      Mat (ast.Ident («namespace».Short (implode (lit "ts''"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat (ast.Ident («namespace».Short (implode (lit "t1"))))
                              [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                                  Mat (ast.Ident («namespace».Short (implode (lit "t2"))))
                                    [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "m"))],
                                        App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "k"))),
                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                              [App Equality
                                                  [ast.Ident («namespace».Short (implode (lit "n"))),
                                                    ast.Ident («namespace».Short (implode (lit "m")))]]]),
                                      (Pany,
                                        App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "k"))),
                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                              [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                (Pcon (some («namespace».Short (implode (lit "SBool")))) [Pvar (implode (lit "b"))],
                                  Mat (ast.Ident («namespace».Short (implode (lit "t2"))))
                                    [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                          [Pvar (implode (lit "b'"))],
                                        App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "k"))),
                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                              [App Equality
                                                  [ast.Ident («namespace».Short (implode (lit "b"))),
                                                    ast.Ident («namespace».Short (implode (lit "b'")))]]]),
                                      (Pany,
                                        App Opapp
                                          [ast.Ident («namespace».Short (implode (lit "k"))),
                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                              [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                (Pany,
                                  App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "k"))),
                                      Con (some («namespace».Short (implode (lit "SBool"))))
                                        [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                          (Pany,
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])]))),
    Dlet NoLocs (Pvar (implode (lit "cons")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                      Mat (ast.Ident («namespace».Short (implode (lit "ts''"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Let (some (implode (lit "t")))
                              (Con (some («namespace».Short (implode (lit "PairP"))))
                                [App AallocFixed
                                    [ast.Ident («namespace».Short (implode (lit "t1"))),
                                      ast.Ident («namespace».Short (implode (lit "t2")))]])
                              (App Opapp
                                [ast.Ident («namespace».Short (implode (lit "k"))),
                                  ast.Ident («namespace».Short (implode (lit "t")))])),
                          (Pany,
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])]))),
    Dlet NoLocs (Pvar (implode (lit "car")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                        [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pvar (implode (lit "pp"))],
                            Let (some (implode (lit "t")))
                              (App Asub
                                [ast.Ident («namespace».Short (implode (lit "pp"))), ast.Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [ast.Ident («namespace».Short (implode (lit "k"))),
                                  ast.Ident («namespace».Short (implode (lit "t")))])),
                          (Pany,
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [ast.Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])]))),
    Dlet NoLocs (Pvar (implode (lit "cdr")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                        [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pvar (implode (lit "pp"))],
                            Let (some (implode (lit "t")))
                              (App Asub
                                [ast.Ident («namespace».Short (implode (lit "pp"))), ast.Lit (IntLit (int_of_num 1))])
                              (App Opapp
                                [ast.Ident («namespace».Short (implode (lit "k"))),
                                  ast.Ident («namespace».Short (implode (lit "t")))])),
                          (Pany,
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [ast.Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])]))),
    Dlet NoLocs (Pvar (implode (lit "isnull")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                        [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "k"))),
                                Con (some («namespace».Short (implode (lit "SBool"))))
                                  [Con (some («namespace».Short (implode (lit "True")))) []]]),
                          (Pany,
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "k"))),
                                Con (some («namespace».Short (implode (lit "SBool"))))
                                  [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])]))),
    Dlet NoLocs (Pvar (implode (lit "ispair")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                        [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "k"))),
                                Con (some («namespace».Short (implode (lit "SBool"))))
                                  [Con (some («namespace».Short (implode (lit "True")))) []]]),
                          (Pany,
                            App Opapp
                              [ast.Ident («namespace».Short (implode (lit "k"))),
                                Con (some («namespace».Short (implode (lit "SBool"))))
                                  [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])]))),
    Dlet NoLocs (Pvar (implode (lit "throw")))
      (Fun (implode (lit "k"))
        (Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [ast.Ident («namespace».Short (implode (lit "k"))),
                          ast.Ident («namespace».Short (implode (lit "t")))]),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))]

/- HOL4: scheme_basis_list =
  Dletrec NoLocs
    [(«allocate_list»,«ts»,
      Mat (Var (Short «ts»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
          Con (SOME (Short «PairP»))
            [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])] -/
def scheme_basis_list : dec :=
  Dletrec NoLocs
    [(implode (lit "allocate_list"), implode (lit "ts"),
        Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Null")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
              Con (some («namespace».Short (implode (lit "PairP"))))
                [App AallocFixed
                    [ast.Ident («namespace».Short (implode (lit "t"))),
                      App Opapp
                        [ast.Ident («namespace».Short (implode (lit "allocate_list"))),
                          ast.Ident («namespace».Short (implode (lit "ts'")))]]])])]

/- HOL4: scheme_basis_app =
  Dletrec NoLocs
    [(«callcc»,«k»,
      Fun «ts»
        (Mat (Var (Short «ts»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
            (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
             Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],
                 Let (SOME «k'»)
                   (Fun «t0»
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                          cons_list [Var (Short «t0»)]]))
                   (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
     («app»,«k»,
      Fun «fn»
        (Mat (Var (Short «fn»))
           [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
             App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
             App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
             App Opapp [Var (Short «sminus»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],App Opapp [Var (Short «seqv»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],App Opapp [Var (Short «cons»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],App Opapp [Var (Short «car»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],App Opapp [Var (Short «cdr»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
             App Opapp [Var (Short «isnull»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
             App Opapp [Var (Short «ispair»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
             App Opapp [Var (Short «callcc»); Var (Short «k»)]);
            (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
            (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
            (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] -/
def scheme_basis_app : dec :=
  Dletrec NoLocs
    [(implode (lit "callcc"), implode (lit "k"),
        Fun (implode (lit "ts"))
          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ex"))))
                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Let (some (implode (lit "k'")))
                        (Fun (implode (lit "t0"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "app"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  ast.Ident («namespace».Short (implode (lit "t")))],
                              cons_list [ast.Ident («namespace».Short (implode (lit "t0")))]]))
                        (App Opapp
                          [ast.Ident («namespace».Short (implode (lit "k'"))),
                            Con (some («namespace».Short (implode (lit "Throw"))))
                              [ast.Ident («namespace».Short (implode (lit "k")))]])),
                    (Pany,
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])),
      (implode (lit "app"), implode (lit "k"),
        Fun (implode (lit "fn"))
          (Mat (ast.Ident («namespace».Short (implode (lit "fn"))))
            [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "sadd"))),
                        ast.Ident («namespace».Short (implode (lit "k")))],
                    ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                App Opapp
                  [App Opapp
                      [ast.Ident («namespace».Short (implode (lit "smul"))),
                        ast.Ident («namespace».Short (implode (lit "k")))],
                    ast.Lit (IntLit (int_of_num 1))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "sminus"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "seqv"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "cons"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "car"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "cdr"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "isnull"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "ispair"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Prim"))))
                  [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "callcc"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "e"))),
                    ast.Ident («namespace».Short (implode (lit "k")))]),
              (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                App Opapp
                  [ast.Ident («namespace».Short (implode (lit "throw"))),
                    ast.Ident («namespace».Short (implode (lit "k'")))]),
              (Pany,
                Fun (implode (lit "_"))
                  (Con (some («namespace».Short (implode (lit "Ex"))))
                    [ast.Lit (StrLit (implode (lit "Not a procedure")))]))]))]

/- HOL4: ∀p. static_scope_check p =
      if static_scope ∅ p then INR p else INL «Not statically scoped or duplicate parameter in lambda or letrec» -/
def static_scope_check (p : scheme_ast.exp) : mlstring ⊕ scheme_ast.exp :=
  if static_scope EMPTY p then Sum.inr p
  else Sum.inl (implode (lit "Not statically scoped or duplicate parameter in lambda or letrec"))

/- HOL4: ∀p. codegen p =
      INR
        (scheme_basis_types ++ scheme_basis ++ [scheme_basis_list; scheme_basis_app] ++
         [Dlet NoLocs (Pvar «res») (compile_scheme_prog p);
          Dlet NoLocs Pany
            (Mat (Var (Short «res»))
               [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                 App (FFI «scheme_out») [Lit (StrLit «num»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «True»)) []],
                 App (FFI «scheme_out») [Lit (StrLit «#t»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «False»)) []],
                 App (FFI «scheme_out») [Lit (StrLit «#f»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «Ex»)) [Pvar «ex»],
                 App (FFI «scheme_out») [Var (Short «ex»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «Wrong»)) [Pany],
                 App (FFI «scheme_out») [Lit (StrLit «unspecified»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «PairP»)) [Pany],
                 App (FFI «scheme_out») [Lit (StrLit «pair»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pcon (SOME (Short «Null»)) [],
                 App (FFI «scheme_out») [Lit (StrLit «null»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]);
                (Pany,App (FFI «scheme_out») [Lit (StrLit «proc»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])])]) -/
def codegen {α : Type} (p : scheme_ast.exp) : α ⊕ List dec :=
  Sum.inr
    (APPEND (APPEND (APPEND scheme_basis_types scheme_basis) [scheme_basis_list, scheme_basis_app])
      [Dlet NoLocs (Pvar (implode (lit "res"))) (compile_scheme_prog p),
        Dlet NoLocs Pany
          (Mat (ast.Ident («namespace».Short (implode (lit "res"))))
            [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "num"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "SBool"))))
                  [Pcon (some («namespace».Short (implode (lit "True")))) []],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "#t"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "SBool"))))
                  [Pcon (some («namespace».Short (implode (lit "False")))) []],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "#f"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "Ex")))) [Pvar (implode (lit "ex"))],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Ident («namespace».Short (implode (lit "ex"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "Wrong")))) [Pany],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "unspecified"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "pair"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pcon (some («namespace».Short (implode (lit "Null")))) [],
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "null"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]]),
              (Pany,
                App (FFI (implode (lit "scheme_out")))
                  [ast.Lit (StrLit (implode (lit "proc"))),
                    App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]])])])

end scheme_to_cake
