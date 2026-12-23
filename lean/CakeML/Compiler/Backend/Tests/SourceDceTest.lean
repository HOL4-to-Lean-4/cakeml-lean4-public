import CakeML.Compiler.Backend.SourceDce

noncomputable section
open Classical
namespace source_dce_test



open ast mlstring «namespace» source_dce

/- HOL4: compile_decs
    [Dlet l (Pvar «unused») (Fun «x» (Var (Short «x»)));
     Dlet l (Pvar «used») (Fun «y» (Var (Short «y»)));
     Dlet l Pany (App Opapp [Var (Short «used»); Lit (IntLit 4)])] =
    [Dlet l (Pvar «used») (Fun «y» (Var (Short «y»)));
     Dlet l Pany (App Opapp [Var (Short «used»); Lit (IntLit 4)])] -/
end source_dce_test

namespace Aux.M8PartB
open HOL mlstring
theorem litCompare (s t : String) :
    mlit s = mlit t ↔ decide (lit s = lit t) = true := by
  simp [mlit]

@[local simp] theorem unusedNe : mlit "unused" ≠ mlit "used" := by
  intro h
  exact (by decide : lit "unused" ≠ lit "used") (mlstring.implode.inj h)
end Aux.M8PartB

namespace source_dce_test
open ast mlstring «namespace» source_dce

attribute [local simp] HOL.EVERY HOL.MAP HOL.FDOM HOL.FUPDATE HOL.FEMPTY
  HOL.fdomsub HOL.DRESTRICT HOL.COMPL HOL.INSERT HOL.EMPTY misc.append_aux
  has_Denv_dec has_Denv_decs alloc_op dec_binds pat_bindings pats_bindings Var
  dest_int_lit pure_exp_pes strip_mod lookup_mod insert_mod upd_alist
  union_names union_longs HOL.FUNION HOL.EXISTS HOL.ALOOKUP
  compile_decs open_free_decs open_free_dec no_Open every_exp is_Open
  dce_decs dce_dec can_remove pure_exp pure_exp_list pure_op alloc_app total_pat
  total_pat_list is_used update_names delete_names delete_name prune_dec prune_pat
  prune_pat_list free_vars_dec free_vars free_vars_list free_vars_pes free_vars_funs
  add_name empty_names misc.SmartAppend misc.append

theorem test_unused (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "unused")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l (Pvar (mlit "used")) (Fun (mlit "y") (Var (Short (mlit "y")))),
         Dlet l Pany (App Opapp [Var (Short (mlit "used")), Lit (IntLit 4)])] =
        [Dlet l (Pvar (mlit "used")) (Fun (mlit "y") (Var (Short (mlit "y")))),
         Dlet l Pany (App Opapp [Var (Short (mlit "used")), Lit (IntLit 4)])] := by
  simp [compile_decs, open_free_decs, open_free_dec, no_Open, every_exp, is_Open,
    dce_decs, dce_dec, can_remove, pure_exp, pure_exp_list, pure_op, alloc_app, total_pat,
    total_pat_list, is_used, update_names, delete_names, delete_name,
    prune_dec, prune_pat, prune_pat_list, free_vars_dec, free_vars,
    free_vars_list, free_vars_pes, free_vars_funs, add_name, empty_names,
    misc.SmartAppend, misc.append]

/- HOL4: compile_decs
    [Dlet l (Pvar «x») (App (Arith Add IntT) [Lit (IntLit 1); Lit (IntLit 2)]);
     Dlet l (Pcon NONE [Pvar «a»; Pvar «b»])
       (Con NONE [Var (Short «x»); App Opderef [Var (Short «r»)]]);
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] -/
theorem test_pure (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "x")) (App (Arith ast.Add IntT) [Lit (IntLit 1), Lit (IntLit 2)]),
         Dlet l (Pcon none [Pvar (mlit "a"), Pvar (mlit "b")])
           (Con none [Var (Short (mlit "x")), App Opderef [Var (Short (mlit "r"))]]),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «r») (App Opref [Lit (IntLit 0)]);
     Dlet l (Pvar «a») (App AallocEmpty [Con NONE []]);
     Dlet l (Pvar «v») (App AallocFixed [Lit (IntLit 1); Lit (IntLit 2)]);
     Dlet l (Pvar «arr») (App Aalloc [Lit (IntLit 5); Lit (IntLit 0)]);
     Dlet l (Pvar «arr2»)
       (App Aalloc [Lannot (Tannot (Lit (IntLit 5)) (Atapp [] (Short «int»))) l;
                    Lit (IntLit 0)]);
     Dlet l (Pvar «bs») (App Aw8alloc [Lit (IntLit 5); Lit (Word8 0w)]);
     Dlet l (Pvar «t»)
       (App (ThunkOp (AllocThunk NotEvaluated)) [Fun «u» (Lit (IntLit 1))]);
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] -/
theorem test_alloc (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "r")) (App Opref [Lit (IntLit 0)]),
         Dlet l (Pvar (mlit "a")) (App AallocEmpty [Con none []]),
         Dlet l (Pvar (mlit "v")) (App AallocFixed [Lit (IntLit 1), Lit (IntLit 2)]),
         Dlet l (Pvar (mlit "arr")) (App Aalloc [Lit (IntLit 5), Lit (IntLit 0)]),
         Dlet l (Pvar (mlit "arr2"))
           (App Aalloc [Lannot (Tannot (Lit (IntLit 5)) (Atapp [] (Short (mlit "int")))) l,
                        Lit (IntLit 0)]),
         Dlet l (Pvar (mlit "bs")) (App Aw8alloc [Lit (IntLit 5), Lit (Word8 0)]),
         Dlet l (Pvar (mlit "t"))
           (App (ThunkOp (AllocThunk NotEvaluated)) [Fun (mlit "u") (Lit (IntLit 1))]),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)]);
     Dlet l Pany (App (Arith (Div RoundDown) IntT) [Lit (IntLit 1); Var (Short «n»)]);
     Dlet l Pany (App (FromTo IntT CharT) [Lit (IntLit 300)]);
     Dlet l Pany (App Asub [Var (Short «arr»); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Var (Short «n»); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Lit (IntLit (-1)); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Tannot (Lit (IntLit (-1)))
                                     (Atapp [] (Short «int»)); Lit (IntLit 0)]);
     Dlet l Pany (App Opapp [Var (Short «f»); Lit (IntLit 1)]);
     Dlet l Pany (Raise (Con (SOME (Short «Bind»)) []));
     Dlet l (Plit (IntLit 3)) (Lit (IntLit 3))] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)]);
     Dlet l Pany (App (Arith (Div RoundDown) IntT) [Lit (IntLit 1); Var (Short «n»)]);
     Dlet l Pany (App (FromTo IntT CharT) [Lit (IntLit 300)]);
     Dlet l Pany (App Asub [Var (Short «arr»); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Var (Short «n»); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Lit (IntLit (-1)); Lit (IntLit 0)]);
     Dlet l Pany (App Aalloc [Tannot (Lit (IntLit (-1)))
                                     (Atapp [] (Short «int»)); Lit (IntLit 0)]);
     Dlet l Pany (App Opapp [Var (Short «f»); Lit (IntLit 1)]);
     Dlet l Pany (Raise (Con (SOME (Short «Bind»)) []));
     Dlet l (Plit (IntLit 3)) (Lit (IntLit 3))] -/
theorem test_impure (l : locs) :
    compile_decs
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)]),
         Dlet l Pany (App (Arith (ast.Div RoundDown) IntT) [Lit (IntLit 1), Var (Short (mlit "n"))]),
         Dlet l Pany (App (FromTo IntT CharT) [Lit (IntLit 300)]),
         Dlet l Pany (App Asub [Var (Short (mlit "arr")), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Var (Short (mlit "n")), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Lit (IntLit (-1)), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Tannot (Lit (IntLit (-1)))
                                         (Atapp [] (Short (mlit "int"))), Lit (IntLit 0)]),
         Dlet l Pany (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)]),
         Dlet l Pany (Raise (Con (some (Short (mlit "Bind"))) [])),
         Dlet l (Plit (IntLit 3)) (Lit (IntLit 3))] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)]),
         Dlet l Pany (App (Arith (ast.Div RoundDown) IntT) [Lit (IntLit 1), Var (Short (mlit "n"))]),
         Dlet l Pany (App (FromTo IntT CharT) [Lit (IntLit 300)]),
         Dlet l Pany (App Asub [Var (Short (mlit "arr")), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Var (Short (mlit "n")), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Lit (IntLit (-1)), Lit (IntLit 0)]),
         Dlet l Pany (App Aalloc [Tannot (Lit (IntLit (-1)))
                                         (Atapp [] (Short (mlit "int"))), Lit (IntLit 0)]),
         Dlet l Pany (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)]),
         Dlet l Pany (Raise (Con (some (Short (mlit "Bind"))) [])),
         Dlet l (Plit (IntLit 3)) (Lit (IntLit 3))] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dtabbrev l [] «t» (Atapp [] (Short «int»));
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] -/
theorem test_dtabbrev (l : locs) :
    compile_decs
        [Dtabbrev l [] (mlit "t") (Atapp [] (Short (mlit "int"))),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pcon NONE [Pvar «a»; Pvar «b»])
       (App Opassign [Var (Short «out»); Lit (IntLit 0)]);
     Dlet l (Pas (Pvar «d») «e»)
       (App Opassign [Var (Short «out»); Lit (IntLit 1)]);
     Dlet l (Pvar «c») (App Opassign [Var (Short «out»); Var (Short «b»)])] =
    [Dlet l (Pcon NONE [Pany; Pvar «b»])
       (App Opassign [Var (Short «out»); Lit (IntLit 0)]);
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)]);
     Dlet l Pany (App Opassign [Var (Short «out»); Var (Short «b»)])] -/
theorem test_prune (l : locs) :
    compile_decs
        [Dlet l (Pcon none [Pvar (mlit "a"), Pvar (mlit "b")])
           (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)]),
         Dlet l (Pas (Pvar (mlit "d")) (mlit "e"))
           (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)]),
         Dlet l (Pvar (mlit "c")) (App Opassign [Var (Short (mlit "out")), Var (Short (mlit "b"))])] =
        [Dlet l (Pcon none [Pany, Pvar (mlit "b")])
           (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)]),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)]),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Var (Short (mlit "b"))])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dmod «M» [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)))];
     Dlocal [Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))] [];
     Dlocal [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] [];
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] =
    [Dmod «M» [];
     Dlocal [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] [];
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 0)])] -/
theorem test_empty_mod (l : locs) :
    compile_decs
        [Dmod (mlit "M") [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x"))))],
         Dlocal [Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))] [],
         Dlocal [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] [],
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] =
        [Dmod (mlit "M") [],
         Dlocal [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] [],
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 0)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlocal [Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)));
             Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])]
            [Dlet l (Pvar «h») (Fun «x» (Var (Short «x»)))];
     Dlocal [Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))]
            [Dlet l Pany (App Opapp [Var (Short «h»); Lit (IntLit 2)])]] =
    [Dlocal [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])]
            [Dlet l (Pvar «h») (Fun «x» (Var (Short «x»)))];
     Dlet l Pany (App Opapp [Var (Short «h»); Lit (IntLit 2)])] -/
theorem test_empty_local (l : locs) :
    compile_decs
        [Dlocal [Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x")))),
                 Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])]
                [Dlet l (Pvar (mlit "h")) (Fun (mlit "x") (Var (Short (mlit "x"))))],
         Dlocal [Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))]
                [Dlet l Pany (App Opapp [Var (Short (mlit "h")), Lit (IntLit 2)])]] =
        [Dlocal [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])]
                [Dlet l (Pvar (mlit "h")) (Fun (mlit "x") (Var (Short (mlit "x"))))],
         Dlet l Pany (App Opapp [Var (Short (mlit "h")), Lit (IntLit 2)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «x») (Mat (Var (Short «y»)) [(Pany, Lit (IntLit 2))]);
     Dlet l Pany (Mat (Var (Short «y»)) [(Plit (IntLit 1), Lit (IntLit 2))])] =
    [Dlet l Pany (Mat (Var (Short «y»)) [(Plit (IntLit 1), Lit (IntLit 2))])] -/
theorem test_pure_mat (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "x")) (Mat (Var (Short (mlit "y"))) [(Pany, Lit (IntLit 2))]),
         Dlet l Pany (Mat (Var (Short (mlit "y"))) [(Plit (IntLit 1), Lit (IntLit 2))])] =
        [Dlet l Pany (Mat (Var (Short (mlit "y"))) [(Plit (IntLit 1), Lit (IntLit 2))])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Dletrec l [(«g»,«y»,App Opapp [Var (Short «f»); Var (Short «g»)])];
     Dlet l Pany (Fun «z» (App Opapp [Var (Short «g»); Var (Short «z»)]))] = [] -/
theorem test_chain (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dletrec l [((mlit "g"),(mlit "y"),App Opapp [Var (Short (mlit "f")), Var (Short (mlit "g"))])],
         Dlet l Pany (Fun (mlit "z") (App Opapp [Var (Short (mlit "g")), Var (Short (mlit "z"))]))] = [] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dletrec l [(«f»,«x»,Var (Short «g»)); («g»,«y»,Var (Short «f»))];
     Dlet l Pany (App Opapp [Var (Short «g»); Lit (IntLit 1)])] =
    [Dletrec l [(«f»,«x»,Var (Short «g»)); («g»,«y»,Var (Short «f»))];
     Dlet l Pany (App Opapp [Var (Short «g»); Lit (IntLit 1)])] -/
theorem test_letrec_used (l : locs) :
    compile_decs
        [Dletrec l [((mlit "f"),(mlit "x"),Var (Short (mlit "g"))), ((mlit "g"),(mlit "y"),Var (Short (mlit "f")))],
         Dlet l Pany (App Opapp [Var (Short (mlit "g")), Lit (IntLit 1)])] =
        [Dletrec l [((mlit "f"),(mlit "x"),Var (Short (mlit "g"))), ((mlit "g"),(mlit "y"),Var (Short (mlit "f")))],
         Dlet l Pany (App Opapp [Var (Short (mlit "g")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dletrec l [(«foo»,«x»,Var (Short «bar»))];
     Dletrec l [(«foo»,«x»,Var (Short «bar»))];
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] =
    [Dletrec l [(«foo»,«x»,Var (Short «bar»))];
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] -/
theorem test_shadow_dletrec (l : locs) :
    compile_decs
        [Dletrec l [((mlit "foo"),(mlit "x"),Var (Short (mlit "bar")))],
         Dletrec l [((mlit "foo"),(mlit "x"),Var (Short (mlit "bar")))],
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] =
        [Dletrec l [((mlit "foo"),(mlit "x"),Var (Short (mlit "bar")))],
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «foo») (Fun «x» (Var (Short «x»)));
     Dlet l (Pvar «foo») (Fun «x» (App Opapp [Var (Short «foo»);
                                              Var (Short «x»)]));
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] =
    [Dlet l (Pvar «foo») (Fun «x» (Var (Short «x»)));
     Dlet l (Pvar «foo») (Fun «x» (App Opapp [Var (Short «foo»);
                                              Var (Short «x»)]));
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] -/
theorem test_shadow_dlet (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (App Opapp [Var (Short (mlit "foo")),
                                                  Var (Short (mlit "x"))])),
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] =
        [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (App Opapp [Var (Short (mlit "foo")),
                                                  Var (Short (mlit "x"))])),
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «foo») (Fun «x» (Var (Short «x»)));
     Dlocal [Dlet l (Pvar «foo») (Fun «x» (Lit (IntLit 1)))] [];
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] =
    [Dlet l (Pvar «foo») (Fun «x» (Var (Short «x»)));
     Dlocal [Dlet l (Pvar «foo») (Fun «x» (Lit (IntLit 1)))] [];
     Dlet l Pany (App Opapp [Var (Short «foo»); Lit (IntLit 1)])] -/
theorem test_local_no_shadow (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlocal [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Lit (IntLit 1)))] [],
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] =
        [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlocal [Dlet l (Pvar (mlit "foo")) (Fun (mlit "x") (Lit (IntLit 1)))] [],
         Dlet l Pany (App Opapp [Var (Short (mlit "foo")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Dlet l Pany
       (Let (SOME «f») (Fun «x» (Var (Short «x»)))
            (App Opapp [Var (Short «f»); Lit (IntLit 1)]))] =
    [Dlet l Pany
       (Let (SOME «f») (Fun «x» (Var (Short «x»)))
            (App Opapp [Var (Short «f»); Lit (IntLit 1)]))] -/
theorem test_shadow (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l Pany
           (Let (some (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x"))))
                (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)]))] =
        [Dlet l Pany
           (Let (some (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x"))))
                (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)]))] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «r») (App Opref [Lit (IntLit 0)]);
     Dlet l (Pvar «f») (Fun «x» (App Opassign [Var (Short «r»); Var (Short «x»)]));
     Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)));
     Dlet l Pany
       (Mat (Lit (IntLit 1))
          [(Pvar «g», App Opapp [Var (Short «f»); Var (Short «g»)])])] =
    [Dlet l (Pvar «r») (App Opref [Lit (IntLit 0)]);
     Dlet l (Pvar «f») (Fun «x» (App Opassign [Var (Short «r»); Var (Short «x»)]));
     Dlet l Pany
       (Mat (Lit (IntLit 1))
          [(Pvar «g», App Opapp [Var (Short «f»); Var (Short «g»)])])] -/
theorem test_effect (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "r")) (App Opref [Lit (IntLit 0)]),
         Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (App Opassign [Var (Short (mlit "r")), Var (Short (mlit "x"))])),
         Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l Pany
           (Mat (Lit (IntLit 1))
              [(Pvar (mlit "g"), App Opapp [Var (Short (mlit "f")), Var (Short (mlit "g"))])])] =
        [Dlet l (Pvar (mlit "r")) (App Opref [Lit (IntLit 0)]),
         Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (App Opassign [Var (Short (mlit "r")), Var (Short (mlit "x"))])),
         Dlet l Pany
           (Mat (Lit (IntLit 1))
              [(Pvar (mlit "g"), App Opapp [Var (Short (mlit "f")), Var (Short (mlit "g"))])])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dmod «M» [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
               Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))];
     Dlet l Pany
       (App Opapp [Var (Long «M» (Short «g»)); Lit (IntLit 1)])] =
    [Dmod «M» [Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))];
     Dlet l Pany
       (App Opapp [Var (Long «M» (Short «g»)); Lit (IntLit 1)])] -/
theorem test_module (l : locs) :
    compile_decs
        [Dmod (mlit "M") [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
                   Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))],
         Dlet l Pany
           (App Opapp [Var (Long (mlit "M") (Short (mlit "g"))), Lit (IntLit 1)])] =
        [Dmod (mlit "M") [Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))],
         Dlet l Pany
           (App Opapp [Var (Long (mlit "M") (Short (mlit "g"))), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l Pany (App Opapp [Var (Short «f»); Lit (IntLit 1)]);
     Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)))] =
    [Dlet l Pany (App Opapp [Var (Short «f»); Lit (IntLit 1)])] -/
theorem test_later_use_only (l : locs) :
    compile_decs
        [Dlet l Pany (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)]),
         Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x"))))] =
        [Dlet l Pany (App Opapp [Var (Short (mlit "f")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dmod «A» [Dmod «B» [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
                         Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))]];
     Dlet l Pany
       (App Opapp [Var (Long «A» (Long «B» (Short «g»))); Lit (IntLit 1)])] =
    [Dmod «A» [Dmod «B» [Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))]];
     Dlet l Pany
       (App Opapp [Var (Long «A» (Long «B» (Short «g»))); Lit (IntLit 1)])] -/
theorem test_nested_module (l : locs) :
    compile_decs
        [Dmod (mlit "A") [Dmod (mlit "B") [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
                             Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))]],
         Dlet l Pany
           (App Opapp [Var (Long (mlit "A") (Long (mlit "B") (Short (mlit "g")))), Lit (IntLit 1)])] =
        [Dmod (mlit "A") [Dmod (mlit "B") [Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))]],
         Dlet l Pany
           (App Opapp [Var (Long (mlit "A") (Long (mlit "B") (Short (mlit "g")))), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlocal [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
             Dlet l (Pvar «g») (Fun «x» (Var (Short «x»)))]
            [Dlet l (Pvar «h») (Fun «x» (App Opapp [Var (Short «f»);
                                                    Var (Short «x»)]))];
     Dlet l Pany (App Opapp [Var (Short «h»); Lit (IntLit 1)])] =
    [Dlocal [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)))]
            [Dlet l (Pvar «h») (Fun «x» (App Opapp [Var (Short «f»);
                                                    Var (Short «x»)]))];
     Dlet l Pany (App Opapp [Var (Short «h»); Lit (IntLit 1)])] -/
theorem test_local (l : locs) :
    compile_decs
        [Dlocal [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
                 Dlet l (Pvar (mlit "g")) (Fun (mlit "x") (Var (Short (mlit "x"))))]
                [Dlet l (Pvar (mlit "h")) (Fun (mlit "x") (App Opapp [Var (Short (mlit "f")),
                                                        Var (Short (mlit "x"))]))],
         Dlet l Pany (App Opapp [Var (Short (mlit "h")), Lit (IntLit 1)])] =
        [Dlocal [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x"))))]
                [Dlet l (Pvar (mlit "h")) (Fun (mlit "x") (App Opapp [Var (Short (mlit "f")),
                                                        Var (Short (mlit "x"))]))],
         Dlet l Pany (App Opapp [Var (Short (mlit "h")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Denv «e»;
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] -/
theorem test_denv_unused (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Denv (mlit "e"),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Denv «e»;
     Dlet l (Pvar «f») (Fun «x» (Var (Short «e»)));
     Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] =
    [Dlet l Pany (App Opassign [Var (Short «out»); Lit (IntLit 1)])] -/
theorem test_denv_used_by_dead (l : locs) :
    compile_decs
        [Denv (mlit "e"),
         Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "e")))),
         Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] =
        [Dlet l Pany (App Opassign [Var (Short (mlit "out")), Lit (IntLit 1)])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Denv «e»;
     Dlet l Pany (App Opapp [Var (Short «g»); Var (Short «e»)])] =
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Denv «e»;
     Dlet l Pany (App Opapp [Var (Short «g»); Var (Short «e»)])] -/
theorem test_denv_used (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Denv (mlit "e"),
         Dlet l Pany (App Opapp [Var (Short (mlit "g")), Var (Short (mlit "e"))])] =
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Denv (mlit "e"),
         Dlet l Pany (App Opapp [Var (Short (mlit "g")), Var (Short (mlit "e"))])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Dlet l Pany (App Eval [Var (Short «x»)])] =
    [Dlet l Pany (App Eval [Var (Short «x»)])] -/
theorem test_eval (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Dlet l Pany (App Eval [Var (Short (mlit "x"))])] =
        [Dlet l Pany (App Eval [Var (Short (mlit "x"))])] := by
  simp +decide [mlit]

/- HOL4: compile_decs
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Denv «e»;
     Dlet l Pany (App Eval [Var (Short «e»)])] =
    [Dlet l (Pvar «f») (Fun «x» (Var (Short «x»)));
     Denv «e»;
     Dlet l Pany (App Eval [Var (Short «e»)])] -/
theorem test_eval_denv (l : locs) :
    compile_decs
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Denv (mlit "e"),
         Dlet l Pany (App Eval [Var (Short (mlit "e"))])] =
        [Dlet l (Pvar (mlit "f")) (Fun (mlit "x") (Var (Short (mlit "x")))),
         Denv (mlit "e"),
         Dlet l Pany (App Eval [Var (Short (mlit "e"))])] := by
  simp +decide [mlit]

end source_dce_test
