import CakeML.Aux.M7PartB.Prefix
import CakeML.Aux.M6PartD.Calls
noncomputable section
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog Aux.Programs
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

open ml_translator hiding Eq And
open std_prelude

variable {e : sem_env v} {s : state φ}

def charCode : List char → exp
  | [] => Con (some (Short (mlit "[]"))) []
  | c::cs => Con (some (Short (mlit "::")))
      [Con (some (Short (mlit "Some"))) [Lit (Char c)], charCode cs]

theorem charEval (s : state φ) (cs : List char)
    (hn : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ho : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1)) :
    no_ptr_eq (charCode cs) ∧ evaluate s e [charCode cs] =
      (s,Rval [LIST_v (OPTION_v CHAR_v) (cs.map some)]) := by
  induction cs with
  | nil => simp [charCode,no_ptr_eq,EVERY,evaluate,do_con_check,hn,LENGTH,REVERSE,build_conv,LIST_v]
  | cons c cs ih =>
    constructor
    · simp [charCode,no_ptr_eq,EVERY,ih.1]
    · rw [charCode]
      simp [evaluate_def.2.1,evaluate_def.2.2.1,evaluate_def.2.2.2.2.2.1,do_con_check,hc,ho,LENGTH,REVERSE,build_conv,ih.2,HD,LIST_v,OPTION_v,CHAR_v]

theorem toListVal {α : Type} (a : α → v) (l : List α) :
    v_to_list (LIST_v a l) = some (l.map a) := by
  induction l <;> simp_all [v_to_list,LIST_v,list_type_num]

theorem initApp {o : op} {xs : List exp} {vs : List v} {rs : store v} {z : v}
    (hx : evaluate s e xs.reverse = (s,Rval vs))
    (reg : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq)
    (ho : do_app (s.refs,s.ffi) o vs.reverse = some ((rs,s.ffi),Rval z)) :
    evaluate s e [App o xs] = ({s with refs := rs},Rval [z]) := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp [REVERSE,hx,reg,ho,list_result]

theorem zeroTest (s : state φ) (e : sem_env v) :
    evaluate s e [App (Test (Compare Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]] =
      (s,Rval [BOOL_v False]) := by
  refine initApp (rs := s.refs) (vs := [Litv (IntLit 0), Litv (IntLit 0)])
    (by simp [evaluate_def.2.1,evaluate_def.2.2.1,HD]) (by simp) ?_
  delta do_app
  simp [do_test,dest_Litv,int_cmp]
  rfl

theorem ppInit
    (hn : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hl : nsLookup e.c (Short (mlit "List")) = some (1,TypeStamp (mlit "List") 5 0))
    (hp : nsLookup e.c (Long (mlit "PrettyPrinter") (Short (mlit "Pp_data"))) =
      some (2,TypeStamp (mlit "Pp_data") 6 0)) :
    Decls e s [dec_322] (write (mlit "pp_fun") PrettyPrinterProg.pp_fun_v empty_env) s := by
  unfold dec_322
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],PrettyPrinterProg.pp_fun_v,⟨rfl,0,0,?_⟩,rfl⟩
  simp [evaluate_def.1,evaluate_def.2.1,evaluate_def.2.2.1,evaluate_def.2.2.2.2.2.1,zeroTest,do_con_check,hn,hc,hl,hp,build_conv,REVERSE,LENGTH,HD]
  rfl

theorem charRange {α : Type} (f : Nat → α) (n : Nat) :
    GENLIST f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [GENLIST,List.range_succ,ih]
    generalize List.map f (List.range n) = l
    induction l <;> simp_all [SNOC]

theorem vectorInit
    (hn : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ho : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1)) :
    Decls e s [dec_371] CharProg.CharProg_env_13 s := by
  let cs := (List.range 256).map CHR
  have eq : dec_371 = Dlet NoLocs (Pvar (mlit "some_chars_vector"))
      (App VfromList [charCode cs]) := by rfl
  rw [eq]
  have h := charEval {s with clock := 0} cs hn hc ho
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY,h.1], CharProg.some_chars_vector_v,⟨rfl,0,0,?_⟩,rfl⟩
  refine initApp (rs := s.refs) (vs := [LIST_v (OPTION_v CHAR_v) (cs.map some)])
    h.2 (by simp) ?_
  delta do_app
  simp [toListVal,CharProg.some_chars_vector_v,CharProg.some_chars_vector,VECTOR_v,charRange,cs,Function.comp_def]

theorem tipInit (h : nsLookup e.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 9 0)) :
    Decls e s [dec_521] (write (mlit "empty") MapProg.empty_v empty_env) s := by
  unfold dec_521
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],MapProg.empty_v,⟨rfl,0,0,?_⟩,rfl⟩
  simp [evaluate,do_con_check,h,LENGTH,REVERSE,build_conv,MapProg.empty_v]

theorem bufferInit (n : Nat) (name : mlstring) :
    Decls e s [Dlet NoLocs (Pvar name) (App Aw8alloc [Lit (IntLit n),Lit (Word8 (n2w 0))])]
      (write name (Loc True s.refs.length) empty_env)
      {s with refs := s.refs ++ [W8array (List.replicate n (n2w 0))]} := by
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],_,⟨rfl,0,0,?_⟩,rfl⟩
  refine initApp (s := {s with clock := 0}) (rs := s.refs ++ [W8array (List.replicate n (n2w 0))])
    (vs := [Litv (Word8 (n2w 0)),Litv (IntLit n)])
    (by simp [evaluate_def.2.1,evaluate_def.2.2.1,HD]) (by simp) ?_
  delta do_app
  simp [Int.not_lt.mpr (Int.natCast_nonneg n),Aux.M5PartD.absNum (Int.natCast_nonneg n),
    Aux.M3PartC.num_nat,store_alloc,LENGTH]
  induction n <;> simp_all [REPLICATE,List.replicate_succ]

theorem stream0 (h : nsLookup e.c (Short (mlit "Outstream")) =
    some (1,TypeStamp (mlit "Outstream") 14 0)) :
    Decls e s [dec_687] (write (mlit "stdOut") TextIOProg.stdout_v empty_env) s := by
  unfold dec_687
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],TextIOProg.stdout_v,⟨rfl,0,0,?_⟩,rfl⟩
  simp [evaluate,do_con_check,h,LENGTH,REVERSE,build_conv]
  simp [TextIOProg.stdout_v, TextIOProg.stdOut, TextIOProg.OUTSTREAM_v,
    STRING_v,Marshalling.n2w8,MAP,w2n,n2w,Aux.dimindex_8]
  rfl

theorem stream1 (h : nsLookup e.c (Short (mlit "Outstream")) =
    some (1,TypeStamp (mlit "Outstream") 14 0)) :
    Decls e s [dec_688] (write (mlit "stdErr") TextIOProg.stderr_v empty_env) s := by
  unfold dec_688
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],TextIOProg.stderr_v,⟨rfl,0,0,?_⟩,rfl⟩
  simp [evaluate,do_con_check,h,LENGTH,REVERSE,build_conv]
  simp [TextIOProg.stderr_v, TextIOProg.stdErr, TextIOProg.OUTSTREAM_v,
    STRING_v,Marshalling.n2w8,MAP,w2n,n2w,Aux.dimindex_8]
  rfl

theorem stream2 (h : nsLookup e.c (Short (mlit "Instream")) =
    some (1,TypeStamp (mlit "Instream") 13 0)) :
    Decls e s [dec_689] (write (mlit "raw_stdIn") TextIOProg.raw_stdin_v empty_env) s := by
  unfold dec_689
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],TextIOProg.raw_stdin_v,⟨rfl,0,0,?_⟩,rfl⟩
  simp [evaluate,do_con_check,h,LENGTH,REVERSE,build_conv]
  simp [TextIOProg.raw_stdin_v, TextIOProg.raw_stdIn, TextIOProg.INSTREAM_v,
    STRING_v,Marshalling.n2w8,MAP,w2n,n2w,Aux.dimindex_8]
  rfl

end Aux.M7PartB
