import CakeML.Translator.EvaluateDec
import CakeML.Prelude.Translator
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Semantics.Proofs.PrimSemEnv

noncomputable section
open Classical

namespace Aux.M5PartC
open HOL ast «namespace» semanticPrimitives evaluate semanticPrimitivesProps

theorem ref_step {φ : Type} (s : state φ) (x : v) :
    do_app (s.refs,s.ffi) Opref [x] = some ((s.refs ++ [Refv x],s.ffi),Rval (Loc True (LENGTH s.refs))) := by
  apply (do_app_cases ..).mpr
  iterate 8 right
  left
  exact ⟨x,_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem evalRef {φ : Type} (s : state φ) (e : sem_env v) (a : «namespace».id modN varN)
    (x : v) (h : nsLookup e.v a = some x) :
    evaluate s e [App Opref [Var a]] =
      ({s with refs := s.refs ++ [Refv x]}, Rval [Loc True (LENGTH s.refs)]) := by
  have he : evaluate s e [Var a] = (s,Rval [x]) := by simp [evaluate,Var,h]
  have app := full_evaluate_def.2.2.2.2.2.2.2.2.1 s Opref [Var a] e
  simp [REVERSE,he,ref_step,list_result] at app
  exact app

end Aux.M5PartC

namespace ml_prog
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps evaluate_dec


variable {α β γ δ φ : Type}

/- HOL4: Definition write_def[nocompute]:
  write name v (env:v sem_env) = env with v := nsBind name v env.v -/
def write (n : mlstring) (x : v) (e : sem_env v) := {e with v := nsBind n x e.v}
/- HOL4: Definition write_cons_def[nocompute]:
  write_cons n d (env:v sem_env) =
    (env with c := nsAppend (nsSing n d) env.c) -/
def write_cons (n : mlstring) (x : Nat × stamp) (e : sem_env v) :=
  {e with c := nsAppend (nsSing n x) e.c}
/- HOL4: Definition empty_env_def[nocompute]:
  (empty_env:v sem_env) = <| v := nsEmpty ; c:= nsEmpty|> -/
def empty_env : sem_env v := {v := nsEmpty, c := nsEmpty}
/- HOL4: Definition write_mod_def[nocompute]:
  write_mod mn (env:v sem_env) env2 =
    env2 with <|
      c := nsAppend (nsLift mn env.c) env2.c
      ; v := nsAppend (nsLift mn env.v) env2.v |> -/
def write_mod (n : mlstring) (a b : sem_env v) : sem_env v :=
  {c := nsAppend (nsLift n a.c) b.c, v := nsAppend (nsLift n a.v) b.v}
/- HOL4: Definition merge_env_def[nocompute]:
  merge_env (env2:v sem_env) env1 =
    <| v := nsAppend env2.v env1.v
     ; c := nsAppend env2.c env1.c|> -/
def merge_env (a b : sem_env v) : sem_env v :=
  {v := nsAppend a.v b.v, c := nsAppend a.c b.c}
/- HOL4: Definition nsLookup_Short_def[nocompute]:
  nsLookup_Short ns nm = nsLookup ns (Short nm) -/
def nsLookup_Short (ns : «namespace» α β γ) (n : β) := nsLookup ns (Short n)
/- HOL4: Definition nsLookup_Mod1_def[nocompute]:
  nsLookup_Mod1 ns = (case ns of Bind _ ms => ALOOKUP ms) -/
def nsLookup_Mod1 (ns : «namespace» α β γ) :=
  match ns with | .Bind _ ms => ALOOKUP ms
/- HOL4: Definition write_rec_def:
  write_rec funs env1 env =
    FOLDR (\f env. write (FST f) (Recclosure env1 funs (FST f)) env) env funs -/
def write_rec (fs : List (varN × varN × exp)) (a b : sem_env v) :=
  fs.foldr (fun f e => write f.1 (Recclosure a fs f.1) e) b
/- HOL4: Definition write_conses_def:
  write_conses [] env = env /\
  write_conses ((n,y)::xs) env =
    write_cons n y (write_conses xs env) -/
def write_conses (xs : List (conN × Nat × stamp)) (e : sem_env v) :=
  xs.foldr (fun p => write_cons p.1 p.2) e
/- HOL4: Definition write_tdefs_def:
  write_tdefs n [] env = env /\
  write_tdefs n ((x,_,condefs)::tds) env =
    write_tdefs (n+1) tds (write_conses (REVERSE (build_constrs n condefs)) env) -/
def write_tdefs (n : Nat) : List (α × β × List (conN × List γ)) → sem_env v → sem_env v
  | [], e => e
  | (_,_,cs) :: ds, e => write_tdefs (n+1) ds (write_conses (build_constrs n cs).reverse e)

/- HOL4: Definition Decls_def:
  Decls env s1 ds env2 s2 <=>
    s1.clock = s2.clock /\
    EVERY no_ptr_eq_dec ds /\
    ?ck1 ck2. evaluate_dec_list (s1 with clock := ck1) env ds =
                                (s2 with clock := ck2, Rval env2) -/
def Decls (e : sem_env v) (s : state φ) (ds : List dec) (e' : sem_env v) (s' : state φ) :=
  s.clock = s'.clock ∧ EVERY no_ptr_eq_dec ds ∧
  ∃ k j, evaluate_dec_list {s with clock := k} e ds = ({s' with clock := j}, Rval e')
/- HOL4: Definition Prog_def:
  Prog env s1 ds env2 s2 <=>
    s1.clock = s2.clock /\
    EVERY no_ptr_eq_dec ds /\
    ?ck1 ck2. evaluate_decs (s1 with clock := ck1) env ds =
                            (s2 with clock := ck2, Rval env2) -/
def Prog (e : sem_env v) (s : state φ) (ds : List dec) (e' : sem_env v) (s' : state φ) :=
  s.clock = s'.clock ∧ EVERY no_ptr_eq_dec ds ∧
  ∃ k j, evaluate_decs {s with clock := k} e ds = ({s' with clock := j}, Rval e')
/- HOL4: Definition eval_rel_def:
  eval_rel s1 env e s2 x <=>
    s1.clock = s2.clock /\
    ?ck1 ck2.
       evaluate (s1 with clock := ck1) env [e] =
                (s2 with clock := ck2,Rval [x]) -/
def eval_rel (s : state φ) (e : sem_env v) (a : exp)
    (s' : state φ) (x : v) :=
  s.clock = s'.clock ∧ ∃ k j, evaluate {s with clock := k} e [a] =
    ({s' with clock := j}, Rval [x])
/- HOL4: Definition eval_list_rel_def:
  eval_list_rel s1 env e s2 x <=>
    s1.clock = s2.clock /\
    ?ck1 ck2.
       evaluate (s1 with clock := ck1) env e =
                (s2 with clock := ck2,Rval x) -/
def eval_list_rel (s : state φ) (e : sem_env v) (a : List exp)
    (s' : state φ) (x : List v) :=
  s.clock = s'.clock ∧ ∃ k j, evaluate {s with clock := k} e a =
    ({s' with clock := j}, Rval x)
/- HOL4: Definition eval_match_rel_def:
  eval_match_rel s1 env v pats err_v s2 x <=>
    s1.clock = s2.clock /\
    ?ck1 ck2.
       evaluate_match
                (s1 with clock := ck1) env v pats err_v =
                (s2 with clock := ck2,Rval [x]) -/
def eval_match_rel (s : state φ) (e : sem_env v) (a : v) (ps : List (pat × exp)) (err : v)
    (s' : state φ) (x : v) :=
  s.clock = s'.clock ∧ ∃ k j, evaluate_match {s with clock := k} e a ps err =
    ({s' with clock := j}, Rval [x])

/- HOL4: Definition ML_code_env_def:
  (ML_code_env env [] = env) ∧
  (ML_code_env env ((comm, st, decls, res_env) :: bls)
        = merge_env res_env (ML_code_env env bls)) -/
def ML_code_env (e : sem_env v) : List (α × β × γ × sem_env v) → sem_env v
  | [] => e
  | (_,_,_,r) :: bs => merge_env r (ML_code_env e bs)
/- HOL4: Definition ML_code_def:
  (ML_code env [] res_st <=> T) ∧
  (ML_code env (((comment : mlstring # mlstring), st, decls, res_env) :: bls) res_st <=>
     ML_code env bls st ∧
     Decls (ML_code_env env bls) st decls res_env res_st) -/
def ML_code (e : sem_env v) : List ((mlstring × mlstring) × state φ × List dec × sem_env v) → state φ → Prop
  | [], _ => True
  | (_,s,ds,r) :: bs, t => ML_code e bs s ∧ Decls (ML_code_env e bs) s ds r t
/- HOL4: init_env =
  <|v := Bind [] [];
    c :=
      Bind
        [(«::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0); («True»,0,TypeStamp «True» 0 1);
         («False»,0,TypeStamp «False» 0 0); («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2); («Chr»,0,ExnStamp 1);
         («Bind»,0,ExnStamp 0)] []|> -/
def init_env : sem_env v :=
  { v := nsEmpty
    c := Bind [
      (mlit "::",2,TypeStamp (mlit "::") 1 1), (mlit "[]",0,TypeStamp (mlit "[]") 1 0),
      (mlit "True",0,TypeStamp (mlit "True") 0 1), (mlit "False",0,TypeStamp (mlit "False") 0 0),
      (mlit "Subscript",0,ExnStamp 3), (mlit "Div",0,ExnStamp 2),
      (mlit "Chr",0,ExnStamp 1), (mlit "Bind",0,ExnStamp 0)] [] }
/- HOL4: ∀ffi.
    init_state ffi =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := K (K F); eval_oracle := K (F,K (K (K 0)))|> -/
def init_state (f : ffi_state φ) : state φ :=
  { clock := 0, refs := [], ffi := f, next_type_stamp := 2, next_exn_stamp := 4,
    eval_state := none, ptr_eq_oracle := fun _ _ => False,
    eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: Definition declare_env_rel_def:
  declare_env_rel s2 env1 s3 envv ⇔
  ∃es.
    declare_env s2.eval_state env1 = SOME (envv, es) ∧
    s3 = s2 with eval_state := es -/
def declare_env_rel (s : state φ) (e : sem_env v) (t : state φ) (x : v) :=
  ∃ es, declare_env s.eval_state e = some (x,es) ∧ t = {s with eval_state := es}
/- HOL4: Definition lookup_var_def:
  lookup_var name (env:v sem_env) = nsLookup env.v (Short name) -/
def lookup_var (n : varN) (e : sem_env v) := nsLookup e.v (Short n)
/- HOL4: Definition lookup_cons_def:
  lookup_cons name (env:v sem_env) = nsLookup env.c name -/
def lookup_cons (n : «namespace».id modN conN) (e : sem_env v) := nsLookup e.c n
/- HOL4: Definition mod_defined_def[nocompute]:
  mod_defined env n =
    ∃p1 p2 e3.
      p1 ≠ [] ∧ id_to_mods n = p1 ++ p2 ∧
      nsLookupMod env p1 = SOME e3 -/
def mod_defined (e : «namespace» α β γ) (n : «namespace».id α δ) :=
  ∃ a b e', a ≠ [] ∧ id_to_mods n = a ++ b ∧ nsLookupMod e a = some e'
/- HOL4: Definition prog_syntax_ok_def:
  prog_syntax_ok prog = IS_SOME (check_cons_dec_list init_env.c prog) -/
def prog_syntax_ok (prog : List dec) := IS_SOME (check_cons_dec_list init_env.c prog)

/- HOL4: nsLookup ns (Short nm) = nsLookup_Short ns nm /\
    nsLookup ns (Long mnm id) = (case nsLookup_Mod1 ns mnm of
      NONE => NONE | SOME ns2 => nsLookup ns2 id) -/
theorem nsLookup_eq :
    ∀ (ns : «namespace» α β γ) nm mnm id,
      nsLookup ns (Short nm) = nsLookup_Short ns nm ∧
      nsLookup ns (Long mnm id) = match nsLookup_Mod1 ns mnm with | none => none | some ns2 => nsLookup ns2 id := by
  rintro ⟨_,_⟩ n m i
  exact ⟨rfl,rfl⟩

/- HOL4: option_choice_f f g x = OPTION_CHOICE (f x) (g x) -/
theorem option_choice_f_apply :
    ∀ (f g : α → Option β) x,
      option_choice_f f g x = OPTION_CHOICE (f x) (g x) := by
  intros; rfl

/- HOL4: nsLookup_Short (Bind ss ms) = ALOOKUP ss -/
theorem nsLookup_Short_Bind :
    ∀ (ss : List (β × γ)) (ms : List (α × «namespace» α β γ)),
      nsLookup_Short (Bind ss ms) = ALOOKUP ss := by
  intros; rfl

/- HOL4: nsLookup_Short (nsAppend ns1 ns2)
    = option_choice_f (nsLookup_Short ns1) (nsLookup_Short ns2) -/
theorem nsLookup_Short_nsAppend :
    ∀ (ns1 ns2 : «namespace» α β γ),
      nsLookup_Short (nsAppend ns1 ns2) = option_choice_f (nsLookup_Short ns1) (nsLookup_Short ns2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  funext n
  simp only [nsAppend, nsLookup_Short_Bind, option_choice_f, namespaceProps.Aux.ALOOKUP_append]
  cases ALOOKUP a n <;> rfl

/- HOL4: nsLookup_Mod1 (Bind ss ms) nm = ALOOKUP ms nm -/
theorem nsLookup_Mod1_Bind :
    ∀ (ss : List (β × γ)) (ms : List (α × «namespace» α β γ)) nm,
      nsLookup_Mod1 (Bind ss ms) nm = ALOOKUP ms nm := by
  intros; rfl

/- HOL4: nsLookup_Mod1 (nsAppend ns1 ns2)
    = option_choice_f (nsLookup_Mod1 ns1) (nsLookup_Mod1 ns2) -/
theorem nsLookup_Mod1_nsAppend :
    ∀ (ns1 ns2 : «namespace» α β γ),
      nsLookup_Mod1 (nsAppend ns1 ns2) = option_choice_f (nsLookup_Mod1 ns1) (nsLookup_Mod1 ns2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  funext n
  simp only [nsAppend, nsLookup_Mod1_Bind, option_choice_f, namespaceProps.Aux.ALOOKUP_append]
  cases ALOOKUP b n <;> rfl

/- HOL4: nsLookup_Short (nsLift mnm ns) = ALOOKUP [] -/
theorem nsLookup_Short_nsLift :
    ∀ mnm (ns : «namespace» α β γ),
      nsLookup_Short (nsLift mnm ns) = ALOOKUP [] := by
  intros; rfl

/- HOL4: nsLookup_Mod1 (nsLift mnm ns) = ALOOKUP [(mnm, ns)] -/
theorem nsLookup_Mod1_nsLift :
    ∀ mnm (ns : «namespace» α β γ),
      nsLookup_Mod1 (nsLift mnm ns) = ALOOKUP [(mnm,ns)] := by
  intros; rfl

/- HOL4: nsLookup_Short (nsBind n v ns)
        = option_choice_f (ALOOKUP [(n, v)]) (nsLookup_Short ns) /\
  nsLookup_Mod1 (nsBind n v ns) = nsLookup_Mod1 ns -/
theorem nsLookup_pf_nsBind :
    ∀ n v (ns : «namespace» α β γ),
      nsLookup_Short (nsBind n v ns) = option_choice_f (ALOOKUP [(n,v)]) (nsLookup_Short ns) ∧
      nsLookup_Mod1 (nsBind n v ns) = nsLookup_Mod1 ns := by
  intro n x e
  rw [← namespaceProps.nsAppend_nsSing, nsLookup_Short_nsAppend]
  cases e
  exact ⟨rfl,rfl⟩

/- HOL4: nsLookup_Short ((write n v env).c) = nsLookup_Short env.c /\
    nsLookup_Mod1 ((write n v env).c) = nsLookup_Mod1 env.c /\
    nsLookup_Mod1 ((write n v env).v) = nsLookup_Mod1 env.v /\
    nsLookup_Short ((write n v env).v) = option_choice_f (ALOOKUP [(n, v)])
        (nsLookup_Short env.v) -/
theorem nsLookup_write_eqs :
    ∀ n v env,
      nsLookup_Short (write n v env).c = nsLookup_Short env.c ∧ nsLookup_Mod1 (write n v env).c = nsLookup_Mod1 env.c ∧
      nsLookup_Mod1 (write n v env).v = nsLookup_Mod1 env.v ∧
      nsLookup_Short (write n v env).v = option_choice_f (ALOOKUP [(n,v)]) (nsLookup_Short env.v) := by
  intro n x e
  exact ⟨rfl,rfl,(nsLookup_pf_nsBind n x e.v).2,(nsLookup_pf_nsBind n x e.v).1⟩

/- HOL4: nsLookup_Short ((write_cons n v env).v) = nsLookup_Short env.v /\
    nsLookup_Mod1 ((write_cons n v env).v) = nsLookup_Mod1 env.v /\
    nsLookup_Mod1 ((write_cons n v env).c) = nsLookup_Mod1 env.c /\
    nsLookup_Short ((write_cons n v env).c) = option_choice_f (ALOOKUP [(n, v)])
        (nsLookup_Short env.c) -/
theorem nsLookup_write_cons_eqs :
    ∀ n v env,
      nsLookup_Short (write_cons n v env).v = nsLookup_Short env.v ∧
      nsLookup_Mod1 (write_cons n v env).v = nsLookup_Mod1 env.v ∧
      nsLookup_Mod1 (write_cons n v env).c = nsLookup_Mod1 env.c ∧
      nsLookup_Short (write_cons n v env).c = option_choice_f (ALOOKUP [(n,v)]) (nsLookup_Short env.c) := by
  intro n x e
  simp only [write_cons, namespaceProps.nsAppend_nsSing]
  exact ⟨trivial,trivial,(nsLookup_pf_nsBind n x e.c).2,(nsLookup_pf_nsBind n x e.c).1⟩

/- HOL4: nsLookup_Short ((merge_env env env2).v)
        = option_choice_f (nsLookup_Short env.v) (nsLookup_Short env2.v) /\
    nsLookup_Mod1 ((merge_env env env2).v)
        = option_choice_f (nsLookup_Mod1 env.v) (nsLookup_Mod1 env2.v) /\
    nsLookup_Short ((merge_env env env2).c)
        = option_choice_f (nsLookup_Short env.c) (nsLookup_Short env2.c) /\
    nsLookup_Mod1 ((merge_env env env2).c)
        = option_choice_f (nsLookup_Mod1 env.c) (nsLookup_Mod1 env2.c) -/
theorem nsLookup_merge_env_eqs :
    ∀ env env2,
      nsLookup_Short (merge_env env env2).v = option_choice_f (nsLookup_Short env.v) (nsLookup_Short env2.v) ∧
      nsLookup_Mod1 (merge_env env env2).v = option_choice_f (nsLookup_Mod1 env.v) (nsLookup_Mod1 env2.v) ∧
      nsLookup_Short (merge_env env env2).c = option_choice_f (nsLookup_Short env.c) (nsLookup_Short env2.c) ∧
      nsLookup_Mod1 (merge_env env env2).c = option_choice_f (nsLookup_Mod1 env.c) (nsLookup_Mod1 env2.c) := by
  simp [merge_env, nsLookup_Short_nsAppend, nsLookup_Mod1_nsAppend]

/- HOL4: nsLookup_Short ((write_mod mnm env env2).v) = nsLookup_Short env2.v /\
    nsLookup_Mod1 ((write_mod mnm env env2).v)
        = option_choice_f (ALOOKUP [(mnm, env.v)]) (nsLookup_Mod1 env2.v) /\
    nsLookup_Short ((write_mod mnm env env2).c) = nsLookup_Short env2.c /\
    nsLookup_Mod1 ((write_mod mnm env env2).c)
        = option_choice_f (ALOOKUP [(mnm, env.c)]) (nsLookup_Mod1 env2.c) -/
theorem nsLookup_write_mod_eqs :
    ∀ mnm env env2,
      nsLookup_Short (write_mod mnm env env2).v = nsLookup_Short env2.v ∧
      nsLookup_Mod1 (write_mod mnm env env2).v = option_choice_f (ALOOKUP [(mnm,env.v)]) (nsLookup_Mod1 env2.v) ∧
      nsLookup_Short (write_mod mnm env env2).c = nsLookup_Short env2.c ∧
      nsLookup_Mod1 (write_mod mnm env env2).c = option_choice_f (ALOOKUP [(mnm,env.c)]) (nsLookup_Mod1 env2.c) := by
  intro n e f
  unfold write_mod
  rw [nsLookup_Mod1_nsAppend,nsLookup_Mod1_nsAppend,nsLookup_Mod1_nsLift,nsLookup_Mod1_nsLift]
  cases f with
  | mk a b => cases a; cases b; exact ⟨rfl,rfl,rfl,rfl⟩

/- HOL4: nsLookup_Short empty_env.v = ALOOKUP [] /\
    nsLookup_Mod1 empty_env.v = ALOOKUP [] /\
    nsLookup_Short empty_env.c = ALOOKUP [] /\
    nsLookup_Mod1 empty_env.c = ALOOKUP [] -/
theorem nsLookup_empty_eqs :
    nsLookup_Short empty_env.v = ALOOKUP [] ∧ nsLookup_Mod1 empty_env.v = ALOOKUP [] ∧
      nsLookup_Short empty_env.c = ALOOKUP [] ∧ nsLookup_Mod1 empty_env.c = ALOOKUP [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/- HOL4: !env:v sem_env.
     (nsLookup_Short env.v = nsLookup_Short env.v) /\
     (nsLookup_Short env.c = nsLookup_Short env.c) /\
     (nsLookup_Mod1 env.v = nsLookup_Mod1 env.v) /\
     (nsLookup_Mod1 env.c = nsLookup_Mod1 env.c) -/
theorem nsLookup_eq_format :
    ∀ env : sem_env v,
        nsLookup_Short env.v = nsLookup_Short env.v ∧ nsLookup_Short env.c = nsLookup_Short env.c ∧
        nsLookup_Mod1 env.v = nsLookup_Mod1 env.v ∧ nsLookup_Mod1 env.c = nsLookup_Mod1 env.c := by
  simp

/- HOL4: write_rec funs env1 env =
    env with v := build_rec_env funs env1 env.v -/
theorem write_rec_thm :
    ∀ funs env1 env,
      write_rec funs env1 env = {env with v := build_rec_env funs env1 env.v} := by
  intro fs e b
  unfold write_rec build_rec_env FOLDR
  generalize fs = gs at *
  suffices ∀ xs : List (varN × varN × exp),
      xs.foldr (fun f r => write f.1 (Recclosure e gs f.1) r) b =
      {b with v := xs.foldr (fun (f, _, _) r => nsBind f (Recclosure e gs f) r) b.v} from this gs
  intro xs
  induction xs with
  | nil => rfl
  | cons a t ih => rcases a with ⟨a,b,c⟩; simp only [List.foldr_cons, ih]; rfl

/- HOL4: !xs env. (write_conses xs env).v = env.v -/
theorem write_conses_v :
    ∀ xs env, (write_conses xs env).v = env.v := by
  intro xs e
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/- HOL4: !tds env n.
      write_tdefs n tds env =
      merge_env <|v := nsEmpty; c := build_tdefs n tds|> env -/
theorem write_tdefs_lemma :
    ∀ tds env n, write_tdefs n tds env = merge_env {v := nsEmpty, c := build_tdefs n tds} env := by
  have wc (xs : List (conN × Nat × stamp)) (e : sem_env v) :
      write_conses xs e = {e with c := nsAppend (alist_to_ns xs) e.c} := by
    rw [namespaceProps.nsAppend_to_nsBindList]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change write_cons x.1 x.2 (write_conses xs e) = _
      rw [ih]
      simp [write_cons, namespaceProps.nsAppend_nsSing, nsBindList, FOLDR]
  intro ds
  induction ds with
  | nil =>
    intro e n
    simp [write_tdefs, build_tdefs, merge_env, show alist_to_ns ([] : List (conN × Nat × stamp)) = (nsEmpty : «namespace» modN conN _) from rfl,
      (namespaceProps.nsAppend_nsEmpty _).2]
  | cons d ds ih =>
    rcases d with ⟨a,b,c⟩
    intro e n
    simp [write_tdefs, ih, wc, merge_env, build_tdefs, REVERSE, namespaceProps.nsAppend_assoc,
      (namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: write_tdefs n tds empty_env =
    <|v := nsEmpty; c := build_tdefs n tds|> -/
theorem write_tdefs_thm :
    ∀ n tds,
      write_tdefs n tds empty_env = {v := nsEmpty, c := build_tdefs n tds} := by
  simp [write_tdefs_lemma,merge_env,empty_env,(namespaceProps.nsAppend_nsEmpty _).1]

/- HOL4: !xs env. merge_env (write_conses xs env1) env2 =
             write_conses xs (merge_env env1 env2) -/
theorem merge_env_write_conses :
    ∀ env1 env2 xs (_env : α), merge_env (write_conses xs env1) env2 = write_conses xs (merge_env env1 env2) := by
  intro e f xs _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change merge_env (write_cons x.1 x.2 (write_conses xs e)) f = write_cons _ _ (write_conses xs _)
    rw [← ih]
    simp [merge_env,write_cons,namespaceProps.nsAppend_assoc]

/- HOL4: !tds n env1 env2.
      merge_env (write_tdefs n tds env1) env2 =
      write_tdefs n tds (merge_env env1 env2) -/
theorem merge_env_write_tdefs :
    ∀ (tds : List (α × β × List (conN × List γ))) n env1 env2,
      merge_env (write_tdefs n tds env1) env2 = write_tdefs n tds (merge_env env1 env2) := by
  intro ds
  induction ds with
  | nil => intros; rfl
  | cons d ds ih =>
    rcases d with ⟨a,b,c⟩
    intro n e f
    rw [write_tdefs, write_tdefs, ih, merge_env_write_conses _ _ _ ()]

/- HOL4: (nsLookup (nsAppend e1 e2) (Short id) =
    case nsLookup e1 (Short id) of
      NONE =>
        nsLookup e2 (Short id)
    | SOME v => SOME v) -/
theorem nsLookup_nsAppend_Short :
    ∀ (e1 e2 : «namespace» α β γ) id,
      nsLookup (nsAppend e1 e2) (Short id) =
      match nsLookup e1 (Short id) with | none => nsLookup e2 (Short id) | some v => some v := by
  rintro ⟨a,b⟩ ⟨c,d⟩ n
  exact namespaceProps.Aux.ALOOKUP_append a c n

/- HOL4: (write n v env).c = env.c /\
    nsLookup (write n v env).v (Short q) =
      if n = q then SOME v else nsLookup env.v (Short q) -/
theorem write_simp :
    ∀ n v env q,
      (write n v env).c = env.c ∧ nsLookup (write n v env).v (Short q) = if n = q then some v else nsLookup env.v (Short q) := by
  simp [write, namespaceProps.Aux.nsLookup_nsBind_eq, eq_comm]

/- HOL4: (write_cons n v env).v = env.v /\
    nsLookup (write_cons n v env).c (Short q) =
      if n = q then SOME v else nsLookup env.c (Short q) -/
theorem write_cons_simp :
    ∀ n v env q,
      (write_cons n v env).v = env.v ∧
      nsLookup (write_cons n v env).c (Short q) = if n = q then some v else nsLookup env.c (Short q) := by
  simp [write_cons, namespaceProps.nsAppend_nsSing, namespaceProps.Aux.nsLookup_nsBind_eq, eq_comm]

/- HOL4: (nsLookup (write_mod mn env env2).v (Short q) =
    nsLookup env2.v (Short q)) ∧
   (nsLookup (write_mod mn env env2).c (Short c) =
    nsLookup env2.c (Short c)) ∧
   (nsLookup (write_mod mn env env2).v (Long mn' r) =
    if mn = mn' then nsLookup env.v r
    else nsLookup env2.v (Long mn' r)) ∧
   (nsLookup (write_mod mn env env2).c (Long mn' s) =
    if mn = mn' then nsLookup env.c s
    else nsLookup env2.c (Long mn' s)) -/
theorem write_mod_simp :
    ∀ mn env env2 q c mn' r s,
      nsLookup (write_mod mn env env2).v (Short q) = nsLookup env2.v (Short q) ∧
      nsLookup (write_mod mn env env2).c (Short c) = nsLookup env2.c (Short c) ∧
      nsLookup (write_mod mn env env2).v (Long mn' r) =
      (if mn = mn' then nsLookup env.v r else nsLookup env2.v (Long mn' r)) ∧
      nsLookup (write_mod mn env env2).c (Long mn' s) = if mn = mn' then nsLookup env.c s else nsLookup env2.c (Long mn' s) := by
  intro m e f n c m' r s
  have hv := namespaceProps.nsLookup_nsLift_append m e.v f.v m' r n
  have hc := namespaceProps.nsLookup_nsLift_append m e.c f.c m' s c
  exact ⟨hv.1,hc.1,hv.2,hc.2⟩

/- HOL4: nsLookup empty_env.v q = NONE /\
   nsLookup empty_env.c q = NONE -/
theorem empty_simp :
    ∀ q,
      nsLookup empty_env.v q = none ∧ nsLookup empty_env.c q = none := by
  intro q
  exact ⟨namespaceProps.nsLookup_nsEmpty _,namespaceProps.nsLookup_nsEmpty _⟩

/- HOL4: Decls env s1 ds env2 s2 ⇒ s1.ptr_eq_oracle = s2.ptr_eq_oracle -/
theorem Decls_preserves_oracle :
    ∀ env (s1 : state φ) ds env2 s2,
      Decls env s1 ds env2 s2 → s1.ptr_eq_oracle = s2.ptr_eq_oracle := by
  rintro e s ds f u ⟨hc,hp,k,m,h⟩
  exact (evaluate_dec_list_no_ptr_eq _ _ _ _ _ ⟨hp,h⟩).1.symm

/- HOL4: Decls env s1 ds env2 s2 ⇒
  Decls env (s1 with ptr_eq_oracle := oracle) ds env2
            (s2 with ptr_eq_oracle := oracle) -/
theorem Decls_with_oracle :
    ∀ env (s1 : state φ) ds env2 s2 oracle,
      Decls env s1 ds env2 s2 → Decls env {s1 with ptr_eq_oracle := oracle} ds env2 {s2 with ptr_eq_oracle := oracle} := by
  rintro e s ds f u o ⟨hc,hp,k,m,h⟩
  exact ⟨hc,hp,k,m,(evaluate_dec_list_no_ptr_eq _ _ _ _ _ ⟨hp,h⟩).2 o⟩

/- HOL4: Decls env s1 ds env2 s2 ⇒
  Decls env (s1 with <| ptr_eq_oracle := po; eval_oracle := eo |>) ds env2
            (s2 with <| ptr_eq_oracle := po; eval_oracle := eo |>) -/
theorem Decls_with_oracles :
    ∀ env (s1 : state φ) ds env2 s2 po eo,
      Decls env s1 ds env2 s2 →
      Decls env {s1 with ptr_eq_oracle := po, eval_oracle := eo} ds env2
        {s2 with ptr_eq_oracle := po, eval_oracle := eo} := by
  rintro e s ds f u po eo ⟨hc,hp,k,m,h⟩
  exact ⟨hc,hp,k,m,evaluate_dec_list_no_ptr_eq_oracles _ _ _ _ _ ⟨hp,h⟩ po eo⟩

/- HOL4: Prog env s1 ds env2 s2 ⇒ s1.ptr_eq_oracle = s2.ptr_eq_oracle -/
theorem Prog_preserves_oracle :
    ∀ env (s1 : state φ) ds env2 s2,
      Prog env s1 ds env2 s2 → s1.ptr_eq_oracle = s2.ptr_eq_oracle := by
  rintro e s ds f u ⟨hc,hp,k,m,h⟩
  exact (evaluate_decs_no_ptr_eq _ _ _ _ _ ⟨hp,h⟩).1.symm

/- HOL4: Prog env s1 ds env2 s2 ⇒
  Prog env (s1 with ptr_eq_oracle := oracle) ds env2
           (s2 with ptr_eq_oracle := oracle) -/
theorem Prog_with_oracle :
    ∀ env (s1 : state φ) ds env2 s2 oracle,
      Prog env s1 ds env2 s2 → Prog env {s1 with ptr_eq_oracle := oracle} ds env2 {s2 with ptr_eq_oracle := oracle} := by
  rintro e s ds f u o ⟨hc,hp,k,m,h⟩
  exact ⟨hc,hp,k,m,(evaluate_decs_no_ptr_eq _ _ _ _ _ ⟨hp,h⟩).2 o⟩

/- HOL4: !env s tds env2 s2 locs.
      Decls env s [Dtype locs tds] env2 s2 <=>
      EVERY check_dup_ctors tds /\
      s2 = s with <| next_type_stamp := (s.next_type_stamp + LENGTH tds) |> /\
      env2 = write_tdefs s.next_type_stamp tds empty_env -/
theorem Decls_Dtype :
    ∀ env (s : state φ) tds env2 s2 locs,
        Decls env s [Dtype locs tds] env2 s2 ↔
        EVERY check_dup_ctors tds ∧ s2 = {s with next_type_stamp := s.next_type_stamp + LENGTH tds} ∧
        env2 = write_tdefs s.next_type_stamp tds empty_env := by
  intro e s ds f u l
  rw [write_tdefs_thm]
  by_cases h : EVERY check_dup_ctors ds
  all_goals simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,h,write_tdefs_thm,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: !env s n l env2 s2 locs.
      Decls env s [Dexn locs n l] env2 s2 <=>
      s2 = s with <| next_exn_stamp := (s.next_exn_stamp + 1) |> /\
      env2 = write_cons n (LENGTH l, ExnStamp s.next_exn_stamp) empty_env -/
theorem Decls_Dexn :
    ∀ env (s : state φ) n l env2 s2 locs,
        Decls env s [Dexn locs n l] env2 s2 ↔
        s2 = {s with next_exn_stamp := s.next_exn_stamp + 1} ∧
        env2 = write_cons n (LENGTH l,ExnStamp s.next_exn_stamp) empty_env := by
  intro e s n ts f u l
  simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: !env s x y z env2 s2 locs.
      Decls env s [Dtabbrev locs x y z] env2 s2 <=>
      s2 = s ∧ env2 = empty_env -/
theorem Decls_Dtabbrev :
    ∀ env (s : state φ) x y z env2 s2 locs, Decls env s [Dtabbrev locs x y z] env2 s2 ↔ s2 = s ∧ env2 = empty_env := by
  intro e s x y z f u l
  simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: eval_rel s1 env e s2 x <=>
    s2.clock = s1.clock ∧
    ∃ck. evaluate (s1 with clock := ck) env [e] = (s2,Rval [x]) -/
theorem eval_rel_alt :
    ∀ (s1 : state φ) env e s2 x,
      eval_rel s1 env e s2 x ↔ s2.clock = s1.clock ∧ ∃ ck, evaluate {s1 with clock := ck} env [e] = (s2,Rval [x]) := by
  intro s e a u x
  constructor
  · rintro ⟨hc,k,m,h⟩
    obtain ⟨i,hi⟩ := evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ u.clock
    exact ⟨hc.symm,i,hi⟩
  · rintro ⟨hc,k,h⟩
    exact ⟨hc.symm,k,u.clock,h⟩

/- HOL4: no_ptr_eq e ∧ evaluate s env [e] = (s',Rval [x]) ⇒
  eval_rel s env e (s' with clock := s.clock) x ∧
  s.ptr_eq_oracle = (s' with clock := s.clock).ptr_eq_oracle -/
theorem eval_rel_no_ptr_eq :
    ∀ (s : state φ) env e s' x,
      no_ptr_eq e ∧ evaluate s env [e] = (s',Rval [x]) →
      eval_rel s env e {s' with clock := s.clock} x ∧ s.ptr_eq_oracle = {s' with clock := s.clock}.ptr_eq_oracle := by
  intro s e a u x h
  exact ⟨⟨rfl,s.clock,u.clock,h.2⟩,(evaluate_no_ptr_eq_preserves_oracle _ _ _ _ _ h).symm⟩

/- HOL4: !env s1 v e s2 env2 locs.
      Decls env s1 [Dlet locs (Pvar v) e] env2 s2 <=>
      no_ptr_eq e /\
      ?x. eval_rel s1 env e s2 x /\
          (env2 = write v x empty_env) -/
theorem Decls_Dlet :
    ∀ env (s1 : state φ) v e s2 env2 locs,
        Decls env s1 [Dlet locs (Pvar v) e] env2 s2 ↔ no_ptr_eq e ∧ ∃ x, eval_rel s1 env e s2 x ∧ env2 = write v x empty_env := by
  intro e s n a u f l
  have h (k : Nat) : evaluate_dec_list {s with clock := k} e [Dlet l (Pvar n) a] =
      match evaluate {s with clock := k} e [a] with
      | (st, Rval xs) => (st, Rval (write n (HD xs) empty_env))
      | (st, Rerr err) => (st, Rerr err) := by
    rw [evaluate_dec_list]
    have hd : ALL_DISTINCT (pat_bindings (Pvar n)) := by simp [pat_bindings, ALL_DISTINCT]
    rw [if_pos hd]
    cases evaluate {s with clock := k} e [a] with
    | mk st r => cases r <;> rfl
  simp only [Decls, EVERY, no_ptr_eq_dec, and_true, h]
  constructor
  · rintro ⟨hc,hp,k,j,he⟩
    cases hh : evaluate {s with clock := k} e [a] with
    | mk st r =>
      rw [hh] at he
      cases r with
      | Rerr => simp [combine_dec_result] at he
      | Rval xs =>
        have len := evaluate_length.1 _ _ _ _ _ hh
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
        simp only [Prod.mk.injEq, result.Rval.injEq] at he
        exact ⟨hp,x,⟨hc,k,j,he.1 ▸ hh⟩,he.2.symm⟩
  · rintro ⟨hp,x,⟨hc,k,j,he⟩,rfl⟩
    exact ⟨hc,hp,k,j,by rw [he]; rfl⟩

/- HOL4: ∀xs ys. FOLDR (\(x1,x2,x3) x4. (x1, f x1 x2 x3) :: x4) [] xs ++ ys =
          FOLDR (\(x1,x2,x3) x4. (x1, f x1 x2 x3) :: x4) ys xs -/
theorem FOLDR_LEMMA :
    ∀ (f : α → β → γ → δ) (xs : List (α × β × γ)) ys,
      FOLDR (fun p acc => (p.1, f p.1 p.2.1 p.2.2) :: acc) [] xs ++ ys =
      FOLDR (fun p acc => (p.1, f p.1 p.2.1 p.2.2) :: acc) ys xs := by
  intro f xs ys
  induction xs <;> simp_all [FOLDR]

/- HOL4: ∀env s1 funs s2 env2 locs.
      Decls env s1 [Dletrec locs funs] env2 s2 <=>
      (s2 = s1) /\
      ALL_DISTINCT (MAP (\(x,y,z). x) funs) /\
      (env2 = write_rec funs env empty_env) -/
theorem Decls_Dletrec :
    ∀ env (s1 : state φ) funs s2 env2 locs,
        Decls env s1 [Dletrec locs funs] env2 s2 ↔
        s2 = s1 ∧ ALL_DISTINCT (MAP (Prod.fst) funs) ∧ env2 = write_rec funs env empty_env := by
  intro e s ds u f l
  by_cases h : ALL_DISTINCT (MAP Prod.fst ds)
  all_goals simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,h,write_rec_thm,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: Decls env s1 [Dopen locs path] env2 s2 ⇔
   s2 = s1 ∧ open_dec_env path env = SOME env2 -/
theorem Decls_Dopen :
    ∀ env (s1 : state φ) locs path env2 s2,
      Decls env s1 [Dopen locs path] env2 s2 ↔ s2 = s1 ∧ open_dec_env path env = some env2 := by
  intro e s l path f u
  cases h : open_dec_env path e
  all_goals simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,h,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: Decls env1 s1 [Dmod mn ds] env2 s2 <=>
   ?s env.
      Decls env1 s1 ds env s /\ s2 = s /\
      env2 = write_mod mn env empty_env -/
theorem Decls_Dmod :
    ∀ env1 (s1 : state φ) mn ds env2 s2,
      Decls env1 s1 [Dmod mn ds] env2 s2 ↔ ∃ s env, Decls env1 s1 ds env s ∧ s2 = s ∧ env2 = write_mod mn env empty_env := by
  intro e s m ds f u
  have hp : EVERY no_ptr_eq_dec ds ↔ ∀ d ∈ ds, no_ptr_eq_dec d := by
    induction ds <;> simp_all [EVERY]
  simp only [Decls,EVERY,no_ptr_eq_dec,and_true,hp]
  constructor
  · rintro ⟨hc,hn,k,j,h⟩
    rw [evaluate_dec_list] at h
    cases he : evaluate_dec_list {s with clock := k} e ds with
    | mk t r =>
      rw [he] at h
      cases r with
      | Rerr => simp [combine_dec_result] at h
      | Rval a =>
        simp only [Prod.mk.injEq, result.Rval.injEq] at h
        refine ⟨u,a,⟨hc,hn,k,j,by rw [he,h.1]⟩,rfl,?_⟩
        simp [← h.2, write_mod, empty_env, (namespaceProps.nsAppend_nsEmpty _).1]
  · rintro ⟨t,a,⟨hc,hn,k,j,h⟩,rfl,rfl⟩
    refine ⟨hc,hn,k,j,?_⟩
    rw [evaluate_dec_list,h]
    simp [write_mod,empty_env,(namespaceProps.nsAppend_nsEmpty _).1]

/- HOL4: Decls env st lds env2 st2
    ==> Decls (merge_env env2 env) st2 ds env3 st3
    ==> Decls env st [Dlocal lds ds] env3 st3 -/
theorem Decls_Dlocal :
    ∀ env (st : state φ) lds env2 st2 ds env3 st3,
      Decls env st lds env2 st2 → Decls (merge_env env2 env) st2 ds env3 st3 → Decls env st [Dlocal lds ds] env3 st3 := by
  rintro e s xs a t ys b u ⟨hc,hp,k,j,h⟩ ⟨hd,hq,i,m,g⟩
  obtain ⟨r,hr⟩ := evaluate_dec_list_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
  have ev (ds : List dec) : EVERY no_ptr_eq_dec ds → ∀ d ∈ ds, no_ptr_eq_dec d := by
    induction ds <;> simp_all [EVERY]
  refine ⟨hc.trans hd,by simpa [EVERY,no_ptr_eq_dec] using And.intro (ev _ hp) (ev _ hq),r,m,?_⟩
  rw [evaluate_dec_list]
  change evaluate_dec_list {s with clock := r} e xs = ({t with clock := i}, Rval a) at hr
  rw [hr]
  exact g

/- HOL4: ∀env s1 v s2 env2.
    Decls env s1 [Denv v] env2 s2 ⇔
    ∃env1 es.
      declare_env s1.eval_state env = SOME (env1, es) ∧
      s2 = s1 with eval_state := es ∧
      env2 = write v env1 empty_env -/
theorem Decls_Denv :
    ∀ env (s1 : state φ) v s2 env2,
        Decls env s1 [Denv v] env2 s2 ↔
        ∃ env1 es,
          declare_env s1.eval_state env = some (env1,es) ∧ s2 = {s1 with eval_state := es} ∧ env2 = write v env1 empty_env := by
  intro e s n u f
  cases h : declare_env s.eval_state e with
  | none => simp [Decls,evaluate_dec_list,h]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,h,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
    all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: !env s n l env2 s2.
      Decls env s [] env2 s2 <=>
      s2 = s ∧ env2 = empty_env -/
theorem Decls_NIL :
    ∀ env (s : state φ) (_n : α) (_l : β) env2 s2, Decls env s [] env2 s2 ↔ s2 = s ∧ env2 = empty_env := by
  intro e s _ _ f u
  simp [Decls,EVERY,no_ptr_eq_dec,evaluate_dec_list,empty_env,write_cons,write,nsSing,nsEmpty,nsBind,nsAppend]
  all_goals cases s; cases u; simp [state.mk.injEq, and_assoc, and_left_comm, and_comm, eq_comm]

/- HOL4: !s1 s3 env1 d ds2 env3.
      Decls env1 s1 (d::ds2) env3 s3 =
      ?envA envB s2.
         Decls env1 s1 [d] envA s2 /\
         Decls (merge_env envA env1) s2 ds2 envB s3 /\
         env3 = merge_env envB envA -/
theorem Decls_CONS :
    ∀ (s1 : state φ) s3 env1 d ds2 env3,
        Decls env1 s1 (d::ds2) env3 s3 ↔
        ∃ envA envB s2, Decls env1 s1 [d] envA s2 ∧ Decls (merge_env envA env1) s2 ds2 envB s3 ∧ env3 = merge_env envB envA := by
  intro s u e d ds b
  have ev (x : dec) (xs : List dec) : EVERY no_ptr_eq_dec (x::xs) ↔
      EVERY no_ptr_eq_dec [x] ∧ EVERY no_ptr_eq_dec xs := by simp [EVERY]
  constructor
  · rintro ⟨hc,hp,k,j,h⟩
    rw [show d::ds = [d] ++ ds from rfl, evaluate_dec_list_append] at h
    cases he : evaluate_dec_list {s with clock := k} e [d] with
    | mk t r =>
      rw [he] at h
      cases r with
      | Rerr => simp [combine_dec_result] at h
      | Rval a =>
        cases hg : evaluate_dec_list t (extend_dec_env a e) ds with
        | mk v' res =>
          simp only [hg] at h
          cases res with
          | Rerr => simp [combine_dec_result] at h
          | Rval f =>
            simp only [combine_dec_result,Prod.mk.injEq,result.Rval.injEq] at h
            exact ⟨a,f,{t with clock := s.clock},⟨rfl,((ev _ _).mp hp).1,k,t.clock,he⟩,
              ⟨hc,((ev _ _).mp hp).2,t.clock,j,by rw [← h.1]; exact hg⟩,h.2.symm⟩
  · rintro ⟨a,f,t,⟨hc,hp,k,j,h⟩,⟨hd,hq,i,m,g⟩,rfl⟩
    obtain ⟨r,hr⟩ := evaluate_dec_list_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
    change evaluate_dec_list {s with clock := r} e [d] = ({t with clock := i}, Rval a) at hr
    refine ⟨hc.trans hd,(ev _ _).mpr ⟨hp,hq⟩,r,m,?_⟩
    rw [show d::ds = [d] ++ ds from rfl, evaluate_dec_list_append,hr]
    change evaluate_dec_list _ (extend_dec_env a e) ds = _ at g
    simp only [g]
    rfl

/- HOL4: merge_env env empty_env = env /\
   merge_env empty_env env = env -/
theorem merge_env_empty_env :
    ∀ env,
      merge_env env empty_env = env ∧ merge_env empty_env env = env := by
  simp [merge_env,empty_env,(namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: merge_env env1 (merge_env env2 env3) = merge_env (merge_env env1 env2) env3 -/
theorem merge_env_assoc :
    ∀ env1 env2 env3,
      merge_env env1 (merge_env env2 env3) = merge_env (merge_env env1 env2) env3 := by
  simp [merge_env,namespaceProps.nsAppend_assoc]

/- HOL4: !s1 s3 env1 ds1 ds2 env3.
      Decls env1 s1 (ds1 ++ ds2) env3 s3 =
      ?envA envB s2.
         Decls env1 s1 ds1 envA s2 /\
         Decls (merge_env envA env1) s2 ds2 envB s3 /\
         env3 = merge_env envB envA -/
theorem Decls_APPEND :
    ∀ (s1 : state φ) s3 env1 ds1 ds2 env3,
        Decls env1 s1 (ds1 ++ ds2) env3 s3 ↔
        ∃ envA envB s2, Decls env1 s1 ds1 envA s2 ∧ Decls (merge_env envA env1) s2 ds2 envB s3 ∧ env3 = merge_env envB envA := by
  intro s u e xs ds b
  have ev (x y : List dec) : EVERY no_ptr_eq_dec (x ++ y) ↔
      EVERY no_ptr_eq_dec x ∧ EVERY no_ptr_eq_dec y := by
    induction x <;> simp_all [EVERY,and_assoc]
  constructor
  · rintro ⟨hc,hp,k,j,h⟩
    rw [evaluate_dec_list_append] at h
    cases he : evaluate_dec_list {s with clock := k} e xs with
    | mk t r =>
      rw [he] at h
      cases r with
      | Rerr => simp [combine_dec_result] at h
      | Rval a =>
        cases hg : evaluate_dec_list t (extend_dec_env a e) ds with
        | mk v' res =>
          simp only [hg] at h
          cases res with
          | Rerr => simp [combine_dec_result] at h
          | Rval f =>
            simp only [combine_dec_result,Prod.mk.injEq,result.Rval.injEq] at h
            exact ⟨a,f,{t with clock := s.clock},⟨rfl,((ev _ _).mp hp).1,k,t.clock,he⟩,
              ⟨hc,((ev _ _).mp hp).2,t.clock,j,by rw [← h.1]; exact hg⟩,h.2.symm⟩
  · rintro ⟨a,f,t,⟨hc,hp,k,j,h⟩,⟨hd,hq,i,m,g⟩,rfl⟩
    obtain ⟨r,hr⟩ := evaluate_dec_list_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
    change evaluate_dec_list {s with clock := r} e xs = ({t with clock := i}, Rval a) at hr
    refine ⟨hc.trans hd,(ev _ _).mpr ⟨hp,hq⟩,r,m,?_⟩
    rw [evaluate_dec_list_append,hr]
    change evaluate_dec_list _ (extend_dec_env a e) ds = _ at g
    simp only [g]
    rfl

/- HOL4: !s1 s3 env1 ds1 d env3.
      Decls env1 s1 (SNOC d ds1) env3 s3 =
      ?envA envB s2.
         Decls env1 s1 ds1 envA s2 /\
         Decls (merge_env envA env1) s2 [d] envB s3 /\
         env3 = merge_env envB envA -/
theorem Decls_SNOC :
    ∀ (s1 : state φ) s3 env1 ds1 d env3,
        Decls env1 s1 (SNOC d ds1) env3 s3 ↔
        ∃ envA envB s2, Decls env1 s1 ds1 envA s2 ∧ Decls (merge_env envA env1) s2 [d] envB s3 ∧ env3 = merge_env envB envA := by
  intro s t e ds d b
  have eq : SNOC d ds = ds ++ [d] := by induction ds <;> simp_all [SNOC]
  rw [eq,Decls_APPEND]

/- HOL4: Decls env1 s1 ds env2 s2 ∧ s1.eval_state = NONE ⇒
  ∀es.
    Decls env1 (s1 with eval_state := es) ds env2
               (s2 with eval_state := es) -/
theorem Decls_set_eval_state :
    ∀ env1 (s1 : state φ) ds env2 s2,
      Decls env1 s1 ds env2 s2 ∧ s1.eval_state = none →
      ∀ es, Decls env1 {s1 with eval_state := es} ds env2 {s2 with eval_state := es} := by
  rintro env s ds e u ⟨⟨hc,hp,k,j,h⟩,hn⟩ es
  exact ⟨hc,hp,k,j,(eval_dec_list_no_eval_simulation es _ _ _ _ _ ⟨h,hn,by simp⟩).2⟩

/- HOL4: ML_code env1 [(comm, st1, prog, env2)] st2 ==>
    Decls env1 st1 prog env2 st2 -/
theorem ML_code_Decls :
    ∀ env1 comm (st1 : state φ) prog env2 st2,
      ML_code env1 [(comm,st1,prog,env2)] st2 → Decls env1 st1 prog env2 st2 := by
  simp [ML_code,ML_code_env]

/- HOL4: THE (prim_sem_env ffi) = (init_state ffi,init_env) -/
theorem init_state_env_thm :
    ∀ (ffi : ffi_state φ),
      @THE (state φ × sem_env v) ⟨(init_state ffi, init_env)⟩ (primTypes.prim_sem_env ffi) = (init_state ffi,init_env) := by
  intro f
  rw [primSemEnv.prim_sem_env_eq]
  rfl

/- HOL4: nsLookup_Short init_env.c =
  ALOOKUP
    [(«::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0); («True»,0,TypeStamp «True» 0 1);
     («False»,0,TypeStamp «False» 0 0); («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2); («Chr»,0,ExnStamp 1);
     («Bind»,0,ExnStamp 0)] ∧ nsLookup_Short init_env.v = ALOOKUP [] ∧ nsLookup_Mod1 init_env.c = ALOOKUP [] ∧
  nsLookup_Mod1 init_env.v = ALOOKUP [] -/
theorem nsLookup_init_env_pfun_eqs :
    nsLookup_Short init_env.c =
      ALOOKUP
        [((mlit "::"),2,TypeStamp (mlit "::") 1 1), ((mlit "[]"),0,TypeStamp (mlit "[]") 1 0), ((mlit "True"),0,TypeStamp (mlit "True") 0 1),
         ((mlit "False"),0,TypeStamp (mlit "False") 0 0), ((mlit "Subscript"),0,ExnStamp 3), ((mlit "Div"),0,ExnStamp 2), ((mlit "Chr"),0,ExnStamp 1),
         ((mlit "Bind"),0,ExnStamp 0)] ∧ nsLookup_Short init_env.v = ALOOKUP [] ∧ nsLookup_Mod1 init_env.c = ALOOKUP [] ∧
      nsLookup_Mod1 init_env.v = ALOOKUP [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/- HOL4: ML_code init_env
    [((«Toplevel», «»), init_state ffi with ptr_eq_oracle := po, [], empty_env)]
    (init_state ffi with ptr_eq_oracle := po) -/
theorem ML_code_NIL :
    ∀ (ffi : ffi_state φ) po,
      ML_code init_env [(((mlit "Toplevel"),(mlit "")),{init_state ffi with ptr_eq_oracle := po},[],empty_env)]
        ({init_state ffi with ptr_eq_oracle := po}) := by
  intro f po
  exact ⟨trivial,rfl,trivial,0,0,by rw [evaluate_dec_list]; rfl⟩

/- HOL4: !comm2. ML_code inp_env ((comm, st, decls, env) :: bls) st2 ==>
    let env2 = ML_code_env inp_env ((comm, st, decls, env) :: bls) in
    ML_code inp_env ((comm2, st2, [], empty_env)
        :: (comm, st, decls, env) :: bls) st2 -/
theorem ML_code_new_block :
    ∀ inp_env comm st decls env bls (st2 : state φ),
      ∀ comm2,
        ML_code inp_env ((comm,st,decls,env) :: bls) st2 →
        (let env2 := ML_code_env inp_env ((comm,st,decls,env) :: bls);
          ML_code inp_env ((comm2,st2,[],empty_env)::(comm,st,decls,env) :: bls) st2) := by
  intro e c s ds f bs t d h
  exact ⟨h,rfl,trivial,0,0,by rw [evaluate_dec_list]; rfl⟩

/- HOL4: ML_code inp_env (((«Module», mn), m_i_st, m_decls, m_env)
        :: (comm, st, decls, env) :: bls) st2
    ==> let env2 = write_mod mn m_env env
        in ML_code inp_env ((comm, st, SNOC (Dmod mn m_decls) decls,
            env2) :: bls) st2 -/
theorem ML_code_close_module :
    ∀ inp_env mn m_i_st m_decls m_env comm st decls env bls (st2 : state φ),
      ML_code inp_env ((((mlit "Module"),mn),m_i_st,m_decls,m_env)::(comm,st,decls,env) :: bls) st2 →
      (let env2 := write_mod mn m_env env;
          ML_code inp_env ((comm,st,SNOC (Dmod mn m_decls) decls,env2) :: bls) st2) := by
  rintro e m s ds f c t xs a bs u ⟨⟨h,g⟩,k⟩
  refine ⟨h,(Decls_SNOC ..).mpr ⟨a,write_mod m f empty_env,s,g,(Decls_Dmod ..).mpr ⟨u,f,k,rfl,rfl⟩,?_⟩⟩
  simp [write_mod,merge_env,empty_env,(namespaceProps.nsAppend_nsEmpty _).1]

/- HOL4: ML_code inp_env (((«Local», ln2), l2_i_st, l2_decls, l2_env)
        :: ((«Local», ln1), l1_i_st, l1_decls, l1_env)
        :: (comm, st, decls, env) :: bls) st2
    ==> let env2 = merge_env l2_env env
        in ML_code inp_env ((comm, st, SNOC (Dlocal l1_decls l2_decls) decls,
            env2) :: bls) st2 -/
theorem ML_code_close_local :
    ∀ inp_env ln2 l2_i_st l2_decls l2_env ln1 l1_i_st l1_decls l1_env comm st decls env bls (st2 : state φ),
      ML_code inp_env
        ((((mlit "Local"),ln2),l2_i_st,l2_decls,l2_env)::(((mlit "Local"),ln1),l1_i_st,l1_decls,l1_env)::(comm,st,decls,env) :: bls) st2 →
      (let env2 := merge_env l2_env env;
          ML_code inp_env ((comm,st,SNOC (Dlocal l1_decls l2_decls) decls,env2) :: bls) st2) := by
  rintro e n s ds f m t xs a c u ys b bs w ⟨⟨⟨h,g⟩,k⟩,l⟩
  exact ⟨h,(Decls_SNOC ..).mpr ⟨b,f,t,g,Decls_Dlocal _ _ _ a s _ _ _ k l,rfl⟩⟩

/- HOL4: !tds locs. ML_code inp_env ((comm, s1, prog, env2) :: bls) s2 ==>
     EVERY check_dup_ctors tds ==>
     let nts = s2.next_type_stamp in
     let s3 = (s2 with next_type_stamp := nts + LENGTH tds) in
     let env3 = write_tdefs nts tds env2 in
     ML_code inp_env ((comm, s1, SNOC (Dtype locs tds) prog, env3) :: bls) s3 -/
theorem ML_code_Dtype :
    ∀ inp_env comm s1 prog env2 bls (s2 : state φ),
      ∀ tds locs,
        ML_code inp_env ((comm,s1,prog,env2) :: bls) s2 →
        EVERY check_dup_ctors tds →
        (let nts := s2.next_type_stamp;
           let s3 := {s2 with next_type_stamp := nts + LENGTH tds};
           let env3 := write_tdefs nts tds env2;
          ML_code inp_env ((comm,s1,SNOC (Dtype locs tds) prog,env3) :: bls) s3) := by
  rintro e c t ds0 f bs s ds l ⟨h,g⟩ hp
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,write_tdefs s.next_type_stamp ds empty_env,s,g,(Decls_Dtype ..).mpr ⟨hp,rfl,rfl⟩,?_⟩⟩
  rw [merge_env_write_tdefs,(merge_env_empty_env _).2]

/- HOL4: !n l locs. ML_code inp_env ((comm, s1, prog, env2) :: bls) s2 ==>
     let nes = s2.next_exn_stamp in
     let s3 = s2 with next_exn_stamp := nes + 1 in
     let env3 = write_cons n (LENGTH l,ExnStamp nes) env2 in
     ML_code inp_env ((comm, s1, SNOC (Dexn locs n l) prog, env3) :: bls) s3 -/
theorem ML_code_Dexn :
    ∀ inp_env comm s1 prog env2 bls (s2 : state φ),
      ∀ n l locs,
        ML_code inp_env ((comm,s1,prog,env2) :: bls) s2 →
        (let nes := s2.next_exn_stamp;
           let s3 := {s2 with next_exn_stamp := nes + 1};
           let env3 := write_cons n (LENGTH l,ExnStamp nes) env2;
          ML_code inp_env ((comm,s1,SNOC (Dexn locs n l) prog,env3) :: bls) s3) := by
  rintro e c t ds0 f bs s n ts l ⟨h,g⟩
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,write_cons n (LENGTH ts,ExnStamp s.next_exn_stamp) empty_env,s,g,(Decls_Dexn ..).mpr ⟨rfl,rfl⟩,?_⟩⟩
  simp [merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
    (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: !x y z locs. ML_code inp_env ((comm, s1, prog, env2) :: bls) s2 ==>
     ML_code inp_env ((comm, s1, SNOC (Dtabbrev locs x y z) prog, env2) :: bls)
       s2 -/
theorem ML_code_Dtabbrev :
    ∀ inp_env comm s1 prog env2 bls (s2 : state φ),
      ∀ x y z locs,
        ML_code inp_env ((comm,s1,prog,env2) :: bls) s2 →
        ML_code inp_env ((comm,s1,SNOC (Dtabbrev locs x y z) prog,env2) :: bls) s2 := by
  rintro e c t ds0 f bs s x y z l ⟨h,g⟩
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,empty_env,s,g,(Decls_Dtabbrev ..).mpr ⟨rfl,rfl⟩,?_⟩⟩
  simp [merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
    (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: nsAppend (build_rec_env funs cl_env nsEmpty) add_to_env =
   build_rec_env funs cl_env add_to_env -/
theorem build_rec_env_APPEND :
    ∀ funs cl_env add_to_env,
      nsAppend (build_rec_env funs cl_env nsEmpty) add_to_env = build_rec_env funs cl_env add_to_env := by
  intro fs e b
  unfold build_rec_env FOLDR
  suffices ∀ xs : List (varN × varN × exp),
      nsAppend (xs.foldr (fun (f, _, _) r => nsBind f (Recclosure e fs f) r) nsEmpty) b =
      xs.foldr (fun (f, _, _) r => nsBind f (Recclosure e fs f) r) b from this fs
  intro xs
  induction xs with
  | nil => exact (namespaceProps.nsAppend_nsEmpty _).2
  | cons x xs ih => rcases x with ⟨n,a,c⟩; simp [namespaceProps.nsAppend_nsBind, ih]

/- HOL4: !fns locs. ML_code env0 ((comm, s1, prog, env2) :: bls) s2 ==>
      ALL_DISTINCT (MAP (λ(x,y,z). x) fns) ==>
      let code_env = ML_code_env env0 ((comm, s1, prog, env2) :: bls) in
      let env3 = write_rec fns code_env env2 in
      ML_code env0 ((comm, s1, SNOC (Dletrec locs fns) prog, env3) :: bls) s2 -/
theorem ML_code_Dletrec :
    ∀ env0 comm s1 prog env2 bls (s2 : state φ),
      ∀ fns locs,
        ML_code env0 ((comm,s1,prog,env2) :: bls) s2 →
        ALL_DISTINCT (MAP (Prod.fst) fns) →
        (let code_env := ML_code_env env0 ((comm,s1,prog,env2) :: bls);
           let env3 := write_rec fns code_env env2;
          ML_code env0 ((comm,s1,SNOC (Dletrec locs fns) prog,env3) :: bls) s2) := by
  rintro e c t ds0 f bs s fs l ⟨h,g⟩ hp
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,write_rec fs (merge_env f (ML_code_env e bs)) empty_env,s,g,(Decls_Dletrec ..).mpr ⟨rfl,hp,rfl⟩,?_⟩⟩
  simp [ML_code_env, write_rec_thm, build_rec_env_APPEND, merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
    (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: ∀cenv e s3 x n locs. ML_code env0 ((comm, s1, prog, env1) :: bls) s2 ==>
    eval_rel s2 cenv e s3 x ==>
    no_ptr_eq e ==>
    cenv = ML_code_env env0 ((comm, s1, prog, env1) :: bls) ==>
    let env2 = write n x env1 in let s3_abbrev = s3 in
    ML_code env0 ((comm, s1, SNOC (Dlet locs (Pvar n) e) prog, env2)
        :: bls) s3_abbrev -/
theorem ML_code_Dlet_var :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ cenv e s3 x n locs,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        eval_rel s2 cenv e s3 x →
        no_ptr_eq e →
        cenv = ML_code_env env0 ((comm,s1,prog,env1) :: bls) →
        (let env2 := write n x env1;
           let s3_abbrev := s3;
          ML_code env0 ((comm,s1,SNOC (Dlet locs (Pvar n) e) prog,env2) :: bls) s3_abbrev) := by
  rintro e c t ds0 f bs s a x u y n l ⟨h,g⟩ hr hp rfl
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,write n y empty_env,s,g,(Decls_Dlet ..).mpr ⟨hp,y,hr,rfl⟩,?_⟩⟩
  simp [merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
    (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: ∀loc name l. ML_code env0 ((comm, s1, prog, env1)::bls) s2 ⇒
    let env2 = write name (Litv l) env1 in let s3_abbrev = s2 in
      ML_code env0 ((comm,s1,SNOC (Dlet loc (Pvar name) (Lit l)) prog,env2)::bls) s3_abbrev -/
theorem ML_code_Dlet_var_lit :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ loc name l,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        (let env2 := write name (Litv l) env1;
           let s3_abbrev := s2;
          ML_code env0 ((comm,s1,SNOC (Dlet loc (Pvar name) (Lit l)) prog,env2) :: bls) s3_abbrev) := by
  intro e c t ds f bs s l n a h
  refine ML_code_Dlet_var _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_ ?_ rfl
  · refine ⟨rfl,s.clock,s.clock,?_⟩
    simp [evaluate]
  · simp [no_ptr_eq, EVERY]

/- HOL4: ∀n v e locs. ML_code env0 ((comm, s1, prog, env1) :: bls) s2 ==>
    let code_env = ML_code_env env0 ((comm, s1, prog, env1) :: bls) in
    let v_abbrev = Closure code_env v e in
    let env2 = write n v_abbrev env1 in
    ML_code env0 ((comm, s1, SNOC (Dlet locs (Pvar n) (Fun v e)) prog,
        env2) :: bls) s2 -/
theorem ML_code_Dlet_Fun :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ n v e locs,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        (let code_env := ML_code_env env0 ((comm,s1,prog,env1) :: bls);
           let v_abbrev := Closure code_env v e;
           let env2 := write n v_abbrev env1;
          ML_code env0 ((comm,s1,SNOC (Dlet locs (Pvar n) (Fun v e)) prog,env2) :: bls) s2) := by
  intro e c t ds f bs s n a x l h
  refine ML_code_Dlet_var _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_ ?_ rfl
  · refine ⟨rfl,s.clock,s.clock,?_⟩
    simp [evaluate]
  · simp [no_ptr_eq, EVERY]

/- HOL4: ∀n vname locs. ML_code env0 ((comm, s1, prog, env1) :: bls) s2 ==>
    let cenv = ML_code_env env0 ((comm, s1, prog, env1) :: bls) in
    ∀x. nsLookup cenv.v vname = SOME x ==>
    let env2 = write n x env1 in
    ML_code env0 ((comm, s1, SNOC (Dlet locs (Pvar n) (Var vname)) prog, env2)
        :: bls) s2 -/
theorem ML_code_Dlet_Var_Var :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ n vname locs,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        (let cenv := ML_code_env env0 ((comm,s1,prog,env1) :: bls);
          ∀ x, nsLookup cenv.v vname = some x →
               (let env2 := write n x env1;
          ML_code env0 ((comm,s1,SNOC (Dlet locs (Pvar n) (Var vname)) prog,env2) :: bls) s2)) := by
  intro e c t ds f bs s n a l h cenv y hy
  refine ML_code_Dlet_var _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_ ?_ rfl
  · refine ⟨rfl,s.clock,s.clock,?_⟩
    unfold cenv at hy
    simp [evaluate,Var,hy]
  · simp [no_ptr_eq, EVERY,Var]

/- HOL4: ∀n vname locs. ML_code env0 ((comm, s1, prog, env1) :: bls) s2 ==>
    let cenv = ML_code_env env0 ((comm, s1, prog, env1) :: bls) in
    ∀x. nsLookup cenv.v vname = SOME x ==>
    let len = LENGTH s2.refs in
    let loc = Loc T len in
    let env2 = write n loc env1 in
    let s2_abbrev = s2 with refs := s2.refs ++ [Refv x] in
    ML_code env0 ((comm, s1, SNOC (Dlet locs (Pvar n) (App Opref [Var vname])) prog, env2)
        :: bls) s2_abbrev -/
theorem ML_code_Dlet_Var_Ref_Var :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ n vname locs,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        (let cenv := ML_code_env env0 ((comm,s1,prog,env1) :: bls);
          ∀ x, nsLookup cenv.v vname = some x →
               (let len := LENGTH s2.refs;
                  let loc := Loc True len;
                  let env2 := write n loc env1;
                  let s2_abbrev := {s2 with refs := s2.refs ++ [Refv x]};
          ML_code env0 ((comm,s1,SNOC (Dlet locs (Pvar n) (App Opref [Var vname])) prog,env2) :: bls) s2_abbrev)) := by
  intro e c t ds f bs s n a l h cenv y hy
  refine ML_code_Dlet_var e c t ds f bs s cenv (App Opref [Var a]) {s with refs := s.refs ++ [Refv y]}
    (Loc True (LENGTH s.refs)) n l h ?_ ?_ rfl
  · exact ⟨rfl,s.clock,s.clock,Aux.M5PartC.evalRef s cenv a y hy⟩
  · simp [no_ptr_eq,EVERY,Var]

/- HOL4: ∀n cenv s3 envv.
    ML_code env0 ((comm,s1,prog,env1)::bls) s2 ⇒
    declare_env_rel s2 cenv s3 envv ⇒
    cenv = ML_code_env env0 ((comm,s1,prog,env1)::bls) ⇒
    let
      env2 = write n envv env1;
      s3_abbrev = s3
    in
    ML_code env0 ((comm,s1,SNOC (Denv n) prog,env2)::bls) s3_abbrev -/
theorem ML_code_Denv :
    ∀ env0 comm s1 prog env1 bls (s2 : state φ),
      ∀ n cenv s3 envv,
        ML_code env0 ((comm,s1,prog,env1) :: bls) s2 →
        declare_env_rel s2 cenv s3 envv →
        cenv = ML_code_env env0 ((comm,s1,prog,env1) :: bls) →
        (let env2 := write n envv env1; let s3_abbrev := s3;
          ML_code env0 ((comm,s1,SNOC (Denv n) prog,env2) :: bls) s3_abbrev) := by
  rintro e c t ds0 f bs s n a u y ⟨h,g⟩ ⟨es,hr,rfl⟩ rfl
  refine ⟨h,(Decls_SNOC ..).mpr ⟨f,write n y empty_env,s,g,(Decls_Denv ..).mpr ⟨y,es,hr,rfl,rfl⟩,?_⟩⟩
  simp [merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
    (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: ML_code env0 [(comm,s1,prog,env1)] s2 ⇒
  s1.eval_state = NONE ⇒
  ∀es. ML_code env0 [(comm,s1 with eval_state := SOME es,prog,env1)] (s2 with eval_state := SOME es) -/
theorem ML_code_set_eval_state :
    ∀ env0 comm s1 prog env1 (s2 : state φ),
      ML_code env0 [(comm,s1,prog,env1)] s2 →
      s1.eval_state = none →
      ∀ es, ML_code env0 [(comm,{s1 with eval_state := some es},prog,env1)] {s2 with eval_state := some es} := by
  intro e c s ds f t h hn es
  exact ⟨trivial,Decls_set_eval_state _ _ _ _ _ ⟨ML_code_Decls _ _ _ _ _ _ h,hn⟩ _⟩

/- HOL4: mod_defined env id = (case id of Short _ => F
        | Long mn _ => (case nsLookup_Mod1 env mn of NONE => F | _ => T)) -/
theorem mod_defined_nsLookup_Mod1 :
    ∀ (env : «namespace» α β γ) (id : «namespace».id α δ),
      mod_defined env id ↔ match id with
      | .Short _ => False
      | .Long mn _ => match nsLookup_Mod1 env mn with | none => False | some _ => True := by
  rintro ⟨vs,ms⟩ i
  cases i with
  | Short n =>
    simp [mod_defined,id_to_mods]
    grind
  | Long m i =>
    cases h : ALOOKUP ms m with
    | none =>
      simp only [mod_defined,id_to_mods,nsLookup_Mod1_Bind,h]
      apply iff_false_intro
      rintro ⟨_ | ⟨x,xs⟩,ys,z,hne,he,hz⟩
      · exact hne rfl
      · have hm : m = x := (List.cons.inj he).1
        subst x
        simp [nsLookupMod,h] at hz
    | some e =>
      simp only [nsLookup_Mod1_Bind,h,iff_true]
      exact ⟨[m],id_to_mods i,e, by simp,rfl,by simp [nsLookupMod,h]⟩

/- HOL4: p ≠ [] ⇒
  nsLookupMod (nsBind k v env) p = nsLookupMod env p -/
theorem nsLookupMod_nsBind :
    ∀ (env : «namespace» α β γ) p k v,
      p ≠ [] → nsLookupMod (nsBind k v env) p = nsLookupMod env p := by
  intro e p k x h
  rw [namespaceProps.Aux.nsLookupMod_nsBind, if_neg h]

/- HOL4: (nsLookup (write n v env).v (Short name) =
       if n = name then SOME v else nsLookup env.v (Short name)) /\
   (nsLookup (write n v env).v (Long mn lname)  =
       nsLookup env.v (Long mn lname)) /\
   (nsLookup (write n v env).c a = nsLookup env.c a) /\
   (mod_defined (write n v env).v x = mod_defined env.v x) /\
   (mod_defined (write n v env).c x = mod_defined env.c x) -/
theorem nsLookup_write :
    ∀ n v env name mn lname a (x : «namespace».id modN α),
      nsLookup (write n v env).v (Short name) = (if n = name then some v else nsLookup env.v (Short name)) ∧
      nsLookup (write n v env).v (Long mn lname) = nsLookup env.v (Long mn lname) ∧
      nsLookup (write n v env).c a = nsLookup env.c a ∧ (mod_defined (write n v env).v x ↔ mod_defined env.v x) ∧
      (mod_defined (write n v env).c x ↔ mod_defined env.c x) := by
  intro n a e q m l b x
  simp [write,namespaceProps.Aux.nsLookup_nsBind_eq,mod_defined_nsLookup_Mod1,
    (nsLookup_pf_nsBind _ _ _).2,eq_comm]

/- HOL4: (nsLookup (write_cons n v env).v a = nsLookup env.v a) /\
   (nsLookup (write_cons n d env).c (Short name) =
     if name = n then SOME d else nsLookup env.c (Short name)) /\
   (mod_defined (write_cons n d env).v x = mod_defined env.v x) /\
   (mod_defined (write_cons n d env).c x = mod_defined env.c x) /\
   (nsLookup (write_cons n d env).c (Long mn lname) =
    nsLookup env.c (Long mn lname)) -/
theorem nsLookup_write_cons :
    ∀ n v env a d name mn lname (x : «namespace».id modN α),
      nsLookup (write_cons n v env).v a = nsLookup env.v a ∧
      nsLookup (write_cons n d env).c (Short name) = (if name = n then some d else nsLookup env.c (Short name)) ∧
      (mod_defined (write_cons n d env).v x ↔ mod_defined env.v x) ∧
      (mod_defined (write_cons n d env).c x ↔ mod_defined env.c x) ∧
      nsLookup (write_cons n d env).c (Long mn lname) = nsLookup env.c (Long mn lname) := by
  intro n a e q d k m l x
  simp [write_cons,namespaceProps.nsAppend_nsSing,namespaceProps.Aux.nsLookup_nsBind_eq,
    mod_defined_nsLookup_Mod1,(nsLookup_pf_nsBind _ _ _).2]

/- HOL4: (nsLookup empty_env.v a = NONE) /\
   (nsLookup empty_env.c b = NONE) /\
   (mod_defined empty_env.v x = F) /\
   (mod_defined empty_env.c x = F) -/
theorem nsLookup_empty :
    ∀ a b (x : «namespace».id modN α),
      nsLookup empty_env.v a = none ∧ nsLookup empty_env.c b = none ∧ (mod_defined empty_env.v x ↔ False) ∧
      (mod_defined empty_env.c x ↔ False) := by
  intro a b x
  refine ⟨(empty_simp a).1,(empty_simp b).2,?_⟩
  cases x <;> simp [empty_env,mod_defined_nsLookup_Mod1,nsLookup_Mod1,nsEmpty,ALOOKUP]

/- HOL4: (nsLookup (write_mod mn env1 env2).v (Short n) =
    nsLookup env2.v (Short n)) /\
   (nsLookup (write_mod mn env1 env2).c (Short n) =
    nsLookup env2.c (Short n)) /\
   (mod_defined (write_mod mn env1 env2).v (Long mn' r) =
     ((mn = mn') \/ mod_defined env2.v (Long mn' r))) /\
   (mod_defined (write_mod mn env1 env2).c (Long mn' r) =
     if mn = mn' then T
     else mod_defined env2.c (Long mn' r)) /\
   (nsLookup (write_mod mn env1 env2).v (Long mn1 ln) =
    if mn = mn1 then nsLookup env1.v ln else
      nsLookup env2.v (Long mn1 ln)) /\
   (nsLookup (write_mod mn env1 env2).c (Long mn1 ln) =
    if mn = mn1 then nsLookup env1.c ln else
      nsLookup env2.c (Long mn1 ln)) -/
theorem nsLookup_write_mod :
    ∀ mn env1 env2 n (r : «namespace».id modN α) mn' mn1 ln,
      nsLookup (write_mod mn env1 env2).v (Short n) = nsLookup env2.v (Short n) ∧
      nsLookup (write_mod mn env1 env2).c (Short n) = nsLookup env2.c (Short n) ∧
      (mod_defined (write_mod mn env1 env2).v (Long mn' r) ↔ mn = mn' ∨ mod_defined env2.v (Long mn' r)) ∧
      (mod_defined (write_mod mn env1 env2).c (Long mn' r) ↔ if mn = mn' then True else mod_defined env2.c (Long mn' r)) ∧
      nsLookup (write_mod mn env1 env2).v (Long mn1 ln) =
      (if mn = mn1 then nsLookup env1.v ln else nsLookup env2.v (Long mn1 ln)) ∧
      nsLookup (write_mod mn env1 env2).c (Long mn1 ln) =
      if mn = mn1 then nsLookup env1.c ln else nsLookup env2.c (Long mn1 ln) := by
  intro m e f n i m' k l
  have h := write_mod_simp m e f n n k l l
  refine ⟨h.1,h.2.1,?_,?_,h.2.2⟩ <;>
    by_cases he : m = m' <;>
    simp [mod_defined_nsLookup_Mod1,write_mod,nsLookup_Mod1_nsAppend,nsLookup_Mod1_nsLift,
      option_choice_f,ALOOKUP,he,OPTION_CHOICE]

/- HOL4: (nsLookup (merge_env e1 e2).v (Short n) =
      case nsLookup e1.v (Short n) of
      | NONE => nsLookup e2.v (Short n)
      | SOME x => SOME x) /\
   (nsLookup (merge_env e1 e2).c (Short n) =
      case nsLookup e1.c (Short n) of
      | NONE => nsLookup e2.c (Short n)
      | SOME x => SOME x) /\
   (nsLookup (merge_env e1 e2).v (Long mn ln) =
      case nsLookup e1.v (Long mn ln) of
      | NONE => if mod_defined e1.v (Long mn ln) then NONE
                else nsLookup e2.v (Long mn ln)
      | SOME x => SOME x) /\
   (nsLookup (merge_env e1 e2).c (Long mn ln) =
      case nsLookup e1.c (Long mn ln) of
      | NONE => if mod_defined e1.c (Long mn ln) then NONE
                else nsLookup e2.c (Long mn ln)
      | SOME x => SOME x) ∧
   (mod_defined (merge_env e1 e2).v x =
   (mod_defined e1.v x ∨ mod_defined e2.v x)) /\
   (mod_defined (merge_env e1 e2).c x =
   (mod_defined e1.c x ∨ mod_defined e2.c x)) -/
theorem nsLookup_merge_env :
    ∀ e1 e2 n mn ln (x : «namespace».id modN α),
      nsLookup (merge_env e1 e2).v (Short n) =
      (match nsLookup e1.v (Short n) with | none => nsLookup e2.v (Short n) | some x => some x) ∧
      nsLookup (merge_env e1 e2).c (Short n) =
      (match nsLookup e1.c (Short n) with | none => nsLookup e2.c (Short n) | some x => some x) ∧
      nsLookup (merge_env e1 e2).v (Long mn ln) =
      (match nsLookup e1.v (Long mn ln) with
       | none => if mod_defined e1.v (Long mn ln) then none else nsLookup e2.v (Long mn ln)
       | some x => some x) ∧
      nsLookup (merge_env e1 e2).c (Long mn ln) =
      (match nsLookup e1.c (Long mn ln) with
       | none => if mod_defined e1.c (Long mn ln) then none else nsLookup e2.c (Long mn ln)
       | some x => some x) ∧ (mod_defined (merge_env e1 e2).v x ↔ mod_defined e1.v x ∨ mod_defined e2.v x) ∧
      (mod_defined (merge_env e1 e2).c x ↔ mod_defined e1.c x ∨ mod_defined e2.c x) := by
  intro e f n m l x
  have long {β γ : Type} (a b : «namespace» modN β γ) (i : «namespace».id modN β) :
      nsLookup (nsAppend a b) (Long m i) =
      match nsLookup a (Long m i) with
      | none => if mod_defined a (Long m i) then none else nsLookup b (Long m i)
      | some z => some z := by
    simp only [(nsLookup_eq _ (id_to_n i) _ _).2,nsLookup_Mod1_nsAppend,option_choice_f,
      mod_defined_nsLookup_Mod1]
    cases nsLookup_Mod1 a m with
    | none => simp [OPTION_CHOICE]
    | some r => simp [OPTION_CHOICE]; cases nsLookup r i <;> rfl
  have md {β γ : Type} (a b : «namespace» modN β γ) :
      mod_defined (nsAppend a b) x ↔ mod_defined a x ∨ mod_defined b x := by
    cases x with
    | Short => simp [mod_defined_nsLookup_Mod1]
    | Long k j =>
      simp only [mod_defined_nsLookup_Mod1,nsLookup_Mod1_nsAppend,option_choice_f]
      cases nsLookup_Mod1 a k <;> simp [OPTION_CHOICE]
  refine ⟨?_,?_,?_,?_,md _ _,md _ _⟩
  · change nsLookup (nsAppend e.v f.v) (Short n) = _
    rw [nsLookup_nsAppend_Short]; cases nsLookup e.v (Short n) <;> rfl
  · change nsLookup (nsAppend e.c f.c) (Short n) = _
    rw [nsLookup_nsAppend_Short]; cases nsLookup e.c (Short n) <;> rfl
  · change nsLookup (nsAppend e.v f.v) (Long m l) = _
    rw [long]; cases nsLookup e.v (Long m l) <;> rfl
  · change nsLookup (nsAppend e.c f.c) (Long m l) = _
    rw [long]; cases nsLookup e.c (Long m l) <;> rfl

/- HOL4: (nsLookup (nsBind n v e) (Short n1) =
    if n = n1 then SOME v else nsLookup e (Short n1)) /\
   (nsLookup (nsBind n v e) (Long l1 l2) = nsLookup e (Long l1 l2)) -/
theorem nsLookup_nsBind_compute :
    ∀ n v (e : «namespace» α β γ) n1 l1 l2,
      nsLookup (nsBind n v e) (Short n1) = (if n = n1 then some v else nsLookup e (Short n1)) ∧
      nsLookup (nsBind n v e) (Long l1 l2) = nsLookup e (Long l1 l2) := by
  simp [namespaceProps.Aux.nsLookup_nsBind_eq,eq_comm]

/- HOL4: nsLookup (nsAppend e1v e2v) (Short n) =
  (case nsLookup e1v (Short n) of NONE => nsLookup e2v (Short n) | SOME x => SOME x) ∧
  nsLookup (nsAppend e1c e2c) (Short n) =
  (case nsLookup e1c (Short n) of NONE => nsLookup e2c (Short n) | SOME x => SOME x) ∧
  nsLookup (nsAppend e1v e2v) (Long mn ln) =
  (case nsLookup e1v (Long mn ln) of
     NONE => if mod_defined e1v (Long mn ln) then NONE else nsLookup e2v (Long mn ln)
   | SOME x => SOME x) ∧
  nsLookup (nsAppend e1c e2c) (Long mn ln) =
  (case nsLookup e1c (Long mn ln) of
     NONE => if mod_defined e1c (Long mn ln) then NONE else nsLookup e2c (Long mn ln)
   | SOME x => SOME x) ∧ (mod_defined (nsAppend e1v e2v) x ⇔ mod_defined e1v x ∨ mod_defined e2v x) ∧
  (mod_defined (nsAppend e1c e2c) x ⇔ mod_defined e1c x ∨ mod_defined e2c x) -/
theorem nsLookup_nsAppend :
    ∀ (e1v e2v : «namespace» modN varN v) (e1c e2c : «namespace» modN conN (Nat × stamp)) n mn ln (x : «namespace».id modN α),
      nsLookup (nsAppend e1v e2v) (Short n) =
      (match nsLookup e1v (Short n) with | none => nsLookup e2v (Short n) | some x => some x) ∧
      nsLookup (nsAppend e1c e2c) (Short n) =
      (match nsLookup e1c (Short n) with | none => nsLookup e2c (Short n) | some x => some x) ∧
      nsLookup (nsAppend e1v e2v) (Long mn ln) =
      (match nsLookup e1v (Long mn ln) with
       | none => if mod_defined e1v (Long mn ln) then none else nsLookup e2v (Long mn ln)
       | some x => some x) ∧
      nsLookup (nsAppend e1c e2c) (Long mn ln) =
      (match nsLookup e1c (Long mn ln) with
       | none => if mod_defined e1c (Long mn ln) then none else nsLookup e2c (Long mn ln)
       | some x => some x) ∧ (mod_defined (nsAppend e1v e2v) x ↔ mod_defined e1v x ∨ mod_defined e2v x) ∧
      (mod_defined (nsAppend e1c e2c) x ↔ mod_defined e1c x ∨ mod_defined e2c x) := by
  intro a b c d
  exact nsLookup_merge_env ⟨a,c⟩ ⟨b,d⟩

/- HOL4: mod_defined (Bind _ []) _ = F -/
theorem mod_defined_base :
    ∀ (ss : List (β × γ)) (nm : «namespace».id α δ),
      mod_defined (Bind ss []) nm ↔ False := by
  intro ss n
  cases n <;> simp [mod_defined_nsLookup_Mod1,nsLookup_Mod1_Bind,ALOOKUP]

/- HOL4: (lookup_var v (write w x env) = if v = w then SOME x else lookup_var v env) /\
    (nsLookup (write w x env).v (Short v)  =
       if v = w then SOME x else nsLookup env.v (Short v) ) /\
   (nsLookup (write w x env).v (Long mn lname)  =
       nsLookup env.v (Long mn lname)) ∧
    (lookup_cons name (write w x env) = lookup_cons name env) -/
theorem lookup_var_write :
    ∀ v w x env mn lname name,
      lookup_var v (write w x env) = (if v = w then some x else lookup_var v env) ∧
      nsLookup (write w x env).v (Short v) = (if v = w then some x else nsLookup env.v (Short v)) ∧
      nsLookup (write w x env).v (Long mn lname) = nsLookup env.v (Long mn lname) ∧
      lookup_cons name (write w x env) = lookup_cons name env := by
  simp [lookup_var,lookup_cons,write,namespaceProps.Aux.nsLookup_nsBind_eq]

/- HOL4: (lookup_var v (write_mod mn e1 env) = lookup_var v env) /\
   (lookup_cons (Long mn1 (Short name)) (write_mod mn2 e1 env) =
    if mn1 = mn2 then
      lookup_cons (Short name) e1
    else
      lookup_cons (Long mn1 (Short name)) env) /\
   (lookup_cons (Short name) (write_mod mn2 e1 env) =
    lookup_cons (Short name) env) -/
theorem lookup_var_write_mod :
    ∀ v mn e1 env mn1 name mn2,
      lookup_var v (write_mod mn e1 env) = lookup_var v env ∧
      lookup_cons (Long mn1 (Short name)) (write_mod mn2 e1 env) =
      (if mn1 = mn2 then lookup_cons (Short name) e1 else lookup_cons (Long mn1 (Short name)) env) ∧
      lookup_cons (Short name) (write_mod mn2 e1 env) = lookup_cons (Short name) env := by
  intro n m e f k a b
  have h := write_mod_simp b e f n a k (Short n) (Short a)
  exact ⟨(write_mod_simp m e f n a k (Short n) (Short a)).1,
    by simpa [lookup_cons,eq_comm] using h.2.2.2,h.2.1⟩

/- HOL4: (lookup_var v (write_cons n d env) = lookup_var v env) /\
   (lookup_cons (Short name) (write_cons n d env) =
     if name = n then SOME d else lookup_cons (Short name) env) /\
   (lookup_cons (Long l full_name) (write_cons n d env) =
    lookup_cons (Long l full_name) env) /\
   (nsLookup (write_cons n d env).v x = nsLookup env.v x) -/
theorem lookup_var_write_cons :
    ∀ v n d env name l full_name x,
      lookup_var v (write_cons n d env) = lookup_var v env ∧
      lookup_cons (Short name) (write_cons n d env) = (if name = n then some d else lookup_cons (Short name) env) ∧
      lookup_cons (Long l full_name) (write_cons n d env) = lookup_cons (Long l full_name) env ∧
      nsLookup (write_cons n d env).v x = nsLookup env.v x := by
  simp [lookup_var,lookup_cons,write_cons,namespaceProps.nsAppend_nsSing,
    namespaceProps.Aux.nsLookup_nsBind_eq]

/- HOL4: (lookup_var v empty_env = NONE) /\
    (nsLookup empty_env.v (Short k) = NONE) /\
    (nsLookup empty_env.v (Long mn m) = NONE) /\
    (lookup_cons name empty_env = NONE) -/
theorem lookup_var_empty_env :
    ∀ v k mn m name,
      lookup_var v empty_env = none ∧ nsLookup empty_env.v (Short k) = none ∧ nsLookup empty_env.v (Long mn m) = none ∧
      lookup_cons name empty_env = none := by
  simp [lookup_var,lookup_cons,empty_env,namespaceProps.nsLookup_nsEmpty]

/- HOL4: ∀p1 p2. prog_syntax_ok p1 ∧ isPREFIX p2 p1 ⇒ prog_syntax_ok p2 -/
theorem prog_syntax_ok_isPREFIX :
    ∀ p1 p2, prog_syntax_ok p1 ∧ isPREFIX p2 p1 → prog_syntax_ok p2 := by
  rintro p q ⟨hp,hq⟩
  unfold prog_syntax_ok at *
  cases h : check_cons_dec_list init_env.c p with
  | none => simp [h,IS_SOME] at hp
  | some e =>
    obtain ⟨y,hy⟩ := check_cons_dec_list_isPREFIX _ _ _ _ ⟨h,hq⟩
    rw [hy]; trivial

/- HOL4: Decls init_env s1 ds env2 s2 ⇒
  prog_syntax_ok ds ⇒
  Prog init_env s1 ds env2 s2 -/
theorem Decls_IMP_Prog :
    ∀ (s1 : state φ) ds env2 s2,
      Decls init_env s1 ds env2 s2 → prog_syntax_ok ds → Prog init_env s1 ds env2 s2 := by
  rintro s ds f t ⟨hc,hp,k,j,h⟩ hs
  rw [evaluate_dec_list_eq_evaluate_decs _ _ _ () () hs] at h
  exact ⟨hc,hp,k,j,h⟩

/- HOL4: prog_syntax_ok prog ⇒
  semantics_dec_list_determ st init_env prog = semantics_determ st init_env prog -/
theorem prog_syntax_ok_semantics :
    ∀ prog (st : state φ),
      prog_syntax_ok prog → semantics_dec_list_determ st init_env prog = semantics.semantics_determ st init_env prog := by
  intro ds s h
  have he (k) : evaluate_dec_list_with_clock s init_env k ds =
      semantics.evaluate_prog_with_clock s init_env k ds := by
    unfold evaluate_dec_list_with_clock semantics.evaluate_prog_with_clock
    rw [evaluate_dec_list_eq_evaluate_decs _ _ _ () () h]
  funext b
  cases b <;> simp only [semantics_dec_list_determ,semantics.semantics_determ,he]
  apply propext
  constructor <;> rintro ⟨k,f,r,hk,hr,he,ht⟩ <;> refine ⟨k,f,r,hk,?_,he,ht⟩ <;>
    split at hr <;> simp_all

/- HOL4: prog_syntax_ok prog ⇒
  semantics_dec_list st init_env prog = semantics_prog st init_env prog -/
theorem semantics_dec_list_eq :
    ∀ prog (st : state φ),
      prog_syntax_ok prog → semantics_dec_list st init_env prog = semantics.semantics_prog st init_env prog := by
  intro ds s h
  funext b
  simp only [semantics_dec_list,semantics.semantics_prog,prog_syntax_ok_semantics ds _ h]

/- HOL4: semanticsProps$sem_satisfies (semantics_dec_list s init_env prog)
    (λb. ∃io. b = Terminate outcome io ∧ p io) ⇒
  prog_syntax_ok prog ⇒
  ¬semantics_prog s init_env prog Fail ∧
  (sem ⊆ semanticsProps$extend_with_resource_limit
           (semantics_prog s init_env prog) ⇒
   (∃b. sem = {b}) ⇒
   ∃io. sem ⊆ semanticsProps$extend_with_resource_limit
                {Terminate outcome io} ∧ p io) -/
theorem sem_satisfies_IMP_Terminate :
    ∀ (s : state φ) prog outcome (p : List io_event → Prop) (sem : set behaviour),
      semanticsProps.sem_satisfies (semantics_dec_list s init_env prog)
        (fun b => ∃ io, b = Terminate outcome io ∧ p io) →
      prog_syntax_ok prog →
      ¬ semantics.semantics_prog s init_env prog Fail ∧
      (SUBSET sem (semanticsProps.extend_with_resource_limit (semantics.semantics_prog s init_env prog)) →
       (∃ b, sem = INSERT b EMPTY) →
       ∃ io, SUBSET sem (semanticsProps.extend_with_resource_limit (INSERT (Terminate outcome io) EMPTY)) ∧ p io) := by
  rintro s ds o p sem ⟨_,h⟩ hs
  rw [semantics_dec_list_eq ds s hs] at h
  constructor
  · intro hf
    obtain ⟨_,he,_⟩ := h _ hf
    contradiction
  · rintro sub ⟨b,rfl⟩
    rcases sub b (Or.inl rfl) with (hb | ⟨i,rfl,t,l,ht,hp⟩) | ⟨i,rfl,l,hl,hp⟩
    · obtain ⟨io,rfl,hi⟩ := h _ hb
      exact ⟨io,fun _ e => .inl (.inl e),hi⟩
    · obtain ⟨io,he,hi⟩ := h _ ht
      cases he
      refine ⟨_,?_,hi⟩
      rintro _ (rfl | f)
      · exact .inl (.inr ⟨i,rfl,_,_,Or.inl rfl,hp⟩)
      · exact False.elim f
    · obtain ⟨_,he,_⟩ := h _ hl
      contradiction

end ml_prog
